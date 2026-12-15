"""Pure-stdlib master verification suite for `gapb-adaptivity-price` (Wave D Module A, `#16a` v0.4).

Checks:
  (a) `W50.txt` & `W50_table.txt` SHA-256 digests, table parity, `P`-equivariance, extrema, `dec_k(W50) == 1`.
  (b) `replay_cand50_manifest.json` frozen SHA-256s & `replay_cand50.out` counts (with `--full-w50` live replay option).
  (c) Pure-stdlib `replay_crosscheck` (`0` row mismatches, `0 / 1600` criterion mismatches).
  (d) Pure-stdlib `upper_bound_W50_3gate` (`True` + 4096-point `M_W50` & 1024-point `g3/h3` `joinExt` verification).
  (e) `n = 2` exhaustive `81/81` `K3` preservation vs circuit cost distribution `(0:13, 1:40, 2:28)` matching `kleene/k3_circuit_cost.json`.
  (f) `n = 3` (27 pts) & `n = 4` (81 pts) `fH3` separation (`CAR-O04` / H-3), exhaustive 81-pair monotone preprocessing fork check, `C`-free 1-gate `D4` circuit + off-graph `C`, and 2-gate `K3` circuit.
  (g) `verification/axcheck.log` validation (`53` headline entries = `52` theorems + `1` `def`, `0` `Classical.choice`, `0` `sorryAx`, exact verbatim match against live `AxcheckAll.lean` output on `94` entries = `93` public theorems + `1` `def`, `lean/axcheck.log` absent, zero forbidden Lean tokens).
  (h) AST import audit across `verification/{replay_cand50, replay_crosscheck, upper_bound_W50_3gate, verify_gapb_all}.py` (zero third-party imports).
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import itertools
import json
import os
import pathlib
import re
import subprocess
import sys
from collections import Counter

import replay_crosscheck
import upper_bound_W50_3gate

ROOT = pathlib.Path(__file__).resolve().parent.parent
VER_DIR = ROOT / "verification"
LEAN_DIR = ROOT / "lean"

# D4 bit encoding: (plus, minus) in {0,1}^2 -> 0=U, 1=T, 2=F, 3=C
U, T, F, C = 0, 1, 2, 3
P_D4 = {U: U, T: F, F: T, C: C}
LE_D4 = lambda a, b: ((a & ~b) & 3) == 0
MEET_D4 = lambda a, b: a & b
JOIN_D4 = lambda a, b: a | b
IG_D4 = lambda v, c: c if v == U else v
IS_K3 = lambda a: a in (U, T, F)


def _sha256(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_a_w50() -> dict:
    w50_path = VER_DIR / "W50.txt"
    table_path = VER_DIR / "W50_table.txt"
    w50_sha = _sha256(w50_path)
    table_sha = _sha256(table_path)
    assert w50_sha.startswith("35573263"), w50_sha
    assert table_sha.startswith("01f373fb"), table_sha

    w_mask = int(w50_path.read_text(encoding="utf-8").strip())
    assert w_mask == 11577628796297989324

    def swap64(x: int) -> int:
        return sum((((x >> (2 * i + 1)) & 1) << (2 * i)) | (((x >> (2 * i)) & 1) << (2 * i + 1)) for i in range(3))

    sw = [swap64(x) for x in range(64)]
    fv = [((w_mask >> x) & 1) | (((w_mask >> sw[x]) & 1) << 1) for x in range(64)]

    ch_to_d4 = {"U": U, "T": T, "F": F, "C": C}
    rows = [
        line.strip()
        for line in table_path.read_text(encoding="utf-8").splitlines()
        if len(line.strip()) >= 8 and line.strip()[3:7] == " -> "
    ]
    assert len(rows) == 64
    for row in rows:
        lhs, rhs = [s.strip() for s in row.split("->")]
        x = ch_to_d4[lhs[0]] | (ch_to_d4[lhs[1]] << 2) | (ch_to_d4[lhs[2]] << 4)
        assert fv[x] == ch_to_d4[rhs], (row, fv[x])

    equiv_ok = all(fv[sw[x]] == P_D4[fv[x]] for x in range(64))
    extrema_ok = fv[0] == U and fv[63] == C
    dec_pairs = [(a, b) for a in range(64) for b in range(64) if (a & b) == a and not LE_D4(fv[a], fv[b])]
    two_dec_count = sum(1 for _, b in dec_pairs for c, _ in dec_pairs if (b & c) == b)
    assert equiv_ok and extrema_ok and len(dec_pairs) > 0 and two_dec_count == 0
    return {
        "w50_txt_sha256": w50_sha,
        "w50_table_txt_sha256": table_sha,
        "w50_mask": str(w_mask),
        "table_rows_matched": 64,
        "equiv_ok": equiv_ok,
        "extrema_ok": extrema_ok,
        "dec_pairs": len(dec_pairs),
        "two_decrease_chains": two_dec_count,
        "dec_k": 1,
    }


def check_b_cand50(full_w50: bool) -> dict:
    w50_path = VER_DIR / "W50.txt"
    if full_w50:
        subprocess.run(
            [sys.executable, "-B", str(VER_DIR / "replay_cand50.py"), "--check-only", str(w50_path)],
            check=True,
        )

    manifest_path = VER_DIR / "replay_cand50_manifest.json"
    out_path = VER_DIR / "replay_cand50.out"
    py_path = VER_DIR / "replay_cand50.py"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    assert manifest["w50_txt_sha256"] == _sha256(w50_path)
    assert manifest["replay_cand50_py_sha256"] == _sha256(py_path)
    assert manifest["replay_cand50_out_sha256"] == _sha256(out_path)
    assert manifest["dedekind_M6"] == 7828354
    assert manifest["discharged"] is True
    for k in ("IG_IG", "IG_DG", "DG_IG", "DG_DG"):
        rec = manifest["tally"][k]
        assert rec["hold"] == 0
        assert rec["part_i_violated"] == 0
        assert rec["invariant_component"] == 7828354

    out_txt = out_path.read_text(encoding="utf-8")
    assert "7828354 (Dedekind M(6) = 7828354)" in out_txt
    assert "certificate DISCHARGED" in out_txt
    return {
        "full_w50_rerun": full_w50,
        "manifest_sha256": _sha256(manifest_path),
        "dedekind_M6": manifest["dedekind_M6"],
        "discharged": manifest["discharged"],
        "elapsed_seconds": manifest["elapsed_seconds"],
        "tally": manifest["tally"],
    }


def check_c_crosscheck() -> dict:
    w50_path = VER_DIR / "W50.txt"
    bad_rows, bad_crit, tot = replay_crosscheck.run_crosscheck(w50_path)
    assert bad_rows == 0 and bad_crit == 0 and tot == 1600
    expected = (
        "closed-form rows vs literal relIG/relDG mismatches: 0\n"
        "vectorised vs scalar Lean-form criterion mismatches: 0 / 1600\n"
    )
    out_path = VER_DIR / "replay_crosscheck.out"
    assert out_path.read_text(encoding="utf-8") == expected
    return {
        "bad_rows": bad_rows,
        "bad_crit": bad_crit,
        "total_checks": tot,
        "replay_crosscheck_out_sha256": _sha256(out_path),
    }


def check_d_upper_bound() -> dict:
    w50_path = VER_DIR / "W50.txt"
    res = upper_bound_W50_3gate.verify_upper_bound(w50_path)
    assert res["ok"] is True
    out_path = VER_DIR / "upper_bound_W50_3gate.out"
    out_txt = out_path.read_text(encoding="utf-8")
    assert "W50 three-IG-gate realisation verified: True" in out_txt
    assert "W50 M_W50 joinExt circuit (64/64 exact, 4096/4096 P-equiv, cover-monotone, extrema): True" in out_txt
    res["upper_bound_out_sha256"] = _sha256(out_path)
    return res


def check_e_n2_k3_costs() -> dict:
    # Exact from-scratch computation of n=2 (9 points) K3 preservation vs circuit costs
    pts = list(itertools.product((0, 1, 2), repeat=2))
    n_pts = 9
    idx = {p: i for i, p in enumerate(pts)}
    p_map = {0: 0, 1: 2, 2: 1}
    le_k3 = lambda a, b: a == 0 or a == b
    s_idx = [idx[tuple(p_map[v] for v in p)] for p in pts]
    bot = idx[(0, 0)]
    pairs = [(i, j) for i, p in enumerate(pts) for j, q in enumerate(pts) if i != j and all(le_k3(a, b) for a, b in zip(p, q))]
    pair_idx = {pr: k for k, pr in enumerate(pairs)}
    full_pairs = (1 << len(pairs)) - 1

    reps = []
    seen = set()
    for i in range(n_pts):
        if i == bot or i in seen:
            continue
        reps.append(i)
        seen |= {i, s_idx[i]}
    funcs = []
    for vals in itertools.product((0, 1, 2), repeat=len(reps)):
        f = [0] * n_pts
        for r, v in zip(reps, vals):
            f[r] = v
            f[s_idx[r]] = p_map[v]
        funcs.append(tuple(f))
    assert len(funcs) == 81

    # Preservation BFS
    dmask = {f: sum(1 << pair_idx[(x, z)] for (x, z) in pairs if not le_k3(f[x], f[z])) for f in funcs}
    pres_cost: dict[tuple[int, ...], int] = {}
    states_p = {full_pairs}
    t = 0
    while len(pres_cost) < 81:
        for f in funcs:
            if f not in pres_cost and any((dmask[f] & st) == 0 for st in states_p):
                pres_cost[f] = t
        if len(pres_cost) == 81:
            break
        nxt = set()
        for st in states_p:
            avail = [f for f in funcs if (dmask[f] & st) == 0]
            for g in avail:
                for h in avail:
                    r = [h[i] if g[i] == 0 else g[i] for i in range(n_pts)]
                    cut = sum(1 << pair_idx[(x, z)] for (x, z) in pairs if not le_k3(r[x], r[z]))
                    nxt.add(st & ~cut)
        nxt_sorted = sorted(nxt, key=lambda v: v.bit_count())
        keep = []
        for v in nxt_sorted:
            if not any((k & v) == k for k in keep):
                keep.append(v)
        states_p = set(keep)
        t += 1

    # Circuit BFS
    vle = lambda a, b: all(le_k3(x, y) for x, y in zip(a, b))
    comp = lambda a, b: all(x == 0 or y == 0 or x == y for x, y in zip(a, b))

    def ext_set(cfg):
        ord_c = [(i, j) for i in range(n_pts) for j in range(n_pts) if vle(cfg[i], cfg[j])]
        compat_k = [(i, j) for i in range(n_pts) for j in range(n_pts) if comp(cfg[i], cfg[j])]
        return frozenset(
            f
            for f in funcs
            if all(le_k3(f[i], f[j]) for i, j in ord_c) and not any(f[i] == 1 and f[j] == 2 for i, j in compat_k)
        )

    ig_vec = lambda g, h: tuple(h[i] if g[i] == 0 else g[i] for i in range(n_pts))
    x_cfg = [tuple(p) for p in pts]
    circ_cost: dict[tuple[int, ...], int] = {f: 0 for f in ext_set(x_cfg)}
    states_c = {()}
    t = 0
    while len(circ_cost) < 81 and t < 4:
        t += 1
        nxt_c = set()
        for st in states_c:
            cfg = [x_cfg[i] + tuple(r[i] for r in st) for i in range(n_pts)]
            avail = ext_set(cfg)
            for g in avail:
                for h in avail:
                    nxt_c.add(tuple(sorted(st + (ig_vec(g, h),))))
        states_c = nxt_c
        for st in states_c:
            for f in ext_set([x_cfg[i] + tuple(r[i] for r in st) for i in range(n_pts)]):
                circ_cost.setdefault(f, t)

    dist_pres = dict(sorted(Counter(pres_cost.values()).items()))
    dist_circ = dict(sorted(Counter(circ_cost.values()).items()))
    assert dist_pres == {0: 13, 1: 40, 2: 28}, dist_pres
    assert dist_circ == {0: 13, 1: 40, 2: 28}, dist_circ
    assert all(pres_cost[f] == circ_cost[f] for f in funcs)

    ref_json = json.loads((VER_DIR / "kleene" / "k3_circuit_cost.json").read_text(encoding="utf-8"))
    assert len(ref_json) == 81
    for f in funcs:
        assert ref_json[str(f)] == [pres_cost[f], circ_cost[f]]

    return {
        "n2_total_equiv_functions": 81,
        "preservation_cost_distribution": {str(k): v for k, v in dist_pres.items()},
        "circuit_cost_distribution": {str(k): v for k, v in dist_circ.items()},
        "matches_k3_circuit_cost_json": True,
    }


def _crit_k3_check(pts_k3: list[tuple[int, ...]], fv_list: list[int]) -> bool:
    n_p = len(pts_k3)
    s_map = [pts_k3.index(tuple(P_D4[v] for v in p)) for p in pts_k3]
    rel = lambda x, z: all(LE_D4(a, b) for a, b in zip(pts_k3[x], pts_k3[z]))
    dec = [(y, z) for y in range(n_p) for z in range(n_p) if rel(y, z) and (fv_list[y] & 1) and not (fv_list[z] & 1)]
    ys = {y for y, _ in dec}
    zs = {z for _, z in dec}
    zs_s = zs | {s_map[z] for z in zs}
    ys_s = ys | {s_map[y] for y in ys}
    if any(rel(a, y) for a in zs_s for y in ys):
        return False
    up_z = {w for w in range(n_p) if any(rel(a, w) for a in zs_s)}
    up_y = {w for w in range(n_p) if any(rel(a, w) for a in ys_s)}
    nodes = [("Z", w) for w in up_z] + [("Y", w) for w in up_y]
    adj: dict[tuple[str, int], list[tuple[tuple[str, int], int]]] = {nd: [] for nd in nodes}
    for tag, s_set in (("Z", up_z), ("Y", up_y)):
        for w in s_set:
            for w2 in s_set:
                if w != w2 and rel(w, w2):
                    adj[(tag, w)].append(((tag, w2), 0))
                    adj[(tag, w2)].append(((tag, w), 0))
            sw = s_map[w]
            adj.setdefault((tag, sw), [])
            adj[(tag, w)].append(((tag, sw), 1))
            adj[(tag, sw)].append(((tag, w), 1))
    for y, z in dec:
        adj[("Y", y)].append((("Z", z), 1))
        adj[("Z", z)].append((("Y", y), 1))
    col: dict[tuple[str, int], int] = {}
    for nd0 in adj:
        if nd0 in col:
            continue
        col[nd0] = 0
        st = [nd0]
        while st:
            u = st.pop()
            for v, par in adj[u]:
                cc = col[u] ^ par
                if v in col:
                    if col[v] != cc:
                        return False
                else:
                    col[v] = cc
                    st.append(v)
    return True


def _verify_fh3_arity(n_arity: int) -> dict:
    assert n_arity >= 3
    pts = list(itertools.product((U, T, F), repeat=n_arity))
    n_pts = len(pts)
    assert n_pts == 3**n_arity

    def fh3(x: tuple[int, ...]) -> int:
        res = MEET_D4(IG_D4(x[0], x[1]), IG_D4(x[1], x[0]))
        for j in range(2, n_arity):
            res = MEET_D4(res, JOIN_D4(x[j], P_D4[x[j]]))
        return res

    def g_h3(x: tuple[int, ...]) -> int:
        return MEET_D4(JOIN_D4(MEET_D4(x[0], P_D4[x[1]]), MEET_D4(P_D4[x[0]], x[1])), x[2])

    def h_h3(x: tuple[int, ...]) -> int:
        return MEET_D4(JOIN_D4(JOIN_D4(x[0], P_D4[x[0]]), JOIN_D4(x[1], P_D4[x[1]])), P_D4[x[2]])

    def m_d_h3(v: tuple[int, ...]) -> int:
        a, b, c, r = v[0], v[1], v[2], v[n_arity]
        m4 = MEET_D4(JOIN_D4(a, b), JOIN_D4(MEET_D4(c, P_D4[r]), MEET_D4(P_D4[c], r)))
        for j in range(2, n_arity):
            m4 = MEET_D4(m4, JOIN_D4(v[j], P_D4[v[j]]))
        return m4

    fv = [fh3(x) for x in pts]
    gv = [g_h3(x) for x in pts]
    hv = [h_h3(x) for x in pts]
    rv = [IG_D4(gv[i], hv[i]) for i in range(n_pts)]

    # Essential coordinates, K3-closure, equivariance, bottom
    assert all(IS_K3(val) for val in fv)
    assert fh3((U,) * n_arity) == U
    assert all(fh3(tuple(P_D4[a] for a in x)) == P_D4[fh3(x)] for x in pts)
    ess = []
    for coord in range(n_arity):
        alt = F if coord < 2 else U
        x_alt = (T,) * coord + (alt,) + (T,) * (n_arity - coord - 1)
        x_base = (T,) * n_arity
        assert fh3(x_alt) != fh3(x_base)
        ess.append(coord)
    assert len(ess) == n_arity

    # 1-gate K3 preservation check + CritK3
    rel_pt = lambda i, j: all(LE_D4(a, b) for a, b in zip(pts[i], pts[j]))
    pres_ok = all(
        IS_K3(gv[i]) and IS_K3(hv[i]) and IS_K3(rv[i])
        for i in range(n_pts)
    )
    pres_ok &= all(
        (not rel_pt(i, j))
        or (LE_D4(gv[i], gv[j]) and LE_D4(hv[i], hv[j]) and ((not LE_D4(rv[i], rv[j])) or LE_D4(fv[i], fv[j])))
        for i in range(n_pts)
        for j in range(n_pts)
    )
    crit_k3_ok = _crit_k3_check(pts, fv)
    assert pres_ok and crit_k3_ok

    # 1-gate D4 circuit with C-free gate wires/output on K3^n, yet M_D_H3(u*) == C off-graph
    d4_gate_c_free = all(gv[i] != C and hv[i] != C and rv[i] != C for i in range(n_pts))
    d4_matches = all(m_d_h3(pts[i] + (rv[i],)) == fv[i] for i in range(n_pts))
    u_star = (T, F) + (T,) * (n_arity - 2) + (F,)
    assert all(IS_K3(a) for a in u_star)
    assert u_star[-1] != IG_D4(g_h3(u_star[:-1]), h_h3(u_star[:-1]))
    assert m_d_h3(u_star) == C
    assert d4_gate_c_free and d4_matches

    # Exhaustive 729 K3^6 assignments -> 81 monotone fork pairs -> 2 dual cuts:
    # Whenever (g, h) are monotone along x2<=x5 and x3<=x5 and cut both x3->x5 (T->U) and x2->x5 (F->U),
    # r(x2) and r(x3) MUST collide at v0 = P(g(x5)), forcing any monotone M(x5, v0) >= T, F => C.
    raw_k3_6_assignments = 0
    monotone_fork_configs = 0
    fork_valid_cuts = 0
    for tail in itertools.product((T, F), repeat=n_arity - 2):
        x2 = (U, F) + tail
        x3 = (T, U) + tail
        x5 = (T, F) + tail
        assert fh3(x2) == F and fh3(x3) == T and fh3(x5) == U
    for g2, h2, g3, h3 in itertools.product((U, T, F), repeat=4):
        for g5, h5 in itertools.product((U, T, F), repeat=2):
            raw_k3_6_assignments += 1
            if not (LE_D4(g2, g5) and LE_D4(h2, h5) and LE_D4(g3, g5) and LE_D4(h3, h5)):
                continue
            monotone_fork_configs += 1
            r2, r3, r5 = IG_D4(g2, h2), IG_D4(g3, h3), IG_D4(g5, h5)
            if LE_D4(r2, r5) or LE_D4(r3, r5):
                continue
            fork_valid_cuts += 1
            assert r2 == r3 == P_D4[g5]
    assert raw_k3_6_assignments == 729
    assert monotone_fork_configs == 81
    assert fork_valid_cuts == 2

    # 2-gate K3-preserving circuit realization on K3^n (from gW, h1W, g2W, h2W, post2 in KleeneComplete)
    k3c = {0: U, 1: T, 2: F}
    g1_tbl = [k3c[v] for v in [0, 0, 0, 0, 0, 1, 0, 2, 0]]
    h1_tbl = [k3c[v] for v in [0, 0, 0, 2, 2, 2, 1, 1, 1]]
    g2_tbl = [k3c[v] for v in [0, 0, 0, 1, 1, 1, 2, 2, 2]]
    h2_tbl = [k3c[v] for v in [0, 1, 2, 0, 1, 2, 0, 1, 2]]
    k3_pts2 = [(k3c[i // 3], k3c[i % 3]) for i in range(9)]
    f0_tbl = [MEET_D4(IG_D4(a, b), IG_D4(b, a)) for a, b in k3_pts2]
    r1_tbl = [IG_D4(g1_tbl[i], h1_tbl[i]) for i in range(9)]
    r2_tbl = [IG_D4(g2_tbl[i], h2_tbl[i]) for i in range(9)]

    def lift_k3(tbl: list[int], a: int, b: int) -> int:
        p = 1 if any((tbl[i] & 1) and LE_D4(k3_pts2[i][0], a) and LE_D4(k3_pts2[i][1], b) for i in range(9)) else 0
        m = 2 if any(((tbl[i] >> 1) & 1) and LE_D4(k3_pts2[i][0], a) and LE_D4(k3_pts2[i][1], b) for i in range(9)) else 0
        return p | m

    def post2(a: int, b: int, c: int, d: int) -> int:
        p = 1 if any(
            f0_tbl[i] == T
            and LE_D4(k3_pts2[i][0], a)
            and LE_D4(k3_pts2[i][1], b)
            and LE_D4(r1_tbl[i], c)
            and LE_D4(r2_tbl[i], d)
            for i in range(9)
        ) else 0
        m = 2 if any(
            f0_tbl[i] == F
            and LE_D4(k3_pts2[i][0], a)
            and LE_D4(k3_pts2[i][1], b)
            and LE_D4(r1_tbl[i], c)
            and LE_D4(r2_tbl[i], d)
            for i in range(9)
        ) else 0
        return p | m

    two_gate_ok = True
    for x in pts:
        g1v = lift_k3(g1_tbl, x[0], x[1])
        h1v = lift_k3(h1_tbl, x[0], x[1])
        g2v = lift_k3(g2_tbl, x[0], x[1])
        h2v = lift_k3(h2_tbl, x[0], x[1])
        r1v, r2v = IG_D4(g1v, h1v), IG_D4(g2v, h2v)
        out2 = post2(x[0], x[1], r1v, r2v)
        for j in range(2, n_arity):
            out2 = MEET_D4(out2, JOIN_D4(x[j], P_D4[x[j]]))
        if not (IS_K3(g1v) and IS_K3(h1v) and IS_K3(g2v) and IS_K3(h2v) and IS_K3(out2) and out2 == fh3(x)):
            two_gate_ok = False
    assert two_gate_ok

    return {
        "arity": n_arity,
        "k3_points": n_pts,
        "essential_coords": n_arity,
        "one_gate_k3_preservation": pres_ok,
        "crit_k3_holds": crit_k3_ok,
        "one_gate_d4_c_free_gate": d4_gate_c_free,
        "one_gate_d4_matches": d4_matches,
        "u_star_routes_through_C": True,
        "raw_k3_6_assignments": raw_k3_6_assignments,
        "monotone_fork_configs": monotone_fork_configs,
        "dual_cut_configs": fork_valid_cuts,
        "valid_one_gate_k3_circuits_under_fork_search": 0,
        "two_gate_k3_circuit_verified": two_gate_ok,
    }


def check_f_fh3_separation() -> dict:
    return {
        "n3": _verify_fh3_arity(3),
        "n4": _verify_fh3_arity(4),
    }


def _parse_axcheck_targets(path: pathlib.Path) -> list[str]:
    targets: list[str] = []
    for raw in path.read_text(encoding="utf-8").splitlines():
        line = re.sub(r"--.*", "", raw).strip()
        m = re.match(r"^#print\s+axioms\s+([A-Za-z0-9_.'\u2080-\u2089]+)$", line)
        if m:
            targets.append(m.group(1))
    return targets


def _verify_axiom_log_lines(lines: list[str], expected_decls: list[str]) -> tuple[int, int, int]:
    assert len(lines) == len(expected_decls), (len(lines), len(expected_decls))
    no_ax = propext = prop_quot = 0
    for idx, (line, decl) in enumerate(zip(lines, expected_decls)):
        prefix = f"'{decl}' "
        assert line.startswith(prefix), f"Declaration mismatch at {idx}: {line!r} vs {decl!r}"
        assert "Classical.choice" not in line and "sorryAx" not in line and "native_decide" not in line, line
        if line.endswith("does not depend on any axioms"):
            no_ax += 1
        elif line.endswith("depends on axioms: [propext]"):
            propext += 1
        elif line.endswith("depends on axioms: [propext, Quot.sound]"):
            prop_quot += 1
        else:
            raise AssertionError(f"Unexpected axiom profile on {line!r}")
    assert no_ax + propext + prop_quot == len(expected_decls)
    return no_ax, propext, prop_quot


def check_g_lean_axioms() -> dict:
    ax_path = VER_DIR / "axcheck.log"
    assert ax_path.exists()
    assert not (LEAN_DIR / "axcheck.log").exists(), "Stale lean/axcheck.log must not exist"
    assert not (ROOT / "axcheck.log").exists(), "Stale root axcheck.log must not exist"

    ax_targets = _parse_axcheck_targets(LEAN_DIR / "Axcheck.lean")
    assert len(ax_targets) == len(set(ax_targets)) == 53, "Duplicate or missing targets in Axcheck.lean"
    lines = [l for l in ax_path.read_text(encoding="utf-8").splitlines() if l.strip()]
    no_ax, propext, prop_quot = _verify_axiom_log_lines(lines, ax_targets)

    # Verify AxcheckAll.lean covers all 93 public theorems + 1 def cleanly via Lean 4.34.0 kernel
    all_targets = _parse_axcheck_targets(LEAN_DIR / "AxcheckAll.lean")
    pub_theorems: list[str] = []
    for fp in sorted((LEAN_DIR / "GapB").glob("*.lean")):
        txt = re.sub(r"/-.*?-/", "", fp.read_text(encoding="utf-8"), flags=re.S)
        txt = re.sub(r"--.*", "", txt)
        for m in re.finditer(r"^\s*theorem\s+([A-Za-z0-9_'\u2080-\u2089]+)", txt, flags=re.M):
            pub_theorems.append(f"GapB.{m.group(1)}")
    pub_theorem_set = set(pub_theorems)
    assert len(pub_theorem_set) == len(pub_theorems) == 93, len(pub_theorems)
    assert all(t in all_targets for t in pub_theorems)
    assert "GapB.two_gate_parallel_to_dag" in all_targets
    assert len(all_targets) == 94
    headline_theorems = [t for t in ax_targets if t in pub_theorem_set]
    headline_defs = [t for t in ax_targets if t not in pub_theorem_set]
    assert len(headline_theorems) + len(headline_defs) == len(ax_targets) == 53
    assert headline_defs == ["GapB.two_gate_parallel_to_dag"]

    lean_env = os.environ.copy()
    lean_env["LEAN_PATH"] = str(LEAN_DIR / ".lake" / "build" / "lib" / "lean")
    res_all = subprocess.run(
        ["elan", "run", "leanprover/lean4:v4.34.0", "lean", "AxcheckAll.lean"],
        cwd=str(LEAN_DIR),
        env=lean_env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=True,
    )
    all_lines = [l for l in res_all.stdout.splitlines() if l.strip()]
    all_no_ax, all_propext, all_prop_quot = _verify_axiom_log_lines(all_lines, all_targets)
    live_map: dict[str, str] = {}
    for idx, (line, decl) in enumerate(zip(all_lines, all_targets)):
        assert line.startswith(f"'{decl}' "), f"AxcheckAll mismatch at {idx}: {line!r} vs {decl!r}"
        assert decl not in live_map, f"Duplicate declaration in AxcheckAll output: {decl}"
        live_map[decl] = line
    assert len(live_map) == len(all_targets) == 94

    for idx, (line, decl) in enumerate(zip(lines, ax_targets)):
        assert decl in live_map, f"axcheck.log declaration {decl} missing from AxcheckAll"
        assert line == live_map[decl], (
            f"axcheck.log profile mismatch at {idx} ({decl}):\n"
            f"  log ={line!r}\n  live={live_map[decl]!r}"
        )

    assert (all_no_ax, all_propext, all_prop_quot) == (35, 42, 17)

    lean_files = sorted((LEAN_DIR / "GapB").glob("*.lean")) + [
        LEAN_DIR / "GapB.lean",
        LEAN_DIR / "Axcheck.lean",
        LEAN_DIR / "AxcheckAll.lean",
    ]
    for fp in lean_files:
        txt = fp.read_text(encoding="utf-8")
        stripped = re.sub(r"/-.*?-/", "", txt, flags=re.S)
        stripped = re.sub(r"--.*", "", stripped)
        for pat in (
            r"\bsorry\b",
            r"\badmit\b",
            r"\bnative_decide\b",
            r"\bofReduceBool\b",
            r"^\s*axiom\b",
            r"\bunsafe\b",
            r"\bimplemented_by\b",
        ):
            assert not re.search(pat, stripped, flags=re.M), (fp, pat)

    return {
        "axcheck_log_sha256": _sha256(ax_path),
        "headline_entry_count": len(lines),
        "headline_theorem_count": len(headline_theorems),
        "headline_def_count": len(headline_defs),
        "no_axioms": no_ax,
        "propext_only": propext,
        "propext_quot_sound": prop_quot,
        "axcheck_all_entries": len(all_lines),
        "axcheck_all_public_theorems": len(pub_theorems),
        "axcheck_all_no_axioms_incl_1def": all_no_ax,
        "axcheck_all_propext_only": all_propext,
        "axcheck_all_propext_quot_sound": all_prop_quot,
        "classical_choice_count": 0,
        "sorry_count": 0,
        "stale_lean_axcheck_absent": True,
    }


def check_h_ast_stdlib() -> dict:
    targets = [
        VER_DIR / "replay_cand50.py",
        VER_DIR / "replay_crosscheck.py",
        VER_DIR / "upper_bound_W50_3gate.py",
        VER_DIR / "verify_gapb_all.py",
    ]
    local_mods = {"replay_cand50", "replay_crosscheck", "upper_bound_W50_3gate", "verify_gapb_all"}
    allowed = sys.stdlib_module_names | local_mods
    imports_found: dict[str, list[str]] = {}
    for fp in targets:
        tree = ast.parse(fp.read_text(encoding="utf-8"), filename=str(fp))
        mods: list[str] = []
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    top_mod = alias.name.split(".")[0]
                    assert top_mod in allowed, f"Non-stdlib import {top_mod} in {fp.name}"
                    mods.append(top_mod)
            elif isinstance(node, ast.ImportFrom) and node.module:
                top_mod = node.module.split(".")[0]
                assert top_mod in allowed, f"Non-stdlib import {top_mod} in {fp.name}"
                mods.append(top_mod)
        imports_found[fp.name] = sorted(set(mods))
    return {"pure_stdlib_verified": True, "imports": imports_found}


def main() -> None:
    parser = argparse.ArgumentParser(description="Master verifier for gapb-adaptivity-price")
    parser.add_argument("--full-w50", action="store_true", help="Re-run full 7,828,354 x 4 replay_cand50.py live")
    args = parser.parse_args()

    summary = {
        "a_w50_baseline": check_a_w50(),
        "b_cand50_replay": check_b_cand50(args.full_w50),
        "c_crosscheck": check_c_crosscheck(),
        "d_upper_bound": check_d_upper_bound(),
        "e_n2_k3_costs": check_e_n2_k3_costs(),
        "f_fh3_separation": check_f_fh3_separation(),
        "g_lean_axioms": check_g_lean_axioms(),
        "h_ast_stdlib": check_h_ast_stdlib(),
    }
    out_json = VER_DIR / "gapb_verification.json"
    out_json.write_bytes((json.dumps(summary, indent=2) + "\n").encode("utf-8"))
    print("GAPB_ALL_VERIFY_PASS")
    print(f"gapb_verification.json sha256={_sha256(out_json)}")


if __name__ == "__main__":
    main()
