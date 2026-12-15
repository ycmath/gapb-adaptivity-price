"""Standalone constructive upper bound: W50 is computed by three IG gates
plus explicit monotone, P-equivariant, extremal `joinExt` postprocessor `M_W50`
matching `GapB/W50Upper.lean` (`(v1, v2, v3, r1, r2, r3) -> D4`).

Pure Python stdlib only (zero third-party imports).
"""

from __future__ import annotations

import itertools
import pathlib
import sys


def verify_upper_bound(w50_path: pathlib.Path) -> dict:
    w_mask = int(w50_path.read_text(encoding="utf-8").strip())
    np_pts = 64
    top = 63

    def swap(x: int) -> int:
        return sum((((x >> (2 * i + 1)) & 1) << (2 * i)) | (((x >> (2 * i)) & 1) << (2 * i + 1)) for i in range(3))

    sw = [swap(x) for x in range(np_pts)]

    def dv(x: int, i: int) -> int:
        return ((x >> (2 * i)) & 1) | (((x >> (2 * i + 1)) & 1) << 1)  # U=0, T=1, F=2, C=3

    p_map = {0: 0, 1: 2, 2: 1, 3: 3}
    le = lambda a, c: ((a & ~c) & 3) == 0

    def c_wire(x: int, k: int) -> int:
        v = dv(x, k)
        return v & p_map[v]

    g1 = [p_map[dv(x, 0)] & c_wire(x, 1) & c_wire(x, 2) for x in range(np_pts)]
    g2 = [p_map[dv(x, 1)] & c_wire(x, 2) for x in range(np_pts)]
    hmax = [0 if x == 0 else 3 for x in range(np_pts)]
    ig = lambda v, cc: cc if v == 0 else v
    r1 = [ig(g1[x], hmax[x]) for x in range(np_pts)]
    r2 = [ig(g2[x], hmax[x]) for x in range(np_pts)]
    rel = lambda x, z: (x & z) == x and le(r1[x], r1[z]) and le(r2[x], r2[z])
    fv = [((w_mask >> x) & 1) | (((w_mask >> sw[x]) & 1) << 1) for x in range(np_pts)]

    dec = [(y, z) for y in range(np_pts) for z in range(np_pts) if rel(y, z) and (fv[y] & 1) and not (fv[z] & 1)]
    y_set = {y for y, _ in dec}
    z_set = {z for _, z in dec}
    zs = z_set | {sw[z] for z in z_set}
    assert not any(rel(a, y) for a in zs for y in y_set), "part (i) fails"

    band = [w for w in range(np_pts) if any(rel(a, w) for a in zs) and any(rel(w, a) for a in zs)]
    col: dict[int, int] = {}
    for w0 in band:
        if w0 in col:
            continue
        col[w0] = 0
        st = [w0]
        while st:
            u = st.pop()
            for v, p in [(v, 0) for v in band if rel(u, v) or rel(v, u)] + [(sw[u], 1)]:
                cc = col[u] ^ p
                if v in col:
                    assert col[v] == cc, "not labelable"
                else:
                    col[v] = cc
                    st.append(v)

    up_z = {w for w in range(np_pts) if any(rel(a, w) for a in zs)}
    ys = y_set | {sw[y] for y in y_set}
    up_y = {w for w in range(np_pts) if any(rel(a, w) for a in ys)}
    g3 = [(1 if col[x] == 0 else 2) if x in col else (3 if x in up_z else 0) for x in range(np_pts)]
    h3 = [3 if x in up_y else 0 for x in range(np_pts)]
    r3 = [ig(g3[x], h3[x]) for x in range(np_pts)]

    pres_ok = all(
        fn[0] == 0
        and fn[top] == 3
        and all(fn[sw[x]] == p_map[fn[x]] for x in range(np_pts))
        and all(le(fn[x], fn[z]) for x in range(np_pts) for z in range(np_pts) if rel(x, z))
        for fn in (g1, g2, g3, h3)
    )
    pres_ok &= all(le(g2[x], g2[z]) for x in range(np_pts) for z in range(np_pts) if (x & z) == x and le(r1[x], r1[z]))
    pres_ok &= all(le(fv[x], fv[z]) for x in range(np_pts) for z in range(np_pts) if rel(x, z) and le(r3[x], r3[z]))

    # Explicit joinExt postprocessor M_W50 : D4^6 -> D4 matching GapB.M_W50
    w_tuples = [(dv(x, 0), dv(x, 1), dv(x, 2), r1[x], r2[x], r3[x]) for x in range(np_pts)]
    t_sources = [w_tuples[x] for x in range(np_pts) if fv[x] & 1]
    f_sources = [w_tuples[x] for x in range(np_pts) if (fv[x] >> 1) & 1]

    def wire_le(u: tuple[int, ...], v: tuple[int, ...]) -> bool:
        return all((a & ~b) & 3 == 0 for a, b in zip(u, v))

    def m_w50(v: tuple[int, int, int, int, int, int]) -> int:
        p = 1 if any(wire_le(src, v) for src in t_sources) else 0
        m = 2 if any(wire_le(src, v) for src in f_sources) else 0
        return p | m

    # Exhaustively verify M_W50 over all 64 inputs and all 4^6 = 4,096 D4^6 points
    m_match_64 = all(m_w50(w_tuples[x]) == fv[x] for x in range(np_pts))
    m_extrema = m_w50((0, 0, 0, 0, 0, 0)) == 0 and m_w50((3, 3, 3, 3, 3, 3)) == 3
    m_equiv_4096 = True
    m_step_mono = True
    covers = [(0, 1), (0, 2), (1, 3), (2, 3)]
    for u in itertools.product((0, 1, 2, 3), repeat=6):
        mu = m_w50(u)
        pu = tuple(p_map[a] for a in u)
        if m_w50(pu) != p_map[mu]:
            m_equiv_4096 = False
        for j in range(6):
            for a, b in covers:
                if u[j] == a:
                    v = u[:j] + (b,) + u[j + 1 :]
                    if not le(mu, m_w50(v)):
                        m_step_mono = False

    # Also verify Gate 3 joinExt combiners g3_wire_W50, h3_wire_W50 on D4^5 (all 1,024 points)
    w12_tuples = [w_tuples[x][:5] for x in range(np_pts)]
    g3_t = [w12_tuples[x] for x in range(np_pts) if g3[x] & 1]
    g3_f = [w12_tuples[x] for x in range(np_pts) if (g3[x] >> 1) & 1]
    h3_t = [w12_tuples[x] for x in range(np_pts) if h3[x] & 1]
    h3_f = [w12_tuples[x] for x in range(np_pts) if (h3[x] >> 1) & 1]
    g3_wire = lambda v: (1 if any(wire_le(s, v) for s in g3_t) else 0) | (2 if any(wire_le(s, v) for s in g3_f) else 0)
    h3_wire = lambda v: (1 if any(wire_le(s, v) for s in h3_t) else 0) | (2 if any(wire_le(s, v) for s in h3_f) else 0)

    g3h3_match = all(g3_wire(w12_tuples[x]) == g3[x] and h3_wire(w12_tuples[x]) == h3[x] for x in range(np_pts))
    g3h3_extrema = g3_wire((0, 0, 0, 0, 0)) == 0 and g3_wire((3, 3, 3, 3, 3)) == 3 and h3_wire((0, 0, 0, 0, 0)) == 0 and h3_wire((3, 3, 3, 3, 3)) == 3
    g3h3_equiv = all(
        g3_wire(tuple(p_map[a] for a in u)) == p_map[g3_wire(u)]
        and h3_wire(tuple(p_map[a] for a in u)) == p_map[h3_wire(u)]
        for u in itertools.product((0, 1, 2, 3), repeat=5)
    )
    g3h3_mono = True
    for u in itertools.product((0, 1, 2, 3), repeat=5):
        gu, hu = g3_wire(u), h3_wire(u)
        for j in range(5):
            for a, b in covers:
                if u[j] == a:
                    v = u[:j] + (b,) + u[j + 1 :]
                    if not (le(gu, g3_wire(v)) and le(hu, h3_wire(v))):
                        g3h3_mono = False

    ok = pres_ok and m_match_64 and m_extrema and m_equiv_4096 and m_step_mono and g3h3_match and g3h3_extrema and g3h3_equiv and g3h3_mono
    return {
        "ok": ok,
        "pres_ok": pres_ok,
        "m_match_64": m_match_64,
        "m_extrema": m_extrema,
        "m_equiv_4096": m_equiv_4096,
        "m_step_mono": m_step_mono,
        "g3h3_match_64": g3h3_match,
        "g3h3_extrema": g3h3_extrema,
        "g3h3_equiv_1024": g3h3_equiv,
        "g3h3_step_mono": g3h3_mono,
    }


if __name__ == "__main__":
    here = pathlib.Path(__file__).resolve().parent
    w50_file = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else (here / "W50.txt")
    res = verify_upper_bound(w50_file)
    out = (
        f"W50 three-IG-gate realisation verified: {res['pres_ok']}\n"
        f"W50 M_W50 joinExt circuit (64/64 exact, 4096/4096 P-equiv, cover-monotone, extrema): "
        f"{res['ok']}\n"
    )
    print(out, end="")
    (here / "upper_bound_W50_3gate.out").write_bytes(out.encode("utf-8"))
    if not res["ok"]:
        sys.exit(1)
