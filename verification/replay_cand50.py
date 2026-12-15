"""Pure-stdlib exhaustive certificate replay discharging `GapB.no_two_gate_of_certificate`
(and `GapB.no_two_gate_dag_of_certificate`) for `W50` (`n = 3`).

Zero third-party imports (pure Python stdlib only). Uses exact arbitrary-precision `int`
bit-slicing over chunks of candidate functions `g : {0,1}^6 -> D4` (`Dedekind M(6) = 7,828,354`):
  - `enum_G()` enumerates all `7,828,354` monotone Boolean functions `g_+` (`g_- = g_+ o s`).
  - `build_edges()` computes the exact Lean closed-form max-cut preorders `relIG` / `relDG`.
  - `eval_crit()` evaluates `CritIG` / `CritDG` and exact connected-component `s`-invariance
    (`GapB.not_labelable_of_invariant`) bit-parallel across all candidates in each chunk.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import sys
import time

N = 3
NP = 64
TOP = 63
FULL64 = (1 << 64) - 1


def swap(x: int) -> int:
    y = 0
    for i in range(N):
        y |= ((x >> (2 * i + 1)) & 1) << (2 * i)
        y |= ((x >> (2 * i)) & 1) << (2 * i + 1)
    return y


SW = [swap(x) for x in range(NP)]
PAIRS = [(x, z) for x in range(NP) for z in range(NP) if x != z and (x & z) == x]
SYMS = [x for x in range(NP) if x < SW[x]]
FIXS = [x for x in range(NP) if x == SW[x]]

_LUT8 = [sum(((v >> j) & 1) << (8 * j) for j in range(8)) for v in range(256)]


def mono(k: int) -> list[int]:
    if k == 0:
        return [0, 1]
    prev = mono(k - 1)
    half = 1 << (k - 1)
    return [a | (b << half) for a in prev for b in prev if (a & b) == a]


def enum_G() -> list[int]:
    m5 = mono(5)
    out: list[int] = []
    for a in m5:
        out.extend(a | (b << 32) for b in m5 if (a & b) == a)
    return out


def iter_G_chunks(chunk_size: int = 16384):
    """Yield slices of `G` in canonical order without allocating all 7.8M ints at once."""
    m5 = mono(5)
    buf: list[int] = []
    for a in m5:
        for b in m5:
            if (a & b) == a:
                buf.append(a | (b << 32))
                if len(buf) == chunk_size:
                    yield buf
                    buf = []
    if buf:
        yield buf


def pack_bitplanes(vals: list[int]) -> list[int]:
    """Transpose `K` 64-bit integers into 64 `K`-bit Python integers."""
    k = len(vals)
    pad = (-k) & 7
    if pad:
        vals = vals + [0] * pad
    nb = len(vals) // 8
    cols = [bytearray(nb) for _ in range(64)]
    lut = _LUT8
    for gi in range(nb):
        base = gi * 8
        v0, v1, v2, v3, v4, v5, v6, v7 = vals[base : base + 8]
        for p in range(8):
            sh = p * 8
            w = (
                lut[(v0 >> sh) & 255]
                | (lut[(v1 >> sh) & 255] << 1)
                | (lut[(v2 >> sh) & 255] << 2)
                | (lut[(v3 >> sh) & 255] << 3)
                | (lut[(v4 >> sh) & 255] << 4)
                | (lut[(v5 >> sh) & 255] << 5)
                | (lut[(v6 >> sh) & 255] << 6)
                | (lut[(v7 >> sh) & 255] << 7)
            )
            wb = w.to_bytes(8, "little")
            cols[sh][gi] = wb[0]
            cols[sh + 1][gi] = wb[1]
            cols[sh + 2][gi] = wb[2]
            cols[sh + 3][gi] = wb[3]
            cols[sh + 4][gi] = wb[4]
            cols[sh + 5][gi] = wb[5]
            cols[sh + 6][gi] = wb[6]
            cols[sh + 7][gi] = wb[7]
    mask = (1 << k) - 1
    return [int.from_bytes(c, "little") & mask for c in cols]


def build_edges(kind: str, gp: list[int], full_mask: int) -> list[list[int]]:
    """Build exact closed-form max-cut relation bitplanes `E[x][z]` for all `x <= z`."""
    gm = [gp[SW[x]] for x in range(NP)]
    e = [[0] * NP for _ in range(NP)]
    for x in range(NP):
        e[x][x] = full_mask
    if kind == "IG":
        u_rail = [full_mask ^ (gp[x] | gm[x]) for x in range(NP)]
        r_rail = [gp[x] ^ gm[x] for x in range(NP)]
        for x, z in PAIRS:
            e[x][z] = full_mask if x == 0 else (full_mask ^ (u_rail[x] & r_rail[z]))
    else:
        r_rail = [gp[x] ^ gm[x] for x in range(NP)]
        c_rail = [gp[x] & gm[x] for x in range(NP)]
        for x, z in PAIRS:
            e[x][z] = full_mask if z == TOP else (full_mask ^ (r_rail[x] & c_rail[z]))
    return e


def compute_YZ(f1_mask: int, edges: list[list[int]]) -> tuple[list[int], list[int]]:
    f0_mask = FULL64 ^ f1_mask
    y_set = [0] * NP
    z_set = [0] * NP
    for y in range(NP):
        if (f1_mask >> y) & 1:
            for z in range(NP):
                if ((f0_mask >> z) & 1) and (y & z) == y:
                    eb = edges[y][z]
                    z_set[z] |= eb
                    y_set[y] |= eb
    return y_set, z_set


def components_invariant(band: list[int], edges: list[list[int]]) -> int:
    """Exact bit-parallel `s`-invariant connected-component test over `band`."""
    inv = 0
    for x in FIXS:
        inv |= band[x]

    la = [[((x >> b) & 1) * band[x] for b in range(6)] for x in range(NP)]
    active_edges = []
    for u, v in PAIRS:
        eb = band[u] & band[v] & edges[u][v]
        if eb:
            active_edges.append((u, v, eb))

    while True:
        changed = False
        for u, v, eb in active_edges:
            act = eb & ~inv
            if not act:
                continue
            lu = la[u]
            lv = la[v]
            lt = 0
            eq = act
            for b in (5, 4, 3, 2, 1, 0):
                lt |= eq & (~lu[b]) & lv[b]
                eq &= ~(lu[b] ^ lv[b])
            gt = act & ~(lt | eq)
            if lt:
                changed = True
                for b in range(6):
                    lv[b] ^= (lu[b] ^ lv[b]) & lt
            if gt:
                changed = True
                for b in range(6):
                    lu[b] ^= (lu[b] ^ lv[b]) & gt
        if not changed:
            break

    for x in SYMS:
        sx = SW[x]
        diff = 0
        lx = la[x]
        ls = la[sx]
        for b in range(6):
            diff |= lx[b] ^ ls[b]
        inv |= band[x] & band[sx] & ~diff
    return inv


def eval_crit(
    form: str,
    y_set: list[int],
    z_set: list[int],
    edges: list[list[int]],
    full_mask: int,
) -> tuple[int, int, int]:
    if form == "IG":
        a_set = [z_set[x] | z_set[SW[x]] for x in range(NP)]
    else:
        a_set = [y_set[x] | y_set[SW[x]] for x in range(NP)]

    up_a = [0] * NP
    dn_a = [0] * NP
    for x in range(NP):
        ax = a_set[x]
        up_a[x] |= ax
        dn_a[x] |= ax
    for x, z in PAIRS:
        exz = edges[x][z]
        up_a[z] |= a_set[x] & exz
        dn_a[x] |= a_set[z] & exz

    part_i_viol = 0
    if form == "IG":
        for y in range(NP):
            part_i_viol |= y_set[y] & up_a[y]
    else:
        for z in range(NP):
            part_i_viol |= z_set[z] & dn_a[z]

    band = [up_a[x] & dn_a[x] for x in range(NP)]
    inv = components_invariant(band, edges)
    holds = (~part_i_viol) & (~inv) & full_mask
    return holds, part_i_viol, inv


def run_replay(w50_path: pathlib.Path, chunk_size: int = 16384) -> dict:
    w50 = int(w50_path.read_text(encoding="utf-8").strip())
    t0 = time.time()
    total_g = 0
    tally = {(k, f): [0, 0, 0] for k in ("IG", "DG") for f in ("IG", "DG")}

    for chunk in iter_G_chunks(chunk_size):
        k_len = len(chunk)
        total_g += k_len
        full_mask = (1 << k_len) - 1
        gp = pack_bitplanes(chunk)
        for kind in ("IG", "DG"):
            edges = build_edges(kind, gp, full_mask)
            y_set, z_set = compute_YZ(w50, edges)
            for form in ("IG", "DG"):
                holds, pi, inv = eval_crit(form, y_set, z_set, edges, full_mask)
                rec = tally[(kind, form)]
                rec[0] += holds.bit_count()
                rec[1] += pi.bit_count()
                rec[2] += (inv & (~pi) & full_mask).bit_count()

    elapsed = time.time() - t0
    return {
        "total_g": total_g,
        "w50": w50,
        "tally": {f"{k}_{f}": {"hold": v[0], "part_i_violated": v[1], "invariant_component": v[2]}
                  for (k, f), v in tally.items()},
        "discharged": all(v[0] == 0 for v in tally.values()),
        "elapsed_seconds": round(elapsed, 2),
    }


def _sha256(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


if __name__ == "__main__":
    here = pathlib.Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description="Exhaustive 7,828,354 x 4 W50 certificate replay")
    parser.add_argument("w50_file", nargs="?", type=pathlib.Path, default=here / "W50.txt")
    parser.add_argument(
        "--check-only",
        action="store_true",
        help="Verify counts against existing replay_cand50_manifest.json without writing files.",
    )
    parser.add_argument(
        "--write-manifest",
        action="store_true",
        help="Write replay_cand50.out and replay_cand50_manifest.json.",
    )
    args = parser.parse_args()

    w50_file = args.w50_file
    res = run_replay(w50_file)
    assert res["total_g"] == 7828354, res["total_g"]

    lines = [
        f"monotone g+ on 6 rail bits: {res['total_g']} (Dedekind M(6) = 7828354)"
    ]
    for kind in ("IG", "DG"):
        for form in ("IG", "DG"):
            r = res["tally"][f"{kind}_{form}"]
            lines.append(
                f"first={kind} second={form}: criterion holds for {r['hold']} g | "
                f"part(i) violated {r['part_i_violated']} | invariant component {r['invariant_component']}"
            )
    status = "DISCHARGED" if res["discharged"] else "FAILED"
    lines.append(f"certificate {status} ({res['elapsed_seconds']:.0f}s)")
    out_text = "\n".join(lines) + "\n"
    print(out_text, end="")

    out_path = here / "replay_cand50.out"
    manifest_path = here / "replay_cand50_manifest.json"
    if args.write_manifest and not args.check_only:
        out_path.write_bytes(out_text.encode("utf-8"))
        manifest = {
            "w50_txt_sha256": _sha256(w50_file),
            "replay_cand50_py_sha256": _sha256(pathlib.Path(__file__).resolve()),
            "replay_cand50_out_sha256": _sha256(out_path),
            "dedekind_M6": res["total_g"],
            "discharged": res["discharged"],
            "elapsed_seconds": res["elapsed_seconds"],
            "tally": res["tally"],
        }
        manifest_path.write_bytes((json.dumps(manifest, indent=2) + "\n").encode("utf-8"))
    elif manifest_path.exists():
        frozen = json.loads(manifest_path.read_text(encoding="utf-8"))
        assert frozen["dedekind_M6"] == res["total_g"] == 7828354
        assert frozen["discharged"] == res["discharged"] is True
        assert frozen["tally"] == res["tally"]
        assert frozen["w50_txt_sha256"] == _sha256(w50_file)

    if not res["discharged"]:
        sys.exit(1)
