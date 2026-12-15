"""Pure-stdlib cross-check of `replay_cand50.py` (zero third-party imports):
(a) closed-form max-cut rows `build_edges` == literal `relIG`/`relDG` from D4 semantics;
(b) bit-parallel Lean-form `eval_crit` == scalar 2-colouring transcription of `CritIG` / `CritDG`.
"""

from __future__ import annotations

import pathlib
import random
import sys

from replay_cand50 import (
    NP,
    SW,
    TOP,
    build_edges,
    compute_YZ,
    enum_G,
    eval_crit,
    pack_bitplanes,
)


def val(gp: int, x: int) -> tuple[bool, bool]:
    return (((gp >> x) & 1) == 1, ((gp >> SW[x]) & 1) == 1)


def le(a: tuple[bool, bool], b: tuple[bool, bool]) -> bool:
    return (not a[0] or b[0]) and (not a[1] or b[1])


Uv = (False, False)
Cv = (True, True)


def IG(v: tuple[bool, bool], c: tuple[bool, bool]) -> tuple[bool, bool]:
    return c if v == Uv else v


def DG(v: tuple[bool, bool], c: tuple[bool, bool]) -> tuple[bool, bool]:
    return c if v == Cv else v


def literal_rel(kind: str, gp: int) -> list[list[bool]]:
    rel = [[False] * NP for _ in range(NP)]
    for x in range(NP):
        for z in range(NP):
            if (x & z) != x:
                continue
            if kind == "IG":
                rel[x][z] = le(IG(val(gp, x), Uv if x == 0 else Cv), IG(val(gp, z), Uv if z == 0 else Cv))
            else:
                rel[x][z] = le(DG(val(gp, x), Cv if x == TOP else Uv), DG(val(gp, z), Cv if z == TOP else Uv))
    return rel


def scalar_crit(form: str, f1_mask: int, rel: list[list[bool]]) -> bool:
    dec = [(y, z) for y in range(NP) for z in range(NP) if rel[y][z] and ((f1_mask >> y) & 1) and not ((f1_mask >> z) & 1)]
    ys = {y for y, _ in dec}
    zs = {z for _, z in dec}
    a_set = (zs | {SW[w] for w in zs}) if form == "IG" else (ys | {SW[w] for w in ys})
    if form == "IG" and any(rel[a][y] for y in ys for a in a_set):
        return False
    if form == "DG" and any(rel[z][a] for z in zs for a in a_set):
        return False
    band = [w for w in range(NP) if any(rel[a][w] for a in a_set) and any(rel[w][a] for a in a_set)]
    col: dict[int, int] = {}
    for w0 in band:
        if w0 in col:
            continue
        col[w0] = 0
        stack = [w0]
        while stack:
            u = stack.pop()
            nbrs = [(v, 0) for v in band if rel[u][v] or rel[v][u]] + [(SW[u], 1)]
            for v, par in nbrs:
                c = col[u] ^ par
                if v in col:
                    if col[v] != c:
                        return False
                else:
                    col[v] = c
                    stack.append(v)
    return True


def run_crosscheck(w50_path: pathlib.Path, sample_count: int = 400, seed: int = 20260924) -> tuple[int, int, int]:
    w50 = int(w50_path.read_text(encoding="utf-8").strip())
    random.seed(seed)
    g_list = enum_G()
    indices = random.sample(range(len(g_list)), sample_count)
    bad_rows = 0
    bad_crit = 0
    tot = 0
    for gi in indices:
        gp = g_list[gi]
        bp = pack_bitplanes([gp])
        for kind in ("IG", "DG"):
            edges = build_edges(kind, bp, 1)
            rel = literal_rel(kind, gp)
            for x in range(NP):
                for z in range(NP):
                    if bool(edges[x][z] & 1) != rel[x][z]:
                        bad_rows += 1
            y_set, z_set = compute_YZ(w50, edges)
            for form in ("IG", "DG"):
                holds, _, _ = eval_crit(form, y_set, z_set, edges, 1)
                tot += 1
                if bool(holds & 1) != scalar_crit(form, w50, rel):
                    bad_crit += 1
    return bad_rows, bad_crit, tot


if __name__ == "__main__":
    here = pathlib.Path(__file__).resolve().parent
    w50_file = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else (here / "W50.txt")
    bad_rows, bad_crit, tot = run_crosscheck(w50_file)
    out = (
        f"closed-form rows vs literal relIG/relDG mismatches: {bad_rows}\n"
        f"vectorised vs scalar Lean-form criterion mismatches: {bad_crit} / {tot}\n"
    )
    print(out, end="")
    (here / "replay_crosscheck.out").write_bytes(out.encode("utf-8"))
    if bad_rows != 0 or bad_crit != 0:
        sys.exit(1)
