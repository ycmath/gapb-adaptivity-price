"""Legacy v0.3 prototype comparison script between K3 preservation and D4 1-gate cost
at arity n=2. Originally read unarchived `b3.py` and `nu_igdg.npy` from an external prototype workspace.

For active pure-stdlib verification of the 81 equivariant n=2 K3 functions (costs 0:13, 1:40, 2:28),
run `verification/verify_gapb_all.py`.
"""
import json, pathlib

from k3 import setup, deck

HERE = pathlib.Path(__file__).resolve().parent
pts, s, bot, pairs, covers, funcs = setup(2)


def nuK3():
    import k3
    PI = {p: k for k, p in enumerate(pairs)}
    full = (1 << len(pairs)) - 1
    D = {f: sum(1 << PI[(x, z)] for (x, z) in pairs if not k3.le(f[x], f[z])) for f in funcs}
    nuv = {}
    states = {full}
    t = 0
    while len(nuv) < len(funcs):
        for f in funcs:
            if f not in nuv and any(D[f] & S == 0 for S in states):
                nuv[f] = t
        new = set()
        for S in states:
            av = [f for f in funcs if D[f] & S == 0]
            for g in av:
                for h in av:
                    r = [h[i] if g[i] == 0 else g[i] for i in range(len(pts))]
                    new.add(S & ~sum(1 << PI[(x, z)] for (x, z) in pairs if not k3.le(r[x], r[z])))
        states = new
        t += 1
    return nuv


NUK = nuK3()
