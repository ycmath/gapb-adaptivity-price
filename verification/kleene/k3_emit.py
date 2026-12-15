"""Legacy v0.3 prototype helper that originally ingested external working-directory data
(`b3.py`, `nu_igdg.npy`) to emit the n=2 K3 witness JSON (`k3_witness.json`).

In v0.4+, all K3 separation witnesses are formally verified in Lean (`GapB/Kleene.lean`,
`GapB/KleeneComplete.lean`) and checked in pure Python stdlib via `verification/verify_gapb_all.py`.
"""
import itertools as it, json, pathlib

import k3
from k3_crit import critK3, pts, s, funcs, rel, plus, N

HERE = pathlib.Path(__file__).resolve().parent


def _load_legacy_d4_table():
    missing = [name for name in ("b3.py", "nu_igdg.npy", "twogate.py") if not (HERE / name).exists()]
    if missing:
        raise FileNotFoundError(
            "Legacy prototype inputs are not redistributed in v0.4 (use Lean GapB/Kleene*.lean "
            f"and verification/verify_gapb_all.py instead); missing: {missing}"
        )
    raise RuntimeError("Legacy loader disabled; use Lean/stdlib verification pipeline.")
