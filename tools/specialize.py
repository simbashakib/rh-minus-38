"""Construct a proof of the pinned Mathlib proposition using the modulus-one case only."""

import copy
import functools
import json

from deps import free, refs, spine
from explore import expr

# This script is for the hash-pinned MIT compact export only.
assert expr(93308900)["const"] == {"name": 328854, "us": []}
assert spine(93308903) == (93308901, [93308902])
assert [expr(i)["const"]["name"] for i in (93308901, 93308902)] == [336134, 337518]
assert expr(6357026)["lam"]["body"] == 6357025
calls = [spine(i) for i in (6357017, 6356930)]
args = (976, 44734, 6356837)  # 1 : Nat, NeZero 1, 1 : DirichletCharacter ℂ 1
assert all(expr(h) == {"ie": h, "bvar": 1} and tuple(xs[:3]) == args for h, xs in calls)
assert all(free(i) == 0 for i in args)
out = []


def emit(t):
    t["ie"] = 93308901 + len(out)
    out.append(t)
    return t["ie"]


# Strip q, its instance and χ from the actual proof term. Substitute CLOSED
# arguments simultaneously, in reverse index order, below any further binders.
body = 93308899
for _ in args:
    body = expr(body)["lam"]["body"]
assert free(body) == 3


@functools.lru_cache(None)
def subst(i, depth, zeta=False):
    if free(i) <= depth:
        return i
    t = expr(i)
    if zeta:
        h, xs = spine(i)
        if expr(h).get("bvar") == depth:
            assert tuple(xs[:3]) == args and len(xs) == 4 and free(xs[3]) <= depth
            uses.add(i)
            return emit({"app": {"arg": xs[3], "fn": special}})
    elif "bvar" in t:
        return args[2 - (t["bvar"] - depth)]
    r = copy.deepcopy(t)
    for n, k, j, b in refs(t):
        r[n][k] = subst(j, depth + b, zeta)
    return emit(r)


special = subst(body, 0)
uses = set()
result = subst(6357025, 0, True)
assert uses == {6357017, 6356930}
out.append(
    {
        "thm": {
            "all": [1356735],
            "levelParams": [],
            "name": 1356735,
            "type": 93308900,
            "value": result,
        }
    }
)
with open("ending", "w") as w:
    for row in out:
        print(json.dumps(row, separators=(",", ":"), sort_keys=True), file=w)
print(
    "Specialized nonvanishing:",
    special,
    "; RH proof:",
    result,
    "; calls:",
    sorted(uses),
)
