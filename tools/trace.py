"""Make an open-term trace for independent beta reduction with Lean.Expr."""

import json
from pathlib import Path

from deps import free, refs
from explore import expr

new = {}
for line in Path("ending").read_text().splitlines():
    r = json.loads(line)
    if "ie" in r:
        new[r["ie"]] = r
    else:
        result = r["thm"]["value"]
seen = set()


def emit(i):
    if i in seen:
        return
    seen.add(i)
    if i not in new and free(i) == 0 and i not in (93308899, 6357026):
        print(i, "atom")
        return
    r = new[i] if i in new else expr(i)
    (tag,) = set(r) - {"ie"}
    if tag == "bvar":
        print(i, "bvar", r[tag])
        return
    assert tag in ("forallE", "app", "lam", "letE", "proj")
    args = {k: j for _, k, j, _ in refs(r)}
    for j in args.values():
        emit(j)
    ks = {
        "forallE": ["type", "body"],
        "lam": ["type", "body"],
        "letE": ["type", "value", "body"],
        "app": ["fn", "arg"],
        "proj": ["struct"],
    }[tag]
    print(i, tag, *(args[k] for k in ks))


for i in (93308899, 6357026, 976, 44734, 6356837, result):
    emit(i)
