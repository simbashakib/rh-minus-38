import functools
import sys

from explore import expr

sys.setrecursionlimit(30000)


def refs(t):
    for n in ("lam", "letE", "app", "forallE", "proj"):
        if n in t:
            for k in ("type", "value", "body", "arg", "fn", "struct"):
                if k in t[n]:
                    yield n, k, t[n][k], int(k == "body")


def spine(i):
    args = []
    while "app" in (t := expr(i)):
        args.append(t["app"]["arg"])
        i = t["app"]["fn"]
    return i, args[::-1]


@functools.lru_cache(None)
def free(i):
    t = expr(i)
    if "bvar" in t:
        return t["bvar"] + 1
    return max([0] + [free(j) - b for _, _, j, b in refs(t)])
