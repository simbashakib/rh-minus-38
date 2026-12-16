import functools
import json
import mmap
import struct


def mapping(p):
    with open(p, "rb") as m:
        return mmap.mmap(m.fileno(), 0, access=mmap.ACCESS_READ)


f = mapping("full.ndjson")
idx = mapping("expr.idx")


@functools.lru_cache(None)
def expr(i):
    k = struct.unpack_from("<Q", idx, 8 * i)[0]
    return json.loads(f[k : f.find(b"\n", k)])
