"""Unoptimized coordinate operations, independent of the native bitset kernels.

The origin is at the upper left of layer zero. x increases to the right, y
down, then z advances. A '#' denotes one occupied cell. The distance routines
use only the Python standard library.
"""
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import product
from math import prod


def require(ok, message):
    if not ok:
        raise ValueError(message)


def encode(rows, w):
    require(all(0 <= value < (1 << w) for value in rows), "row out of range")
    return "".join("#" if value >> j & 1 else "." for value in rows for j in range(w))


def pair(dim, on, off):
    return dim, encode(on, dim[0]), encode(off, dim[0])


def repeated(r, s, stretch=1):
    """r clean conducting rows, s insulating columns, optional x dilation."""
    require(min(r, s, stretch) > 0, "positive dimensions required")
    width = 7*s + 5
    P = sum(3 << (7*i) for i in range(s+1)) + sum(16 << (7*i) for i in range(s))
    Q = 1 + sum(64 << (7*i) for i in range(s))
    A = [P, Q + (P << 1) + (P << 3), (Q << 1) + (Q << 3)]
    B = [P + (P << 2), Q + (Q << 2) + (P << 3), Q << 3]

    def widen(rows):
        return "".join(bit * stretch for row in rows for _ in range(r)
                       for bit in encode([row], width))
    return (width*stretch, 3*r, 1), widen(A), widen(B)


def pilot():
    offsets = (0, 1, 2, 3, 0, 0, 3, 2, 1, 0)
    def apply(pattern):
        return "".join("."*k + pattern + "."*(3-k) for k in offsets)
    return (11, 10, 1), apply("##..####"), apply("####..##")


EXAMPLES = {
    "plane": pair((6, 9, 1), [63, 12, 63, 12, 21, 34, 17, 34, 17],
                  [51, 0, 51, 0, 29, 46, 29, 46, 21]),
    "slim": pair((5, 11, 1), [5, 11, 6, 28, 4, 21, 11, 6, 28, 4, 16],
                 [5, 1, 14, 22, 12, 21, 1, 14, 22, 12, 16]),
    "stacked": pair((6, 5, 2), [63, 12, 21, 34, 17, 63, 12, 42, 17, 34],
                    [51, 0, 29, 46, 21, 51, 0, 46, 29, 42]),
    "spatial": pair((8, 4, 2), [5, 63, 215, 102, 1, 42, 226, 60],
                    [15, 119, 183, 68, 3, 112, 174, 40]),
    "forced": pair((7, 5, 2), [30, 34, 46, 75, 4, 48, 115, 116, 88, 32],
                   [10, 58, 6, 109, 6, 16, 113, 118, 104, 48]),
    "corners": pair((6, 6, 2), [1, 11, 34, 34, 62, 12]*2, [3, 19, 32, 46, 46, 8]*2),
    "strip": pair((12, 3, 1), [1300, 4095, 3224], [260, 3003, 4030]),
    "pilot": pilot(),
    "repeater": repeated(3, 3),
}


@lru_cache(None)
def sites(dim):
    w, h, d = dim
    return tuple((x, y, z) for z in range(d) for y in range(h) for x in range(w))


def points(text, dim):
    require(set(text) <= set(".#") and len(text) == prod(dim), "malformed mask")
    return frozenset(p for p, c in zip(sites(dim), text) if c == "#")


def picture(mask, dim):
    return "".join("#" if p in mask else "." for p in sites(dim))


def signature(mask):
    return Counter((x-i, y-j, z-k) for x, y, z in mask for i, j, k in mask)


@lru_cache(None)
def symmetries(dim):
    index = {p: i for i, p in enumerate(sites(dim))}
    maps = set()
    w, h, d = dim
    for flip in product((0, 1), repeat=3):
        for swap in range(1 + int(h == d)):
            def transform(p):
                x, y, z = (l-1-v if f else v for v, l, f in zip(p, dim, flip))
                return (x, z, y) if swap else (x, y, z)
            maps.add(tuple(index[transform(p)] for p in sites(dim)))
    return tuple(sorted(maps))


def orbit(dim, a, b):
    return sorted({("".join(a[i] for i in p), "".join(b[i] for i in p))
                   for p in symmetries(dim)})


def canonical(dim, a, b):
    return (dim, *orbit(dim, a, b)[0])


@lru_cache(None)
def neighbours(dim, axes=(0, 1, 2), diagonal=False):
    steps = [ds for ds in product((-1, 0, 1), repeat=3)
             if sum(map(abs, ds)) in (range(1, 4) if diagonal else (1,))
             and all(k in axes or ds[k] == 0 for k in range(3))]
    def around(p):
        for a, b, c in steps:
            t = (p[0]+a, p[1]+b, p[2]+c)
            if all(0 <= v < n for v, n in zip(t, dim)):
                yield t
    return {p: tuple(around(p)) for p in sites(dim)}


def path(mask, dim, axes=(0, 1, 2), diagonal=False):
    graph = neighbours(dim, axes, diagonal)
    queue = [p for p in sites(dim) if p[0] == 0 and p in mask]
    parent = dict.fromkeys(queue)
    for p in queue:
        if p[0] == dim[0]-1:
            out = []
            while p is not None:
                out.append(p)
                p = parent[p]
            return out[::-1]
        for q in graph[p]:
            if q in mask and q not in parent:
                parent[q] = p
                queue.append(q)
    return []


def additions(mask, dim, axes=(0, 1, 2)):
    """0-1 shortest paths. Visiting an empty vertex costs one."""
    graph = neighbours(dim, axes)
    starts = [p for p in sites(dim) if p[0] == 0]
    queue = deque(sorted(starts, key=lambda p: p not in mask))
    best = {p: int(p not in mask) for p in starts}
    parent = dict.fromkeys(starts)
    while queue:
        p = queue.popleft()
        for q in graph[p]:
            cost = best[p] + (q not in mask)
            if cost >= best.get(q, prod(dim)+1):
                continue
            best[q], parent[q] = cost, p
            (queue.appendleft if q in mask else queue.append)(q)
    finish = min((p for p in best if p[0] == dim[0]-1), key=best.get)
    p, add = finish, []
    while p is not None:
        if p not in mask:
            add.append(p)
        p = parent[p]
    return best[finish], tuple(add[::-1])


def deletions(mask, dim):
    """Integral max-flow with a unit-capacity in/out split at every site."""
    source, sink = "L", "R"
    big = len(mask) + 1
    capacity = defaultdict(dict)

    def edge(i, j, value):
        capacity[i][j] = value
        capacity[j][i] = 0

    for p in sorted(mask):
        edge((p, 0), (p, 1), 1)
        if p[0] == 0:
            edge(source, (p, 0), big)
        if p[0] == dim[0]-1:
            edge((p, 1), sink, big)
        for t in neighbours(dim)[p]:
            if t in mask:
                edge((p, 1), (t, 0), big)
    flow = 0
    while True:
        queue = [source]
        parent = {source: None}
        for i in queue:
            if i == sink:
                break
            for j, cap in capacity[i].items():
                if cap and j not in parent:
                    parent[j] = i
                    queue.append(j)
        if sink not in parent:
            cut = sorted(p for p in mask if (p, 0) in parent and (p, 1) not in parent)
            require(len(cut) == flow, "flow/cut mismatch")
            return flow, tuple(cut)
        flow += 1
        j = sink
        while j != source:
            i = parent[j]
            capacity[i][j] -= 1
            capacity[j][i] += 1
            j = i


def check(dim, a, b, one_edit=True):
    A, B = points(a, dim), points(b, dim)
    w, h, d = dim
    require(all(p[0] not in (0, w-1) for p in A ^ B), "contact mismatch")
    for i, length in enumerate(dim):
        require({0, length-1} <= {p[i] for p in A | B}, "unpadded joint box required")
    ac = signature(A)
    require(ac == signature(B), "aperiodic correlations differ")
    require(bool(path(A, dim)) and not path(B, dim), "incorrect crossing")
    if one_edit:
        for p in sites(dim):
            require(path(A ^ {p}, dim), f"on fails at {p}")
            require(not path(B ^ {p}, dim), f"off fails at {p}")
    k, cut = deletions(A, dim)
    l, bridge = additions(B, dim)
    require(not path(A - set(cut), dim) and path(B | set(bridge), dim), "bad edit set")
    xy = additions(A, dim, (0, 1))[0]
    xz = additions(A, dim, (0, 2))[0]
    require(signature(set(sites(dim))-A) != signature(set(sites(dim))-B), "complement")
    no_corner = not path(B,dim,diagonal=True)
    robust_corner = no_corner and all(not path(B | {p},dim,diagonal=True)
                                      for p in set(sites(dim))-B)
    return dict(shape=dim, on=a, off=b, orbit=len(orbit(dim, a, b)), count=len(A),
                changed=len(A ^ B), lags=len(ac), kappa=k, lam=l, cut=cut, bridge=bridge,
                xy_cost=xy, xz_cost=xz, corners=not no_corner, corner_robust=robust_corner)


if __name__ == "__main__":
    for name, (shape, a, b) in EXAMPLES.items():
        info = check(shape, a, b, name != "strip")
        print(name, {k:v for k,v in info.items() if k not in ("on", "off")})
