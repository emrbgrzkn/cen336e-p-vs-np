"""Formula families used in the experiments: Tseitin formulas on 3-regular graphs.

Tseitin(G): one variable per edge of G.  For every vertex v the parity of the
edges at v must equal a charge c(v) in {0, 1}.  A vertex of degree 3 gives the
4 clauses that forbid the 4 assignments of its edges with the wrong parity.

Why it is unsatisfiable when the total charge is odd (and G is connected):
add up all the vertex constraints mod 2.  Every edge is counted twice (once at
each end), so the left-hand side is 0, while the right-hand side is the total
charge, which is 1.  This is the handshake lemma, and it is also all that
Gaussian elimination needs to see; see gauss_vs_dpll.py.

Only the standard library is used.
"""
from __future__ import annotations

import itertools
import random

# small 3-regular graphs, as edge lists on vertices 0..V-1
K4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
K33 = [(a, b) for a in (0, 1, 2) for b in (3, 4, 5)]
PRISM = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
CUBE = [(a, a ^ (1 << i)) for a in range(8) for i in range(3) if a < a ^ (1 << i)]
PETERSEN = ([(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)]
            + [(5 + i, 5 + (i + 2) % 5) for i in range(5)])
HEAWOOD = ([(i, (i + 1) % 14) for i in range(14)]
           + [(i, (i + 5) % 14) for i in range(0, 14, 2)])

NAMED = {"K4": K4, "K3,3": K33, "prism": PRISM, "cube": CUBE,
         "Petersen": PETERSEN, "Heawood": HEAWOOD}

# F5: the 5-variable counterexample to Lemma 5 found by min_counterexample.py
# (results/min_counterexample.json).  Two clauses on each of the 10 triples of
# {1,..,5}.  Read as constraints:
#   x1 = x2  forces x3 = x4 = x5 = x1          (triples 123, 124, 125)
#   x3 = x4, x3 = x5 or x4 = x5  force x1 = x2 = that value   (the other six
#   triples containing 1 or 2)
#   x3, x4, x5 are not all equal                (triple 345)
# Unsatisfiable: two of x3, x4, x5 are equal, so x1 = x2 equals them, so all
# five are equal, contradicting the last line.
F5 = [(-1, -2, 3), (1, 2, -3), (-1, -2, 4), (1, 2, -4), (-1, -2, 5), (1, 2, -5),
      (-1, 3, 4), (1, -3, -4), (-1, 3, 5), (1, -3, -5), (-1, 4, 5), (1, -4, -5),
      (-2, 3, 4), (2, -3, -4), (-2, 3, 5), (2, -3, -5), (-2, 4, 5), (2, -4, -5),
      (-3, -4, -5), (3, 4, 5)]


def normalise(edges):
    return sorted({(min(a, b), max(a, b)) for a, b in edges})


def vertices(edges):
    return sorted({v for e in edges for v in e})


def is_connected(edges) -> bool:
    vs = vertices(edges)
    if not vs:
        return True
    adj = {v: [] for v in vs}
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    seen, stack = {vs[0]}, [vs[0]]
    while stack:
        for w in adj[stack.pop()]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == len(vs)


def random_3_regular(V: int, seed: int):
    """Uniform-ish random simple connected 3-regular graph on V (even) vertices,
    by the configuration model with rejection."""
    if V % 2 or V < 4:
        raise ValueError("V must be even and >= 4")
    rng = random.Random(seed)
    while True:
        points = [v for v in range(V) for _ in range(3)]
        rng.shuffle(points)
        edges = set()
        ok = True
        for i in range(0, len(points), 2):
            a, b = points[i], points[i + 1]
            e = (min(a, b), max(a, b))
            if a == b or e in edges:
                ok = False
                break
            edges.add(e)
        if ok and is_connected(edges):
            return sorted(edges)


def tseitin(edges, odd_vertex=0, charges=None):
    """Tseitin formula of the graph.  Default charges: 1 at odd_vertex, 0 elsewhere
    (total charge odd, so the formula is unsatisfiable on a connected graph).
    Returns (formula, number_of_variables, {edge: variable})."""
    edges = normalise(edges)
    var = {e: i + 1 for i, e in enumerate(edges)}
    if charges is None:
        charges = {v: int(v == odd_vertex) for v in vertices(edges)}
    incident = {v: [] for v in vertices(edges)}
    for e in edges:
        for v in e:
            incident[v].append(var[e])
    formula = []
    for v, xs in incident.items():
        for a in itertools.product((0, 1), repeat=len(xs)):
            if sum(a) % 2 != charges[v]:
                # the clause falsified exactly by assignment a on these variables
                formula.append(tuple(x if bit == 0 else -x for x, bit in zip(xs, a)))
    return formula, len(edges), var


def xor_system(edges, odd_vertex=0):
    """The same instance as a linear system over GF(2): (rows, rhs) with one row per
    vertex, as a bitmask over the edge variables."""
    edges = normalise(edges)
    var = {e: i for i, e in enumerate(edges)}
    rows, rhs = [], []
    for v in vertices(edges):
        m = 0
        for e in edges:
            if v in e:
                m |= 1 << var[e]
        rows.append(m)
        rhs.append(int(v == odd_vertex))
    return rows, rhs


def edge_expansion(edges) -> int:
    """e(G) of Ben-Sasson & Wigderson (2001): the minimum number of edges leaving a
    vertex set S with |V|/3 <= |S| <= 2|V|/3.  Their theorem: every resolution
    refutation of Tseitin(G) (G connected, odd total charge) contains a clause of
    width >= e(G).

    Exact, by visiting all 2^|V| vertex sets in Gray-code order: consecutive sets
    differ in one vertex v, so the cut changes by deg(v) - 2|N(v) & S| (adding v)
    or by 2|N(v) & S| - deg(v) (removing v).  Fine up to |V| ~ 24."""
    vs = vertices(edges)
    idx = {v: i for i, v in enumerate(vs)}
    V = len(vs)
    nbr = [0] * V
    for a, b in normalise(edges):
        nbr[idx[a]] |= 1 << idx[b]
        nbr[idx[b]] |= 1 << idx[a]
    deg = [m.bit_count() for m in nbr]
    lo, hi = -(-V // 3), (2 * V) // 3          # ceil(V/3) .. floor(2V/3)
    S = cut = size = 0
    best = None
    for i in range(1, 1 << V):
        v = (i & -i).bit_length() - 1          # the vertex that enters or leaves S
        inside = (nbr[v] & S).bit_count()
        if S >> v & 1:
            cut += 2 * inside - deg[v]
            size -= 1
        else:
            cut += deg[v] - 2 * inside
            size += 1
        S ^= 1 << v
        if lo <= size <= hi and (best is None or cut < best):
            best = cut
    return best


def edge_expansion_slow(edges) -> int:
    """The same quantity by direct counting over all subsets (for checking)."""
    vs = vertices(edges)
    idx = {v: i for i, v in enumerate(vs)}
    V = len(vs)
    lo, hi = -(-V // 3), (2 * V) // 3
    emask = [(1 << idx[a]) | (1 << idx[b]) for a, b in normalise(edges)]
    best = None
    for S in range(1, 1 << V):
        if lo <= S.bit_count() <= hi:
            cut = sum(1 for m in emask if (S & m) and (S & m) != m)
            best = cut if best is None else min(best, cut)
    return best
