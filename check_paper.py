"""Exact checks for "Every Holographic Entropy Inequality Is Visible to Four Parties".

Standard library only (Python 3.8+), integer and rational arithmetic. Usage: python3 check_paper.py
Minimal cuts are found by trying all colorings. Parties are 0..n-1, other vertices n, n+1, ...
"""
import itertools, random
from fractions import Fraction as Fr
from math import comb


def groupings(n):
    def rec(k, m, pre):
        if k == n:
            yield tuple(pre)
            return
        for c in range(m + 1):
            yield from rec(k + 1, max(m, c + 1), pre + [c])
    return [P for P in rec(0, 0, []) if max(P) > 0]


def canon(P):
    ids = {}
    return tuple(ids.setdefault(x, len(ids)) for x in P)


def group(text, n):
    """'AD:BE:C' -> (0, 1, 2, 0, 1)"""
    P = [None] * n
    for k, g in enumerate(text.split(":")):
        for ch in g:
            P["ABCDEF".index(ch)] = k
    return canon(P)


def cut(n, k, E, P):
    best = None
    for c in itertools.product(range(max(P) + 1), repeat=k):
        col = P + c
        s = sum(w for (u, v), w in E.items() if col[u] != col[v])
        best = s if best is None or s < best else best
    return best


def vec(n, k, E):
    return [cut(n, k, E, P) for P in groupings(n)]


def star(w):
    n = len(w)
    return vec(n, 1, {(i, n): x for i, x in enumerate(w) if x})


def star_formula(w):
    return [sum(w) - max(sum(x for x, q in zip(w, P) if q == g) for g in set(P)) for P in groupings(len(w))]


def add(*v):
    return [sum(t) for t in zip(*v)]


def mul(a, v):
    return [a * x for x in v]


def Sigma(w):
    return add(*[star(q) for q in sorted(set(itertools.permutations(w)))])


def rank(M):
    M = [[Fr(x) for x in r] for r in M]
    r = 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c]), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        for i in range(r + 1, len(M)):
            f = M[i][c] / M[r][c]
            if f:
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        r += 1
    return r


def blocks(n):
    return [tuple(int(i in T) for i in range(n)) for k in (2, 3, 4) if k <= n for T in itertools.combinations(range(n), k)]


# --- section 2: star formula, and section 1: number of groupings and of building blocks
for w in itertools.product(range(4), repeat=4):
    assert star(w) == star_formula(w)
assert len(groupings(8)) == 4139 and len(blocks(8)) == 154 and len(blocks(12)) == 781 and len(blocks(5)) == 25

# --- section 3: identity for four parties; the 11 blocks and three trees span all 14 coordinates
tree = lambda a, b, c, d: vec(4, 2, {(a, 4): 1, (b, 4): 1, (4, 5): 1, (c, 5): 1, (d, 5): 1})
H = [tree(0, 1, 2, 3), tree(0, 2, 1, 3), tree(0, 3, 1, 2)]
assert add(*H, star((1, 1, 1, 2))) == add(mul(2, star((1, 1, 1, 1))), star((1, 1, 0, 1)), star((1, 0, 1, 1)), star((0, 1, 1, 1)))
assert rank([star(w) for w in blocks(4)] + H) == 14 and rank([star(w) for w in blocks(3)]) == 4


# --- section 4: the family G(t)
def G(n, order, J, t, with_p, T):
    p, i, j = order
    E, x, nxt = {}, n, n + 1

    def e(u, v, w):
        E[(min(u, v), max(u, v))] = E.get((min(u, v), max(u, v)), 0) + w
    e(i, x, 3 * T + t)
    e(j, x, 3 * T)
    for r, q in J:
        w = 2 * 3 ** r
        if len(q) == 1:
            e(q[0], x, w)
        else:
            y, nxt = nxt, nxt + 1
            e(i, y, 3 * T); e(q[0], y, 2 * T); e(q[1], y, 2 * T); e(x, y, w)
    if with_p:
        e(p, x, 1)
    return nxt - n, E


def h(n, order, J, t, T, P):
    return cut(n, *G(n, order, J, t, 1, T), P) - cut(n, *G(n, order, J, t, 0, T), P)


def predicted(n, order, legs, t, P):
    p, i, j = (P[z] for z in order)
    if p == i == j:
        return 0
    if p not in (i, j):
        return 1
    g = [P[q[0]] if len(q) == 1 or P[q[0]] == P[q[1]] else i for q in legs]
    d = sum(2 * 3 ** r * ((c == i) - (c == j)) for r, c in enumerate(g))
    return int(t < -d) if p == i else int(t > -d)


equations = set()
for order in itertools.permutations(range(5), 3):
    legs = [(u,) for u in range(5) if u not in order]
    A, T = list(enumerate(legs)), 9
    table = {P: [h(5, order, A, t, T, P) for t in range(-T, T + 1)] for P in groupings(5)}
    for P in groupings(5):
        assert table[P] == [predicted(5, order, legs, t, P) for t in range(-T, T + 1)]
        S = lambda J: sum(h(5, order, J, t, T, P) for t in range(-T, T + 1))
        assert sum(table[P]) == S([A[0]]) + S([A[1]]) - S([])
    for k in range(2 * T):
        row = tuple(table[P][k] - table[P][k + 1] for P in groupings(5))
        if any(row):
            equations.add(row)
bell = tuple(star((1, 1, 0, 0, 0)))
assert rank(sorted(equations) + [bell]) == 51            # the jumps and one Bell pair fix all coefficients

rng = random.Random(4)
for _ in range(60):
    order = tuple(rng.sample(range(6), 3))
    R = [v for v in range(6) if v not in order]
    legs, T, P = [(u,) for u in R] + list(itertools.combinations(R, 2)), 3 ** 6, rng.choice(groupings(6))
    for t in {-T, T, 0} | {s * sum(2 * 3 ** r * e for r, e in enumerate(eps)) - o for eps in [[rng.choice((-1, 0, 1)) for _ in legs]] for s in (1, -1) for o in (0, 1)}:
        if abs(t) <= T:
            assert h(6, order, list(enumerate(legs)), t, T, P) == predicted(6, order, legs, t, P)

# --- section 5: constants, example, symmetric five-party signals
def F(c, v, n):
    return sum(x * v[groupings(n).index(P)] for P, x in c.items())


def H_vec(n):
    return add(*[star_formula(w) for w in blocks(n)])


def comb_of(n, text):
    c = {}
    for t in text.split():
        k, g = t.split("*")
        c[group(g, n)] = c.get(group(g, n), 0) + int(k)
    return c


def kappa(n, facets):
    v, worst = H_vec(n), Fr(0)
    for text in facets:
        for s in itertools.permutations(range(n)):
            c = {}
            for P, x in comb_of(n, text).items():
                Q = canon(tuple(P[s[i]] for i in range(n)))
                c[Q] = c.get(Q, 0) + x
            assert F(c, v, n) > 0
            worst = max(worst, Fr(sum(map(abs, c.values())), F(c, v, n)))
    return worst


assert kappa(3, ["1*A:BC 1*B:AC -1*A:B:C", "2*A:B:C -1*A:BC -1*B:AC -1*C:AB"]) == 5
assert kappa(4, ["1*C:ABD 1*D:ABC -1*AB:C:D", "2*AB:C:D -1*AB:CD -1*C:ABD -1*D:ABC",
                 "1*A:B:C:D -1*AD:B:C -1*A:BC:D 1*AD:BC",
                 "-1*A:B:C:D 1*AD:B:C 1*A:BD:C 1*A:B:CD -1*A:BCD -1*B:ACD -1*C:ABD",
                 "-1*A:B:C:D 1*AD:B:C 1*A:BC:D 1*AB:CD 1*AC:BD -1*A:BCD -1*B:ACD -1*C:ABD -1*D:ABC",
                 "2*A:B:C:D -1*AB:CD -1*AC:BD -1*AD:BC",
                 "3*A:B:C:D -1*AB:C:D -1*AC:B:D -1*AD:B:C -1*A:BCD"]) == 9
assert add(mul(20, star((1,) * 5)), mul(20, Sigma((2, 1, 1, 1, 1))), mul(36, Sigma((3, 1, 1, 1, 1))), mul(18, Sigma((1, 1, 1, 0, 0)))) \
    == add(mul(20, Sigma((1, 1, 1, 1, 0))), mul(21, Sigma((2, 1, 1, 1, 0))))

sizes = lambda P: tuple(sorted((P.count(g) for g in set(P)), reverse=True))


def signal(al, be, v):
    c = {(4, 1): be, (3, 2): al, (3, 1, 1): -al - be, (2, 2, 1): -2 * al, (2, 1, 1, 1): 5 * al + be, (1,) * 5: -20 * al - 4 * be}
    return sum(c[sizes(P)] * x for P, x in zip(groupings(5), v))


for al, be in ((1, 0), (0, 1)):
    assert [signal(al, be, star(w)) for w in ((1, 1, 1, 1, 2), (1, 1, 1, 1, 3), (1, 1, 2, 2, 2))] == [4 * al + 2 * be, -be, -12 * al]
    assert all(signal(al, be, star(w)) == 0 for w in itertools.product(range(4), repeat=5) if 0 in w)
assert [signal(-1, -1, star((1, 27 + t, 27, 2, 6))) for t in range(-9, 10)] == [0, 1, 0, -2, 0, 1, 0, -2, 0, 4, 0, -2, 0, 1, 0, -2, 0, 1, 0]
for T in itertools.combinations(range(5), 3):            # for entropies a three-leg star is half of three Bell pairs
    two = [k for k, P in enumerate(groupings(5)) if max(P) == 1]
    s3, sb = star([int(i in T) for i in range(5)]), add(*[star([int(i in q) for i in range(5)]) for q in itertools.combinations(T, 2)])
    assert all(2 * s3[k] == sb[k] for k in two)

# --- section 6: table of building blocks (six parties, a,b,c = A,B,C) and the signal Q
ineqs = ["1*A:BCDEF 1*B:ACDEF -1*A:B:CDEF", "2*A:B:CDEF -1*A:BCDEF -1*B:ACDEF -1*AB:CDEF",
         "1*AB:CDEF 1*BC:ADEF 1*AC:BDEF -1*A:BCDEF -1*B:ACDEF -1*C:ABDEF -1*ABC:DEF"]
for w in blocks(6):
    v = {P: sum(w) - max(sum(x for x, q in zip(w, P) if q == g) for g in set(P)) for P in {Q for t in ineqs for Q in comb_of(6, t)}}
    val = [sum(x * v[P] for P, x in comb_of(6, t).items()) for t in ineqs]
    assert val == [int(w == (1, 1, 0, 0, 0, 0)), int(sum(w) == 3 and w[0] == w[1] == 1), 2 * int(sum(w) == 4 and w[0] == w[1] == w[2] == 1)]


def Q_cuts(k, E):
    return {I: cut(6, k, E, canon(sum(([2 * l, 2 * l + 1] if I[l] else [2 * l, 2 * l] for l in range(3)), []))) for I in itertools.product((0, 1), repeat=3)}


Q = lambda k, E: sum((-1) ** (3 - sum(I)) * v for I, v in Q_cuts(k, E).items())
two_tensors = {(0, 6): 1, (1, 6): 1, (2, 6): 1, (3, 6): 1, (3, 7): 2, (4, 7): 2, (5, 7): 1, (6, 7): 1}
c = Q_cuts(2, two_tensors)
assert [c[I] for I in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (0, 1, 1), (1, 0, 1), (1, 1, 1))] == [5, 5, 5, 5, 6, 6, 5, 6]
assert Q(2, two_tensors) == -1 and Q(1, {(i, 6): 1 for i in range(6)}) == 1
for w in itertools.product(range(3), repeat=6):
    q = Q(1, {(i, 6): x for i, x in enumerate(w)})
    assert q >= 0 and (0 not in w or q == 0)

# --- section 7 and appendix B: the five-party inequality, its table, and the chain
left = [("AD:BE:C", 7), ("A:BD:C:E", 19)]
right = [("ABCD:E", (2, 1)), ("ABD:CE", (2,)), ("ACD:BE", (1,)), ("ADE:BC", (1,)), ("ADE:B:C", (2, 1, 1)),
         ("A:BDE:C", (2, 2, 1, 5)), ("A:BD:CE", (1, 7)), ("AE:B:CD", (1,))]
rows = """AD A  A A A A A A A A A A A A A A A
AD BD A A A A A A A A B B B B B B C
AD C  A A A A A A A C C C A C C C C
AD E  A E A A A A A A B B B B A C C
BE A  A A A A B A A A B B B A C A A
BE BD A A A B B B B B B B B B B B B
BE C  A A A A B B C C C B B C C C C
BE E  E E C B A A A A B B B B C C A
C  A  A A A A B A C A A C C A C A C
C  BD A A A A B C C B B C B B B B C
C  C  A A C A B C C C C C C C C C C
C  E  A E A B A A A A B C C B C C A"""
rows = [r.split() for r in rows.splitlines()]
col = [(g, w) for g, ws in right for w in ws]
table = {(r[0], r[1]): r[2:] for r in rows}
assert len(table) == 12 and all(len(r) == len(col) == 15 for r in table.values())
member = lambda party, text: next(g for g in text.split(":") if party in g)
for party in "ABCDE":
    r = table[(member(party, left[0][0]), member(party, left[1][0]))]
    assert all(x == member(party, g)[0] for x, (g, w) in zip(r, col))
for (a, r), (b, s) in itertools.combinations(table.items(), 2):
    assert sum(w for x, y, (g, w) in zip(r, s, col) if x != y) <= 7 * (a[0] != b[0]) + 19 * (a[1] != b[1])

counter = {}
for g, w in left:
    counter[group(g, 5)] = w
for g, ws in right:
    counter[group(g, 5)] = -sum(ws)
e_AB = star((1, 1, 0, 0, 0))
assert F(counter, e_AB, 5) == 1 and sum(x * e_AB[groupings(5).index(P)] for P, x in counter.items() if x > 0) == 26
legs = [{"A": 6, "B": 4, "D": 4}, {"A": 2, "C": 4}, {"A": 2}, {"B": 4, "C": 4}, {"A": 3, "B": 2, "E": 1}]
E = {("ABCDE".index(p), 5 + k): w for k, l in enumerate(legs) for p, w in l.items()}
E.update({(5 + k, 6 + k): 2 for k in range(4)})
S = lambda text: cut(5, 5, E, group(text, 5))
assert [S(g) for g, _ in left + right] == [17, 21, 1, 9, 11, 14, 18, 21, 21, 22]
assert 7 * 17 + 19 * 21 == 518 == 3 * 1 + 2 * 9 + 11 + 14 + 4 * 18 + 10 * 21 + 8 * 21 + 22
assert (S("A:BCDE"), S("B:ACDE"), S("A:B:CDE")) == (13, 10, 22)
pairs = list(itertools.combinations(range(5), 2))
resp = {"ABCDE"[a] + "ABCDE"[b]: sum(x for P, x in counter.items() if P[a] != P[b]) for a, b in pairs}
assert resp == {"AB": 1, "AC": 0, "AD": 0, "AE": 2, "BC": 0, "BD": 0, "BE": 0, "CD": 1, "CE": 6, "DE": 11}
alone = lambda a: cut(5, 5, E, canon(tuple(int(i == a) for i in range(5))))
three = lambda a, b: cut(5, 5, E, canon(tuple(1 if i == a else 2 if i == b else 0 for i in range(5))))
assert [alone(a) + alone(b) - three(a, b) for a, b in pairs] == [1] + [0] * 9     # only f_{A:B} is not zero on the chain

# proof of f_{X:Y} >= f_{A:B}: state = (color in the coloring A:B:R, region X, Y or none)
new = lambda c, r: ({"X": "X", "Y": "Y", "0": {"A": "X", "B": "Y", "R": "Z"}[c]}[r], c == "A" and r == "X", c == "B" and r == "Y")
for (c1, r1), (c2, r2) in itertools.product(itertools.product("ABR", "XY0"), repeat=2):
    old = (c1 != c2) + sum((r1 == g) != (r2 == g) for g in "XY")
    assert sum(x != y for x, y in zip(new(c1, r1), new(c2, r2))) <= old

# splitting f_{A:B} Bell pairs off a single tensor
for w in itertools.product(range(5), repeat=5):
    R = sum(w[2:])
    if w[0] >= w[1]:
        f = min(w[0] - R, w[1]) if w[0] > R else 0
        s = dict(zip(groupings(5), star_formula(w)))
        assert s[group("A:BCDE", 5)] + s[group("B:ACDE", 5)] - s[group("A:B:CDE", 5)] == f
        assert list(s.values()) == add(star_formula((w[0] - f, w[1] - f) + w[2:]), mul(f, e_AB))

# dimensions of the space of combinations that vanish on all four-party states
bell_numbers = [1]
for n in range(9):
    bell_numbers.append(sum(comb(n, k) * bell_numbers[k] for k in range(n + 1)))
g = lambda m: sum((-1) ** j * comb(m, j) * bell_numbers[m - j] for j in range(m + 1))
assert [sum(comb(n, m) * g(m) for m in range(5, n + 1)) for n in (5, 6, 8)] == [11, 107, 3775]
assert [bell_numbers[n] - 1 for n in (5, 6, 8)] == [51, 202, 4139]
print("all checks passed")
