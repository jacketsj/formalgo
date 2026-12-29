"""Finite metric LP and rounding clients. See Krauthgamer–Roughgarden,
Metric Clustering via Consistent Labeling, §§2–4. Distances are nonnegative
integers. The LP backend is numerical, the recovered witnesses are checked
with integers before any threshold draw.
"""
from dataclasses import dataclass
from fractions import Fraction
from math import ceil, lcm, log
from random import Random

from scipy.optimize import linprog
from scipy.sparse import coo_matrix


@dataclass
class Witness:
    distances: list
    delta: int
    radius: int
    x: list
    y: list
    denominator: int
    guarantee: Fraction
    mode: str

    def ball(self, j, half=False):
        return {k for k, d in enumerate(self.distances[j]) if (2 if half else 1)*d <= self.radius}

    def draw(self, rng):
        return rng.randrange(len(self.x)), rng.randrange(self.denominator)


def solve(dist, delta, radius, mode):
    """Minimize maximum overlap or maximize common mass at a fixed radius."""
    n = len(dist)
    if not n or mode not in ("cover", "pad") or min(delta, radius) < 0:
        raise ValueError("expected a nonempty metric and nonnegative scales")
    for i in range(n):
        if len(dist[i]) != n or dist[i][i] != 0:
            raise ValueError("invalid distance table")
    for i in range(n):
        for j in range(n):
            if dist[i][j] != dist[j][i] or dist[i][j] < 0 or any(
                    dist[i][j] > dist[i][k]+dist[k][j] for k in range(n)):
                raise ValueError("not a symmetric metric")
    N = n*n
    balls = [[v for v in range(n) if dist[j][v] <= radius] for j in range(n)]
    rows, cols, values, rhs = [], [], [], []

    def le(terms, b):
        for column, coefficient in terms:
            rows.append(len(rhs))
            cols.append(column)
            values.append(coefficient)
        rhs.append(b)

    for i in range(n):
        for j in range(n):
            for v in balls[j]:
                le([(N+i*n+j, 1), (i*n+v, -1)], 0)
    for j in range(n):
        load = [(i*n+j, 1) for i in range(n)]
        mass = [(N+i*n+j, -1) for i in range(n)]
        if mode == "cover":
            le(load + [(2*N, -1)], 0)
            le(mass, -1)
        else:
            le(load, 1)
            le(mass + [(2*N, 1)], 0)
    bounds = [(0, int(d <= delta)) for row in dist for d in row]
    mat = coo_matrix((values, (rows, cols)), shape=(len(rhs), 2*N+1)).tocsr()
    result = linprog([0]*(2*N) + [1 if mode == "cover" else -1],
                     A_ub=mat, b_ub=rhs, bounds=bounds+[(0, 1)]*N+[(0, None)], method="highs")
    if result.status == 2:
        return None
    if not result.success:
        raise ArithmeticError(result.message)
    # Recover rational x, recompute the maximal consistent y and verify feasibility.
    flat = [Fraction(float(z)).limit_denominator(10**6) for z in result.x[:N]]
    D = lcm(*(x.denominator for x in flat))
    x = [[int(D*flat[i*n+j]) for j in range(n)] for i in range(n)]
    y = [[min(x[i][v] for v in balls[j]) for j in range(n)] for i in range(n)]
    if any(not 0 <= x[i][j] <= D or (x[i][j] and dist[i][j] > delta)
           for i in range(n) for j in range(n)):
        raise ArithmeticError("LP reconstruction violates support")
    limit = max(map(sum, zip(*x)))
    common = min(map(sum, zip(*y)))
    if (mode == "cover" and common < D) or (mode == "pad" and limit > D):
        raise ArithmeticError("could not recover a feasible witness")
    return Witness(dist, delta, radius, x, y, D,
                   Fraction(limit if mode == "cover" else common, D), mode)


def largest_radius(dist, delta, q):
    """Find the largest admissible closed ball radius among input distances."""
    lo, hi, result = 0, sorted(set(d for row in dist for d in row)), None
    end = len(hi)
    while lo < end:
        mid = (lo+end)//2
        p = solve(dist, delta, hi[mid], "pad")
        if p is not None and p.guarantee >= q:
            result = p
            lo = mid + 1
        else:
            end = mid
    return result


def cover(p, rng, attempts=16):
    """Return a checked cover within the overlap budget or explicit failure."""
    if p.mode != "cover":
        raise ValueError("expected a cover LP")
    n = len(p.x)
    rounds = ceil(n*log(4*n))
    bound = ceil(3*rounds*p.guarantee/n)
    # Check exactly the sufficient inequality used by sparse_cover_grid.
    miss = (1 - Fraction(1, n))**rounds
    overload = (1+p.guarantee/n)**rounds / 2**(bound+1)
    if n*(miss+overload) >= 1:
        raise ArithmeticError("overlap certificate failed")
    for _ in range(attempts):
        labels = [set() for _ in range(n)]
        for _ in range(rounds):
            i, threshold = p.draw(rng)
            for j, x in enumerate(p.x[i]):
                if threshold < x:
                    labels[j].add(i)
        if max(map(len, labels)) <= bound and all(
                set.intersection(*(labels[v] for v in p.ball(j))) for j in range(n)):
            return labels
    return None


def partition(p, rng):
    """n first-capture rounds followed by simultaneous conflict removal and expansion."""
    if p.mode != "pad":
        raise ValueError("expected a padding LP")
    n = len(p.x)
    centers = [None]*n
    for _ in range(n):
        i, threshold = p.draw(rng)
        for j, y in enumerate(p.y[i]):
            if centers[j] is None and threshold < y:
                centers[j] = i
    groups = [n+j for j in range(n)]
    for j, i in enumerate(centers):
        if i is not None and all(centers[k] in (None, i) for k in p.ball(j)):
            for k in p.ball(j, half=True):
                if groups[k] not in (i, n+k) or p.distances[i][k] > p.delta:
                    raise AssertionError("inconsistent expanded cluster")
                groups[k] = i
    return groups


def selftest():
    rng = Random(2026)
    for n, scale, r in [(1, 0, 0), (7, 2, 1), (11, 3, 2), (14, 4, 2)]:
        d = [[min(abs(i-j), n-abs(i-j)) for j in range(n)] for i in range(n)]
        s = solve(d, scale, r, "cover")
        labels = cover(s, rng)
        assert labels is not None
        assert all(d[i][j] <= scale for j in range(n) for i in labels[j])
        assert all(any(all(i in labels[k] for k in s.ball(j)) for i in range(n)) for j in range(n))
        p = largest_radius(d, scale, Fraction(1, 3))
        assert p is not None and p.guarantee >= Fraction(1, 3)
        trials = 400
        hits = [0]*n
        for _ in range(trials):
            groups = partition(p, rng)
            for j in range(n):
                hits[j] += len({groups[k] for k in p.ball(j, True)}) == 1
        print(f"cycle n={n}, K={s.guarantee}, overlap={max(map(len, labels))}, "
              f"r={p.radius}, q={p.guarantee}, minimum observed padding={min(hits)/trials:.3f}")
    assert solve([[0, 1], [1, 0]], 0, 1, "cover") is None
    assert cover(s, rng, attempts=0) is None


if __name__ == "__main__":
    selftest()
