"""Central-cut ellipsoid feasibility and certified LP objective brackets.

Inputs are interpreted as their binary64 values. The caller supplies an
origin-centered ball containing the feasible set. An optional inner radius
sets the iteration budget via the feasible-ball promise. Float ellipsoid
updates generate candidates. Exact rational checks certify witnesses and
infeasibility, so loss of numerical accuracy may produce an unknown result.
"""

from dataclasses import dataclass
from fractions import Fraction
import math

import numpy as np
from scipy.optimize import nnls


@dataclass(frozen=True)
class Feasibility:
    status: str
    witness: np.ndarray | None
    iterations: int
    reason: str
    certificate: tuple[Fraction, ...] | None = None


@dataclass(frozen=True)
class Optimization:
    status: str
    witness: np.ndarray | None
    lower: Fraction | None
    upper: Fraction
    feasibility_calls: int
    reason: str


def _dot(left, right):
    return sum((x * y for x, y in zip(left, right)), Fraction(0))


def _exact(values):
    return tuple(Fraction(float(value)) for value in values)


def _inputs(A, b, radius):
    matrix = np.asarray(A, dtype=float)
    limits = np.asarray(b, dtype=float)
    radius = float(radius)
    if matrix.ndim != 2 or not matrix.shape[1] or limits.shape != (matrix.shape[0],):
        raise ValueError("A must have shape (constraints, dimension) and b shape (constraints,)")
    if not np.all(np.isfinite(matrix)) or not np.all(np.isfinite(limits)):
        raise ValueError("A and b must be finite")
    if not math.isfinite(radius) or radius <= 0:
        raise ValueError("outer radius must be finite and positive")
    return matrix, limits, radius


def _certificate(matrix, limits, radius, exact_rows, exact_limits):
    """Propose nonnegative multipliers numerically, then verify exactly."""
    for index, (row, bound) in enumerate(zip(exact_rows, exact_limits)):
        if bound + radius * sum(map(abs, row)) < 0:
            return tuple(Fraction(i == index) for i in range(len(exact_limits)))
    if not len(limits):
        return None
    columns = np.column_stack((matrix, limits)).T
    scale = np.max(np.abs(columns), axis=0)
    scale[scale == 0] = 1
    target = np.zeros(columns.shape[0])
    target[-1] = -1
    try:
        with np.errstate(over="raise", invalid="raise", divide="raise"):
            weights, _ = nnls(columns / scale, target)
    except (ArithmeticError, ValueError, RuntimeError, np.linalg.LinAlgError):
        return None
    if not np.all(np.isfinite(weights)) or np.any(weights < 0):
        return None
    multipliers = tuple(w / s for w, s in zip(_exact(weights), _exact(scale)))
    residual = sum(abs(_dot(multipliers, column)) for column in zip(*exact_rows))
    if _dot(multipliers, exact_limits) + radius * residual < 0:
        return multipliers
    return None


def _feasibility(matrix, limits, radius, inner_radius, max_iterations, exact_limits):
    dimension = matrix.shape[1]
    outer = Fraction(radius)
    exact_rows = tuple(map(_exact, matrix))
    if inner_radius is not None:
        inner_radius = float(inner_radius)
        if not math.isfinite(inner_radius) or not 0 < inner_radius <= radius:
            raise ValueError("inner radius must be positive and at most the outer radius")
    if max_iterations is None:
        max_iterations = 2000 if inner_radius is None else (
            math.ceil(2 * dimension * (dimension + 1)
                      * (math.log(radius) - math.log(inner_radius))) + 1
        )
    if type(max_iterations) is not int or max_iterations < 0:
        raise ValueError("max_iterations must be a nonnegative integer")

    # Normalize the coordinates by the outer radius. Scaling each row
    # separately keeps the central-cut direction well conditioned.
    center = np.zeros(dimension)
    shape = np.eye(dimension)
    rows = np.empty_like(matrix)
    for i, row in enumerate(matrix):
        scale = float(np.max(np.abs(row)))
        rows[i] = row / scale if scale else row

    reason = "iteration budget exhausted"
    iterations = 0
    for iterations in range(max_iterations + 1):
        try:
            with np.errstate(over="raise", invalid="raise", divide="raise"):
                candidate = center * radius
                point = _exact(candidate)
                if any(abs(value) > outer for value in point):
                    index = next(i for i, value in enumerate(point) if abs(value) > outer)
                    normal = np.zeros(dimension)
                    normal[index] = 1 if point[index] > 0 else -1
                else:
                    violations = [
                        (_dot(row, point) - bound, i)
                        for i, (row, bound) in enumerate(zip(exact_rows, exact_limits))
                    ]
                    violation, index = max(violations, default=(Fraction(0), 0))
                    if violation <= 0:
                        return Feasibility("feasible", candidate, iterations, "verified witness")
                    normal = rows[index]
                if iterations == max_iterations:
                    break
                if iterations and iterations % 64 == 0:
                    certificate = _certificate(matrix, limits, outer, exact_rows, exact_limits)
                    if certificate is not None:
                        return Feasibility("infeasible", None, iterations,
                                           "verified separating certificate", certificate)
                projected = shape @ normal
                width_sq = float(normal @ projected)
                if not math.isfinite(width_sq) or width_sq <= 0:
                    reason = "degenerate cut width"
                    break
                step = projected / math.sqrt(width_sq)
                new_center = center - step / (dimension + 1)
                if np.array_equal(new_center, center):
                    reason = "center stopped moving at floating-point precision"
                    break
                if dimension == 1:
                    updated = shape / 4
                else:
                    updated = (dimension**2 / (dimension**2 - 1)) * (
                        shape - (2 / (dimension + 1)) * np.outer(step, step)
                    )
                    updated = updated / 2 + updated.T / 2
                np.linalg.cholesky(updated)
                center, shape = new_center, updated
        except (ArithmeticError, ValueError, np.linalg.LinAlgError):
            reason = "numerical failure in ellipsoid update"
            break
    certificate = _certificate(matrix, limits, outer, exact_rows, exact_limits)
    if certificate is not None:
        return Feasibility("infeasible", None, iterations, "verified separating certificate",
                           certificate)
    return Feasibility("unknown", None, iterations, reason)


def feasible(A, b, radius, *, inner_radius=None, max_iterations=None):
    """Find a verified point, prove infeasibility, or return unknown.

    If a feasible ball of radius at least inner_radius exists, exact central
    cuts have a logarithmic iteration bound. The implementation uses this
    bound to budget work only.
    """
    matrix, limits, radius = _inputs(A, b, radius)
    return _feasibility(matrix, limits, radius, inner_radius, max_iterations, _exact(limits))


def maximize(A, b, objective, radius, *, tolerance=1e-6, inner_radius=None,
             max_iterations=None, max_bisections=80):
    """Maximize c·x. Return exact objective bounds and the incumbent witness.

    An unknown feasibility result stops bisection without tightening the
    upper bound. The inner-ball promise applies only to the base LP.
    """
    matrix, limits, radius = _inputs(A, b, radius)
    vector = np.asarray(objective, dtype=float)
    tolerance = float(tolerance)
    if vector.shape != (matrix.shape[1],) or not np.all(np.isfinite(vector)):
        raise ValueError("objective must be a finite vector matching the dimension")
    if not math.isfinite(tolerance) or tolerance <= 0:
        raise ValueError("tolerance must be finite and positive")
    if type(max_bisections) is not int or max_bisections < 0:
        raise ValueError("max_bisections must be a nonnegative integer")

    exact_vector = _exact(vector)
    exact_limits = _exact(limits)
    upper = Fraction(radius) * sum(map(abs, exact_vector))
    base = _feasibility(matrix, limits, radius, inner_radius, max_iterations, exact_limits)
    calls = 1
    if base.status != "feasible":
        return Optimization(base.status, None, None, upper, calls, base.reason)

    witness = base.witness
    lower = _dot(exact_vector, _exact(witness))
    threshold_matrix = np.vstack((matrix, -vector))
    reason = "bisection budget exhausted"
    for _ in range(max_bisections):
        if upper - lower <= Fraction(tolerance):
            break
        midpoint = (lower + upper) / 2
        # The proposal uses an approximate target. The feasibility oracle
        # checks witnesses and certificates against the exact target.
        if abs(midpoint) > Fraction(float(np.finfo(float).max)):
            reason = "objective threshold exceeds floating-point range"
            break
        threshold_limits = np.append(limits, -float(midpoint))
        result = _feasibility(threshold_matrix, threshold_limits, radius, None,
                              max_iterations, (*exact_limits, -midpoint))
        calls += 1
        if result.status == "feasible":
            witness = result.witness
            lower = _dot(exact_vector, _exact(witness))
        elif result.status == "infeasible":
            upper = midpoint
        else:
            reason = result.reason
            break
    if upper - lower <= Fraction(tolerance):
        return Optimization("optimal_within_tolerance", witness, lower, upper, calls,
                            "certified objective bracket")
    return Optimization("unknown", witness, lower, upper, calls, reason)


def selftest():
    from scipy.optimize import linprog

    rng = np.random.default_rng(8920)
    for dimension in (1, 2, 4, 8):
        eye = np.eye(dimension)
        # A shifted box with a known nontrivial inner ball and two extra cuts.
        left = np.linspace(0.25, 0.5, dimension)
        right = left + 1
        rows = rng.uniform(-1, 1, (2, dimension))
        center = (left + right) / 2
        extra = rows @ center + np.linalg.norm(rows, axis=1) / 3
        A = np.vstack((eye, -eye, rows))
        b = np.concatenate((right, -left, extra))
        radius = 2 * math.sqrt(dimension)
        c = rng.normal(size=dimension)
        result = feasible(A, b, radius, inner_radius=1 / 4)
        assert result.status == "feasible", (dimension, result)
        optimum = maximize(A, b, c, radius, inner_radius=1 / 4, tolerance=1e-6,
                           max_iterations=3000)
        reference = linprog(-c, A_ub=A, b_ub=b, bounds=(None, None), method="highs")
        assert reference.success and optimum.status == "optimal_within_tolerance", (dimension, optimum)
        assert float(optimum.lower) - 1e-8 <= -reference.fun <= float(optimum.upper) + 1e-8
        assert np.max(A @ optimum.witness - b) <= 1e-12
        print(f"{dimension}D: feasibility {result.iterations} cuts, "
              f"objective bracket width {float(optimum.upper - optimum.lower):.3g}")

    impossible = feasible([[1], [-1]], [0, -1], 2, max_iterations=8)
    assert impossible.status == "infeasible" and impossible.certificate is not None
    exhausted = feasible([[-1]], [-1], 2, max_iterations=0)
    assert exhausted.status == "unknown"
    uncertain = maximize([[1], [-1]], [1, 0], [1], 2, max_iterations=0)
    assert uncertain.status == "unknown" and uncertain.lower == 0 and uncertain.upper == 2
    point = feasible([[1], [-1]], [1 / 3, -1 / 3], 2, max_iterations=10)
    assert point.status == "unknown"
    assert feasible([[0]], [-1], 1).status == "infeasible"
    assert maximize([[1], [-1]], [1, 1], [0], 2).status == "optimal_within_tolerance"
    thin = feasible([[-1, 0], [1, 0], [0, -1], [0, 1]],
                    [-0.75, 0.75 + 1e-9, -0.25, 1], 2, max_iterations=300)
    assert thin.status == "feasible", thin


if __name__ == "__main__":
    selftest()
