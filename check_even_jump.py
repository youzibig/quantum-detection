"""Time-domain cross-check for Proposition 8 (finite left jump at even distances).

Requires Python 3.10+, NumPy, SciPy, and the companion check_crossover.py.
Run from the repository root:
    python -E -B -u check_even_jump.py
"""

from math import acos, cos, pi, sqrt
import numpy as np

from check_crossover import attempts


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    count = 2**21
    grid = np.arange(1.0, count + 1.0)
    print(f"N={count}, Delta_n = M_n(a) - M_n(p*pi)")
    print("p L      p*pi-a       M_N          Delta_N          Delta_(N/2)       left limit")
    for p, distance in ((1, 2), (1, 4), (2, 2), (3, 4)):
        weights_j = [(1 - 2 * j / p, 1 / (2 * pi * sqrt(j * (p - j)))) for j in range(1, p)]
        r = 0.5 + sum(w for _, w in weights_j)
        h = -0.5 + sum((cos(distance * acos(x)) - 1) * w for x, w in weights_j)
        predicted = (h / (2 * r)) ** 2
        for eps in (0.0, 0.001, 0.0005, 0.00025, -0.00025):
            weights = attempts(p * pi - eps, distance, count)
            part = grid[: count // 2] @ weights[: count // 2]
            total = grid @ weights
            if not eps:
                ref, ref_part = total, part
            print(
                f"{p} {distance} {eps:10.6f}  {total:14.10f}  "
                f"{total - ref:16.10f} {part - ref_part:16.10f}  {predicted:16.10f}"
            )
            if eps == 0.00025:
                assert abs(total - ref - predicted) < 0.002
            if eps == -0.00025:
                assert abs(total - ref) < 0.002
    print("All even-distance jump checks passed.")


if __name__ == "__main__":
    main()
