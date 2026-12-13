"""Numerical tests of quantum_detection.tex.  Run with Python, NumPy and SciPy.

The independent time-domain calculation uses only free Bessel propagators and
the renewal identity. All output is written to stdout. These floating-point
checks are diagnostics, not certified error bounds.
"""

from functools import lru_cache
from math import comb, pi, sqrt

import numpy as np
from scipy.signal import fftconvolve
from scipy.special import digamma, j0, jv, roots_legendre, zeta


def renewal(a, distance, count):
    """Cumulative detection probabilities through attempts 1,...,count.

    Work in truncated formal power series, not a cyclic Fourier quotient.
    The common phase i**distance drops out of the probabilities.
    """
    t = a * np.arange(count + 1, dtype=float)
    g0 = j0(t)
    gl = jv(distance, t)
    inv = np.ones(1)
    while len(inv) < len(t):
        m = min(2 * len(inv), len(t))
        residual = -fftconvolve(g0[:m], inv)[:m]
        residual[0] += 2.0
        inv = fftconvolve(inv, residual)[:m]
    phi = fftconvolve(gl, inv)[:len(t)]
    error = np.max(np.abs(fftconvolve(g0, phi)[:len(t)] - gl))
    if error > 2e-10:
        raise ArithmeticError(f"Renewal residual {error:g}")
    return np.cumsum(phi[1:] ** 2)


def tail(a, w, distance, cutoff):
    """Real evanescent sum for |m| > cutoff, before multiplication by -i.

    For positive x expand rho(x)^L / sqrt(x^2-a^2) in powers of 1/x.
    The two tails are combined using Hurwitz zeta, with a digamma
    difference for the conditionally convergent pair at L=0.
    """
    result = np.zeros_like(w)
    if distance > 8:
        return result  # exponentially small in L for the tested range
    p = cutoff + 1 + w / (2 * pi)
    n = cutoff + 1 - w / (2 * pi)
    for j in range(6):
        k = distance + 2 * j + 1
        if k == 1:
            pair = digamma(n) - digamma(p)
        else:
            pair = zeta(k, p) - (-1) ** distance * zeta(k, n)
        result += comb(k - 1, j) * (a / (4 * pi)) ** (k - 1) * pair / (2 * pi)
    return result


def densities(a, distance, w, cutoff):
    """Finite-distance and diagonal spectral integrands, for 0 < w < pi."""
    d = 0.5 - 1j * tail(a, w, 0, cutoff)
    g = -1j * tail(a, w, distance, cutoff)
    diag = np.zeros_like(w)
    for m in range(-cutoff, cutoff + 1):
        x = w + 2 * pi * m
        ax = np.abs(x)
        r = np.sqrt(np.abs((a - ax) * (a + ax)))
        if np.any(r == 0):
            raise ArithmeticError("Quadrature rounded to a band edge")
        op = ax < a
        if np.any(op):
            d[op] += 1 / r[op]
            g[op] += np.exp(1j * distance * np.arccos(x[op] / a)) / r[op]
            diag[op] += 1 / r[op] ** 2
        cl = ~op
        if np.any(cl):
            sgn = np.sign(x[cl])
            rho = sgn * a / (ax[cl] + r[cl])
            d[cl] -= 1j * sgn / r[cl]
            g[cl] -= 1j * sgn * rho ** distance / r[cl]
    return np.array([np.abs(g / d) ** 2, diag / np.abs(d) ** 2])


@lru_cache(maxsize=None)
def rule(order):
    return roots_legendre(order)


def spectrum(a, distance, order=512, cutoff=20):
    """Integrate on the positive half circle, splitting at a folded edge."""
    if not (0 < a <= 10 and distance >= 1 and cutoff >= 16):
        raise ValueError("This numerical check is tuned for 0<a<=10, L>=1, M>=16")
    edge = min(a % (2 * pi), 2 * pi - a % (2 * pi))
    nodes, weights = rule(order)
    ans = np.zeros(2)
    for lo, hi in ((0, edge), (edge, pi)):
        if hi <= lo:
            continue
        width = hi - lo
        if width < 0.002:
            # Avoid rounding very close to the endpoint in the narrow gap.
            w = lo + width * (nodes + 1) / 2
            dw = width * weights / 2
        else:
            # Remove the square-root endpoints by a cosine change of variables.
            theta = (pi / 2) * (nodes + 1)
            w = lo + width * np.sin(theta / 2) ** 2
            dw = width * (pi / 4) * np.sin(theta) * weights
        ans += densities(a, distance, w, cutoff) @ dw / pi
    return ans


def correction(a, distance):
    """Leading stationary-phase term. At b=pi*q the imaginary part vanishes."""
    result = 0.0
    for q in range(1, int(np.ceil(a / pi))):
        b = pi * q
        s = sqrt(a * a - b * b)
        x = np.arange(-20 + q % 2, 21, 2) * pi
        if np.any(np.abs(x) == a):
            continue
        den = 0.5 + np.sum(1 / np.sqrt(a * a - x[np.abs(x) < a] ** 2))
        result += (np.cos(2 * distance * np.arcsin(b / a) + pi / 4)
                   / (den ** 2 * sqrt(pi * b * s * distance)))
    return result


def main():
    np.seterr(divide="raise", invalid="raise")
    print("Independent finite-time renewal check, spectral formula and its limit")
    print("       a   L        P[32768]       P[131072]       spectral          limit")
    for a, distance in [(1.0, 1), (pi - 0.01, 5), (pi, 5), (4.0, 17),
                        (2 * pi, 6), (7.0, 19), (3 * pi, 9)]:
        series = renewal(a, distance, 131072)
        pair = spectrum(a, distance)
        fine = spectrum(a, distance, order=768, cutoff=30)
        print(f"{a:8.5f} {distance:3d} {series[32767]:15.10f} {series[-1]:15.10f}"
              f" {fine[0]:15.10f} {fine[1]:15.10f}")
        np.testing.assert_allclose(pair, fine, rtol=0, atol=5e-9)
        assert -2e-9 < fine[0] - series[-1] < 2e-7

    print("\nNear the cusp (L=5), a long transient limits the time-domain check")
    print("   pi-a       P[32768]       P[131072]       P[524288]        spectral")
    for e in (0.005, 0.001, 0.0005, 0.0001):
        series = renewal(pi - e, 5, 524288)
        value = spectrum(pi - e, 5)[0]
        print(f"{e:7.4f} {series[32767]:15.10f} {series[131071]:15.10f}"
              f" {series[-1]:15.10f} {value:15.10f}")
        assert series[-1] <= value + 2e-9

    print("\nOscillations above threshold")
    print("       a   L       P_L-P_inf     prediction        residual")
    for a in (4.0, 7.0, 3 * pi):
        for distance in (32, 64, 128, 256):
            value, limit = spectrum(a, distance, order=768)
            refined = spectrum(a, distance, order=1024, cutoff=30)
            np.testing.assert_allclose([value, limit], refined, rtol=0, atol=5e-9)
            pred = correction(a, distance)
            residual = value - limit - pred
            print(f"{a:8.5f} {distance:3d} {value-limit:15.10f}"
                  f" {pred:15.10f} {residual:15.10f}")

    print("\nLeft cusp ratio (P_L(p*pi-eps)-P_L(p*pi))/sqrt(eps)")
    print(" p   L        1e-3        1e-4        1e-5        1e-6      target")
    for p, distance in ((1, 5), (1, 6), (2, 5), (3, 5)):
        a = p * pi
        base = spectrum(a, distance)[0]
        row = [(spectrum(a - e, distance)[0] - base) / sqrt(e)
               for e in (1e-3, 1e-4, 1e-5, 1e-6)]
        r = 0.5 + sum(1 / (2 * pi * sqrt(j * (p - j))) for j in range(1, p))
        target = (distance % 2) * 2 / (sqrt(2 * a) * r)
        print(f"{p:2d} {distance:3d}", " ".join(f"{v:11.7f}" for v in row + [target]))
        assert abs(row[-1] - target) < 0.04

    print("\nFirst-threshold scaling, v=1, a=pi-pi/(8*L^2)")
    print("  L      L(P_L-P_inf)         target")
    for distance in (17, 33, 65, 129, 257, 64, 128):
        a = pi - pi / (8 * distance ** 2)
        value, limit = spectrum(a, distance)
        target = (distance % 2) / np.e
        scaled = distance * (value - limit)
        print(f"{distance:3d} {scaled:17.10f} {target:14.10f}")
        assert abs(scaled - target) < 1.5 / distance
    print("\nAll numerical checks passed.")


if __name__ == "__main__":
    main()
