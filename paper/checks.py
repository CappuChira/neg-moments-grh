"""Exact finite calculations in Sections 2, 4, 6 and 7 (Python 3)."""

from fractions import Fraction
from math import gcd, isqrt, prod


def primes_through(limit):
    return [n for n in range(2, limit + 1)
            if all(n % d for d in range(2, isqrt(n) + 1))]


def mobius(n):
    sign = 1
    for p in primes_through(n):
        if n % p == 0:
            if n % (p * p) == 0:
                return 0
            sign = -sign
    return sign


def check_gram(q, length, primitive_count, max_row):
    divisors = [d for d in range(1, q + 1) if q % d == 0]
    weights = {d: mobius(q // d) * sum(gcd(a, d) == 1
                                        for a in range(1, d + 1))
               for d in divisors}
    units = [n for n in range(1, length + 1) if gcd(n, q) == 1]
    assert sum(weights.values()) == primitive_count
    row_sums = [sum(abs(sum(w for d, w in weights.items() if (n - m) % d == 0))
                    for m in units if m != n) for n in units]
    assert max(row_sums) == max_row


def check_euler(power, finite_bound, tail_bound, target):
    scale = 10**6
    lower_roots = [Fraction(isqrt(scale * scale * p), scale)
                   for p in primes_through(997)]
    upper_product = prod(1 + ((v / (v - 1))**power - 1) / (p - 1)
                         for p, v in zip(primes_through(997), lower_roots))
    assert upper_product < finite_bound
    assert finite_bound / (1 - tail_bound) < target


def check_exceptional_density(limit, powers):
    primes = primes_through(limit)
    primitive = list(range(limit + 1))
    for p in primes:
        for q in range(p, limit + 1, p):
            primitive[q] = (primitive[q] // (p * p) * (p - 1)**2
                            if q % (p * p) == 0
                            else primitive[q] // p * (p - 2))
    for m in powers:
        moment = sum(Fraction(q, primitive[q])**m
                     for q in range(1, limit + 1) if primitive[q])
        product = prod(1 + ((1 + Fraction(2, p - 2))**m - 1) / p
                       for p in primes if p > 2)
        assert moment <= 4**m * limit * product
    for q in range(1, limit + 1):
        if primitive[q]:
            bound = 4 * prod(1 + Fraction(2, p - 2)
                             for p in primes if p > 2 and q % p == 0)
            assert Fraction(q, primitive[q]) <= bound


def check_rational_saving():
    for q in (105, 1155, 2310, 30030):
        for d in range(1, q + 1):
            if q % d:
                continue
            h = q // d
            for ell in range(1, isqrt(q) + 1):
                if h % ell == 0 and ell * ell < q:
                    assert Fraction(ell, d * d * h) == Fraction(ell, d * q)
                    assert q * Fraction(ell, d * q)**2 < 1
    assert Fraction(1, 50) + Fraction(1, 100) == Fraction(3, 100)


if __name__ == "__main__":
    assert Fraction(1, 2) + Fraction(7, 48) + Fraction(77, 240) == Fraction(29, 30)
    assert Fraction(3, 4) * Fraction(29, 30) == Fraction(29, 40)
    for example in [(105, 16, 15, 14), (1155, 48, 135, 63),
                    (256, 128, 64, 0), (35, 35, 15, 45)]:
        check_gram(*example)
    check_euler(1, Fraction(931, 100), Fraction(52, 25 * 31), 10)
    check_euler(2, Fraction(120), Fraction(6, 31), 149)
    print("PASS: disk constants, four primitive Gram matrices, Euler bounds 10 and 149")
    check_exceptional_density(512, (1, 2, 3, 5))
    check_rational_saving()
    print("PASS: primitive-density moments (q <= 512), rational saving and arc exponent")
