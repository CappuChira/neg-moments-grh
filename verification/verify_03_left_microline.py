"""Finite arithmetic checks for Theorem 1.1(3) (left-of-micro-line). Run with Python 3."""

from decimal import Decimal, localcontext
from math import exp, expm1, log, log1p


def h(x):
    if x < 0.7:
        return -log(-expm1(-x))
    return -log1p(-exp(-x))


def log_h(x):
    # At x>40 the omitted relative correction is below binary64 precision.
    return -x if x > 40 else log(h(x))


def least_j(log_a, s):
    # Independent implementation using the defining inequality J-H(AJ/V)>=2.
    def passes(j):
        t = log_a + log(j) - s
        value = -t if t < -40 else h(exp(t))
        return j - value >= 2

    lo, hi = 3, 4
    while not passes(hi):
        hi *= 2
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if passes(mid):
            hi = mid
        else:
            lo = mid
    return hi


def check_cells():
    count = 0
    for beta in (0.1, 0.3, 0.5, 0.75, 0.95):
        for n in (3, 4, 5, 8, 17, 40, 120, 800):
            for position in (1e-7, 0.5, 1 - 1e-7):
                s = 17 + beta * (n + position)
                threshold = s + log_h(n - 2) - log(n)
                for offset in (-1e-5, 1e-5):
                    log_a = threshold + offset
                    j = least_j(log_a, s)
                    assert (s - beta * j >= 17) == (n >= 4 and offset > 0)
                    count += 1
    return count


def check_blocks():
    count = 0
    with localcontext() as ctx:
        ctx.prec = 130
        for numerator, denominator in ((1, 5), (1, 2), (4, 5)):
            beta = Decimal(numerator) / denominator
            c_prime = Decimal(2) + 6 * ((12 / beta).ln()) - 6 + beta / 2
            c_one = c_prime + 16
            for binary_exponent in (120, 250):
                v = Decimal(2**binary_exponent)
                s = v.ln()
                largest_j = int((s - c_one) / beta)
                for j_count in (4, largest_j - 1, largest_j):
                    for j in range(1, j_count):
                        d = Decimal(j_count - j)
                        for theta in (1, 2):
                            r = int((theta - 1 / s) * v / (j + 1))
                            lhs = r * (s - 6 * d.ln() - 2)
                            assert lhs >= theta * beta * v + 8 * v / j_count
                            count += 1
    return count


def check_middle_and_contour():
    middle = contour = 0
    for beta in (0.15, 0.3, 0.5, 0.75, 0.9):
        p = beta / (1 - beta)
        for a in (150, 500, 2000):
            s_star = p * (a - log1p(a))
            for i in range(41):
                shift = log(s_star) * i / 40
                s = s_star - shift
                j = least_j(-a, s)
                discrepancy = beta * j - s - (1 - beta) * shift
                assert abs(discrepancy) < 8
                assert s / j > beta / 2
                middle += 1

            log_u = beta * (a - log(a))
            for i in range(31):
                s = log_u - log(a) * i / 30
                for ratio in (0.2, 1., 3.):
                    # V/D=ratio and eta=exp(-a); log A=log D-a.
                    j = least_j(s - log(ratio) - a, s)
                    deficit = max(0., beta * j - s)
                    scaled = exp(s - log_u) * a * deficit / j
                    assert scaled < 7
                    contour += 1
    return middle, contour


if __name__ == "__main__":
    cells, blocks = check_cells(), check_blocks()
    middle, contour = check_middle_and_contour()
    print(f"PASS: {cells} floor tests, {blocks} block tests, "
          f"{middle} middle-range tests, {contour} contour tests")
