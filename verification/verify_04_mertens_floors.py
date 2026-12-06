"""Finite checks for the Z11 audit. Run with python3 -B verify_z11_audit.py."""
from decimal import Decimal as D, localcontext
from fractions import Fraction
from functools import lru_cache


@lru_cache(maxsize=None)
def h_at_integer(n):
    return -(1 - D(-n).exp()).ln()


def least_j(shift, height, level):
    def succeeds(j):
        return shift * height * j / level >= h_at_integer(j - 2)

    lo, hi = 3, 4
    while not succeeds(hi):
        lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if succeeds(mid):
            hi = mid
        else:
            lo = mid
    assert succeeds(hi) and (hi == 4 or not succeeds(hi - 1))
    return hi


@lru_cache(maxsize=2048)
def certified_moment_order(level, log_level, width):
    # Decimal.ln is correctly rounded. Enclose log(level) by its neighbors,
    # then do both endpoint calculations as exact rational numbers.
    def order(endpoint):
        value = (1 - 1 / Fraction(endpoint)) * level / width
        return value.numerator // value.denominator

    lo = order(log_level.next_minus())
    hi = order(log_level.next_plus())
    assert lo == hi
    return lo


@lru_cache(maxsize=None)
def log_gap(gap):
    return D(gap).ln()


def run():
    states = blocks = good = middle = first = 0
    ln2 = D(2).ln()
    log_c = D(2)   # Synthetic block constant, not a fit to the zeta kernel.
    orders = [D(x) for x in ('0.5', '1', '1.25', '2', '3', '10')]
    for r in orders:
        slope = min(r / 2, D(1) / 3)
        cp = log_c + 6 * (6 / slope).ln() - 6 + slope + 1
        c1 = cp + 13
        cap = 8 if r < 1 else 4
        b = (D(5) / 4 * D(3).exp() / (1 - D(-2).exp())) * 2 * cap
        offset = (2 * b).ln()
        for m in (180, 260):
            shift = D(1) / (2 ** m)
            a = m * ln2
            log_u = r * (a - a.ln())
            log_e = log_u - a.ln()
            n0 = int(log_e / ln2) + 1
            n1 = int(log_u / ln2) + 1
            levels = sorted({n0, n1, n1 + 3, n1 + 100, 2 * n1})
            for exponent in levels:
                vi = 2 ** exponent
                v = D(vi)
                s = v.ln()
                for hy in sorted({max(n0, exponent - 2), exponent, exponent + m,
                                  max(n0, exponent, m), max(n0, exponent, m + 1)}):
                    y = D(2 ** hy)
                    jmax = least_j(shift, y, v)
                    states += 1
                    first += (jmax == 4)
                    assert jmax <= a - a.ln() + offset
                    assert (s - cp) / jmax >= slope
                    assert s * jmax / v <= 1
                    is_high = s - r * jmax >= c1
                    good += is_high
                    middle += not is_high
                    for j in range(1, jmax):
                        width = j + 1
                        gap = jmax - j
                        q = certified_moment_order(vi, s, width)
                        block_log = s - 6 * log_gap(gap) - log_c
                        assert block_log >= width * (s - cp) / jmax
                        assert q * block_log >= (1 - 1 / s) * v * (s - cp) / jmax - s
                        if is_high:
                            assert q * block_log >= r * v + 8 * v / jmax
                        else:
                            # Pointwise analytic majorant; no assumed cap on a
                            # grid maximum or on its ratio at two shifts.
                            loss_cap = v / jmax * (r * offset + max(0, log_u - s)
                                                    + cp + 1) + s
                            assert r * v - q * block_log <= loss_cap
                        blocks += 1
    assert min(good, middle, first) > 0
    print(f'{states} states, {blocks} block checks with certified floors, '
          f'{good} high, {middle} middle, {first} with J=4')


if __name__ == '__main__':
    with localcontext() as ctx:
        ctx.prec = 1900
        run()
