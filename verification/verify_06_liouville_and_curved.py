"""Finite, deterministic checks for Liouville and curved-contour identities. No packages, network or output files."""
import math
from collections import Counter
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from functools import lru_cache


@lru_cache(None)
def factors(n):
    exponents = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            n //= p
            exponents[p] = exponents.get(p, 0) + 1
        p += 1
    if n > 1:
        exponents[n] = 1
    return exponents


def mobius(n):
    powers = factors(n).values()
    return 0 if any(j > 1 for j in powers) else (-1) ** len(powers)


@lru_cache(None)
def divisor_power(r, j):
    return math.prod((r + i) / (i + 1) for i in range(j))


def tau(r, n):
    return math.prod(divisor_power(r, j) for j in factors(n).values())


def coefficient_checks():
    # Independent route: F_{r,k} * zeta^r = zeta(2s)^k, inverted by recursion.
    limit = 512
    divs = [[d for d in range(1, n + 1) if n % d == 0]
            for n in range(limit + 1)]
    count = 0
    for r in map(F, ("1/3", "1", "3/2", "2", "7/2")):
        for k in dict.fromkeys((r, F(1))):
            actual = [0] * (limit + 1)
            for n in range(1, limit + 1):
                m = math.isqrt(n)
                rhs = tau(k, m) if m * m == n else 0
                actual[n] = rhs - sum(tau(r, d) * actual[n // d]
                                      for d in divs[n] if d > 1)
                square_convolution = sum(tau(k, d) * tau(-r, n // (d*d))
                                         for d in divs[n] if n % (d*d) == 0)
                assert actual[n] == square_convolution
                if r == k:
                    sign = (-1) ** sum(factors(n).values())
                    assert actual[n] == sign * tau(r, n)
                count += 1
    return count


def abel_checks():
    count = 0
    for g in (mobius, lambda n: (-1) ** sum(factors(n).values())):
        total = summatory = integral = 0
        for n in range(1, 513):
            total += F(g(n), n)
            summatory += g(n)
            assert total == F(summatory, n) + integral
            integral += F(summatory, n * (n + 1))
            count += 1
    return count


def characters(q):
    """All characters on the unit group, as exact turns in Q/Z."""
    units = [n for n in range(1, q) if math.gcd(n, q) == 1]
    chars = [{1: F(0)}]
    for g in units:
        if g in chars[0]:
            continue
        powers = [1]
        h = g
        while h not in chars[0]:
            powers.append(h)
            h = h * g % q
        order = len(powers)
        extended = []
        for chi in chars:
            for j in range(order):
                phase = (chi[h] + j) / order
                extended.append({b * v % q: (chi[b] + i * phase) % 1
                                 for b in chi for i, v in enumerate(powers)})
        chars = extended
    assert len(chars) == len(units)
    return chars


def primitive_gram_checks():
    count = 0
    for q in range(3, 25):
        chars = characters(q)
        maximal = [q // p for p in factors(q)]
        prim = [ch for ch in chars if all(
            any((n - 1) % d == 0 and ch[n] != 0 for n in ch)
            for d in maximal)]
        for n in range(1, 19):
            for m in range(1, 19):
                # Exact trace of the sum in a cyclotomic field. The sum is
                # rational because the set of primitive characters is Galois-stable.
                # The Galois average of a root of exact order h is mu(h)/phi(h).
                def trace_mean(phase):
                    h = phase.denominator
                    phi = h
                    for p in factors(h):
                        phi = phi // p * (p-1)
                    return F(mobius(h), phi)
                lhs = sum(trace_mean(ch[n % q] - ch[m % q]) for ch in prim
                          if n % q in ch and m % q in ch)
                rhs = 0
                if math.gcd(n*m, q) == 1:
                    for d in range(1, q + 1):
                        if q % d == 0 and (n-m) % d == 0:
                            phi = sum(math.gcd(i, d) == 1 for i in range(1, d+1))
                            rhs += phi * mobius(q // d)
                assert lhs == rhs
                count += 1
    return count


def budget_checks():
    count = 0
    for delta in (F(1, 100), F(1, 10), F(1, 4), F(49, 100)):
        theta = (2*delta + F(1, 2)) / (delta + F(1, 2))
        beta = 1 / (1+theta)
        assert beta == (1+2*delta)/(2+6*delta) and F(2, 5) < beta < F(1, 2)
        for t_power in (F(i, 256) for i in range(129)):
            assert theta * (delta + t_power) <= 2*delta + t_power
            assert (delta + t_power) / delta >= 1  # eta D
            count += 1
    return count


@lru_cache(None)
def h_inverse_threshold(j):
    # H(j-2). For very small z=e^{2-j}, log(1-z) loses digits.
    z = D(2-j).exp()
    if z < D('1e-40'):
        return z * (1 + z/2 + z*z/3)
    return -(1-z).ln()


def block_count(alpha_times_width):
    def admissible(j):
        threshold = h_inverse_threshold(j)
        ratio = alpha_times_width * j / threshold
        assert abs(ratio - 1) > D('1e-24')  # all tests well outside rounding band
        return ratio > 1
    low, high = 3, 4
    while not admissible(high):
        low, high = high, 2*high
    while high - low > 1:
        mid = (low + high) // 2
        if admissible(mid):
            high = mid
        else:
            low = mid
    return high


def floor_checks():
    # Keep transcendental log(2) in a rational enclosure. Decimal.ln is
    # correctly rounded. Monotonicity then certifies the exact floor.
    count = 0
    with localcontext() as ctx:
        ctx.prec = 340
        ln2 = D(2).ln()
        lo, hi = F(ln2.next_minus()), F(ln2.next_plus())
        for alpha_bits in (40, 90, 160):
            for width_bits in (0, 10, alpha_bits):
                j_count = block_count(D(2) ** (width_bits - alpha_bits))
                for v_bits in (64, 135, 256, 600):
                    v = 2**v_bits
                    slo, shi = v_bits*lo, v_bits*hi
                    for theta in (F(1), F(7, 6), F(3, 2), F(2)):
                        for j in range(j_count):
                            upper = theta*v/(j+1)
                            mlo = math.floor(upper * (1 - 1/slo))
                            mhi = math.floor(upper * (1 - 1/shi))
                            assert mlo == mhi
                            assert mlo * (j+1) < theta * v
                            if j:
                                # One-floor loss in the long-block exponent.
                                s = v_bits * ln2
                                gap = s - 1 - 6*D(j_count-j).ln()
                                mreal = D(upper.numerator)/D(upper.denominator)*(1-1/s)
                                assert gap > 0 and (mreal-D(mlo))*gap <= s
                            count += 1
    return count


def curved_envelope_checks():
    count = 0
    regimes = set()
    with localcontext() as ctx:
        ctx.prec = 120
        c0 = D(-16).exp()
        # Scale V, y and the shift cost by W0. At c0=e^-16 the
        # interesting positive-shift competition starts only at very large A.
        for log_xlog in (64, 900, 10**8, 10**10, 10**12):
            ell = D(log_xlog)  # log X
            a_star = ell/2 + ell.ln()
            log_w0 = a_star - a_star.ln() + c0.ln()
            cost = a_star / (c0*ell**2)  # F/W0
            gain = 1/a_star               # D_*/W0
            limit = (1 + gain)/cost
            assert cost >= 20*gain
            shifts = (D('1e-12'), D('0.2'), D(1), D(4), limit/4,
                      limit*D('0.99'), limit*D('1.01'))
            for z in shifts:  # z=exp(A-a)
                profile = max(D(0), 1+gain-cost*z)
                assert cost*z+profile >= (1+gain)*(1-D('1e-110'))
                if not profile:
                    continue
                for y_ratio in (7, 8, 9):
                    for fraction in (gain/2, D('0.001'), D('0.1'), D('0.49'),
                                     D('0.51'), D('0.9'), D(1)):
                        v = profile*fraction  # V/W0
                        s = log_w0 + v.ln()
                        if s <= 0:
                            continue
                        log_width = -a_star + (z*y_ratio/v).ln()

                        def succeeds(j):
                            lhs = log_width + D(j).ln()
                            # For j>=128 the true log H(j-2) lies between
                            # 2-j and 2-j+1e-50 by z <= H <= z/(1-z).
                            rhs = D(2-j) if j >= 128 else h_inverse_threshold(j).ln()
                            assert abs(lhs-rhs) > D('1e-40')
                            return lhs > rhs

                        low, high = 3, 4
                        while not succeeds(high):
                            low, high = high, high*2
                        while high-low > 1:
                            mid = (low+high)//2
                            if succeeds(mid):
                                high = mid
                            else:
                                low = mid
                        assert v*s/high <= 1
                        regime = 0 if v <= gain else (1 if v <= D('0.5') else 2)
                        regimes.add((regime, z > 1))
                        count += 1
        assert len(regimes) == 6
    return count


def zeta_em(s):
    """Euler--Maclaurin at 32 through B12, for the compact-height diagnostic."""
    n = 32
    regular = sum(k**(-s) for k in range(1, n)) + 0.5*n**(-s)
    tail = n**(1-s)/(s-1)
    rising = s
    bernoulli = (1/6, -1/30, 1/42, -1/30, 5/66, -691/2730)
    for k, b in enumerate(bernoulli, start=1):
        tail += b/math.factorial(2*k)*rising*n**(-s-2*k+1)
        rising *= (s+2*k-1)*(s+2*k)
    return regular + tail


def pole_checks():
    def integral(a):
        alpha = math.exp(-a)
        d = 0.5 + alpha
        upper = math.asinh(10/alpha)
        panels = 1200
        def transformed(u):
            t = alpha*math.sinh(u)
            s = complex(d, t)
            return 2*alpha*math.cosh(u)*abs(zeta_em(2*s)/(s*zeta_em(s)))
        terms = (transformed(i*upper/panels) * (1 if i in (0, panels)
                 else 4 if i % 2 else 2) for i in range(panels+1))
        return upper*math.fsum(terms)/(3*panels)
    slope = 2/abs(zeta_em(0.5))
    samples = [integral(a) for a in (6, 8, 10, 12)]
    for low, high in zip(samples, samples[1:]):
        assert abs((high-low)/2 - slope) < 0.04
    return len(samples) - 1


def right_edge_checks():
    count = 0
    for xlog in (50, 200, 1000, 10000):
        for i in range(101):
            u = i/400
            assert xlog**(2*u) <= (1+4*u*(math.sqrt(xlog)-1))*(1+1e-14)
            count += 1
    return count


def crt_witness_checks():
    # Independent small instance satisfying all the signs, incl. chi(2).
    p = next(q for q in range(29, 5000000, 8)
             if all(pow(a, (q-1)//2, q) == q-1 for a in (2, 3, 5, 7, 11, 13))
             and factors(q) == {q: 1})
    count = 0
    for n in range(1, 17):
        chi = 1 if pow(n, (p-1)//2, p) == 1 else -1
        assert mobius(n)*chi == mobius(n)**2
        count += 1
    return count


if __name__ == '__main__':
    checks = (
        ('Euler coefficients', coefficient_checks),
        ('Abel identities', abel_checks),
        ('primitive Gram entries', primitive_gram_checks),
        ('hybrid budgets', budget_checks),
        ('certified moment floors', floor_checks),
        ('common-set tail constraints', curved_envelope_checks),
        ('compact-pole numerical slopes', pole_checks),
        ('top-edge chord inequalities', right_edge_checks),
        ('CRT sign witness entries', crt_witness_checks),
    )
    results = Counter()
    for label, check in checks:
        results[label] = check()
        print(f'{label}: {results[label]} PASS')
    print(f'TOTAL: {sum(results.values())} checks in {len(results)} groups PASS')
