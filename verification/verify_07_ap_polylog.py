"""Finite independent checks for Theorem 1.5 (all-modulus AP bounds). Run: python3 -B verify_07_ap_polylog.py.

Fractions + correctly rounded Decimal elementary functions enclose transcendental
quantities. No sampled value of an L-function is used to certify a theorem.
"""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd, lcm, prod


@lru_cache(None)
def factors(n):
    """Trial division only on small integers."""
    out = []
    p = 2
    while p * p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            out.append((p, e))
        p += 1 if p == 2 else 2
    if n > 1:
        out.append((n, 1))
    return out


@lru_cache(None)
def divisors(n):
    ds = [1]
    for p, e in factors(n):
        ds = [d * p**k for d in ds for k in range(e + 1)]
    return sorted(ds)


def mu(n):
    fac = factors(n)
    return 0 if any(e > 1 for _, e in fac) else (-1)**len(fac)


def phi(n):
    return prod(p**(e - 1) * (p - 1) for p, e in factors(n))


@lru_cache(None)
def primitive(n):
    return sum(mu(n // d) * phi(d) for d in divisors(n))


@lru_cache(None)
def log_bounds(x):
    """Outward rational enclosure, including error when x is nonintegral."""
    x = Q(x)
    if x == 1:
        return Q(0), Q(0)
    mid = Decimal(x.numerator) / Decimal(x.denominator)
    return (Q(mid.next_minus().ln().next_minus()),
            Q(mid.next_plus().ln().next_plus()))


def decimal_string(x, digits=8):
    return f"{Decimal(x.numerator) / Decimal(x.denominator):.{digits}f}"


def coordinates(q):
    """Generators and exponent coordinates on each prime-power unit group."""
    tables = []
    orders = []
    for p, e in factors(q):
        m = p**e
        if p == 2:
            gens = ([] if e == 1 else [(-1, 2)] if e == 2
                    else [(-1, 2), (5, 2**(e - 2))])
        else:
            order = phi(m)
            g = next(g for g in range(2, m) if gcd(g, m) == 1 and
                     all(pow(g, order // r, m) != 1 for r, _ in factors(order)))
            gens = [(g, order)]
        local_orders = [order for _, order in gens]
        orders.extend(local_orders)
        table = {}
        for v in product(*(range(order) for order in local_orders)):
            unit = prod(pow(g, k, m) for (g, _), k in zip(gens, v)) % m
            table[unit] = v
        assert len(table) == phi(m)
        tables.append((m, table))
    return orders, {a: sum((tab[a % m] for m, tab in tables), ())
                    for a in range(1, q + 1) if gcd(a, q) == 1}


def divide_monic(numerator, divisor):
    """Long division in Z[X]. Arrays use ascending powers."""
    rem = numerator[:]
    quotient = [0] * max(1, len(rem) - len(divisor) + 1)
    for j in reversed(range(len(rem) - len(divisor) + 1)):
        quotient[j] = rem[j + len(divisor) - 1]
        for k, v in enumerate(divisor):
            rem[j + k] -= quotient[j] * v
    return quotient, rem[:len(divisor) - 1]


@lru_cache(None)
def cyclotomic(m):
    polynomial = [-1] + [0] * (m - 1) + [1]
    for d in divisors(m)[:-1]:
        polynomial, rem = divide_monic(polynomial, cyclotomic(d))
        assert not any(rem)
    return polynomial


def primitive_trace_table(q):
    orders, coords = coordinates(q)
    period = lcm(*orders)
    # A character is primitive iff it is nontrivial on each kernel of
    # reduction to q/p (surjectivity of reduction between unit groups).
    kernels = [[a for a in coords if (a - 1) % (q // p) == 0]
               for p, _ in factors(q)]
    traces = {a: [0] * period for a in coords}
    for exponents in product(*(range(order) for order in orders)):
        v = [j * (period // order) for j, order in zip(exponents, orders)]

        def phase(a):
            return sum(x * y for x, y in zip(v, coords[a])) % period

        if all(any(phase(a) for a in kernel) for kernel in kernels):
            for a, coefficients in traces.items():
                coefficients[phase(a)] += 1
    exact = {}
    for a, coefficients in traces.items():
        _, rem = divide_monic(coefficients, cyclotomic(period))
        assert not any(rem[1:])
        exact[a] = rem[0]
    assert exact[1] == primitive(q)
    return exact


def hybrid_rows():
    # The Fourier transform divided by 4 pi is (1-2|u|)_+.
    # Translation contributes a phase of absolute value 1.
    for q, nmax, b in [(13, 39, Q(3, 2)), (27, 72, Q(1)), (32, 65, Q(1)),
                       (45, 83, Q(2)), (105, 69, Q(1)), (1155, 53, Q(3, 2))]:
        trace = primitive_trace_table(q)
        divisor_terms = [(g, mu(q // g) * phi(g)) for g in divisors(q)]
        star = primitive(q)
        units = [n for n in range(1, nmax + 1) if gcd(n, q) == 1]
        lower, upper = Q(0), Q(0)
        for n in units:
            off = Counter()
            counts = Counter()
            for m in units:
                a = n * pow(m, -1, q) % q
                gij = sum(h for g, h in divisor_terms if (n - m) % g == 0)
                assert trace[a] == gij
                if n == m:
                    assert gij == star
                    continue
                large, small = max(n, m), min(n, m)
                lo, hi = log_bounds(Q(large, small))
                if 2 * b * lo > 1:
                    continue
                assert 2 * b * hi < 1
                assert 2 * b * abs(n - m) <= nmax
                for g, _ in divisor_terms:
                    if (n - m) % g == 0:
                        counts[g] += 1
                # Exact symbolic absolute row sum times star, represented as
                # off[1] + sum_{p prime} off[p] log p.
                weight = abs(gij)
                off[1] += weight
                for t, sign in [(large, -1), (small, 1)]:
                    for p, e in factors(t):
                        off[p] += sign * 2 * b * e * weight
            for g, count in counts.items():
                assert count <= 2 * (Q(nmax, 1) // (2 * b * g))
            row_lo = row_hi = Q(off.pop(1, 0))
            for p, coeff in off.items():
                lo, hi = log_bounds(p)
                row_lo += min(coeff * lo, coeff * hi)
                row_hi += max(coeff * lo, coeff * hi)
            lower = max(lower, row_lo / star)
            upper = max(upper, row_hi / star)
        assert lower > 0
        bound = Q(nmax * 2**len(factors(q)), star) / b
        assert upper <= bound
        print(f"Gram q={q}, N={nmax}, B={b}, phi*={star}: weighted off-diagonal "
              f"max {decimal_string(lower)} (enclosure width < 1e-70)")
        assert upper - lower < Q(1, 10**70)


def density():
    assert log_bounds(2)[1] < Q(7, 10) < Q(4, 5)
    checked = failed = 0
    for q in range(3, 3001):
        r = len(factors(q))
        s = primitive(q)
        if s == 0:
            assert q % 4 == 2
            continue
        assert Q(q, s) <= 4 * (2 * r + 1)
        # Test B=1. Failures diagnose the necessity of a large-D threshold.
        d_lo, d_hi = log_bounds(q)
        u_lo, u_hi = log_bounds(d_lo)[0], log_bounds(d_hi)[1]
        cost_lo, cost_hi = log_bounds(Q(q * 2**r, s))
        rhs_lo, rhs_hi = Q(4, 5) * d_lo / u_hi, Q(4, 5) * d_hi / u_lo
        if cost_lo > rhs_hi:
            failed += 1
            passes = False
        else:
            assert cost_hi <= rhs_lo
            passes = True
        if q == 15:
            assert not passes and Q(q * 2**r, s) == 20
        checked += 1
    # Universal constants in the analytic proof, log D >= 100.
    assert log_bounds(100)[1] < 5
    assert Q(11, 10) * (1 - Q(6, 100)) > 1
    assert Q(11, 10) * Q(7, 10) + Q(1, 50) < Q(4, 5)
    assert Q(100**3, 24 * 50) > 103
    print(f"Density: {checked} nonempty q <= 3000, {failed} fail the B=1 inequality "
          "without D0; q=15 is one. Constant chain verified for log D >= 100.")


def multiply_linear(v, p, c0, c1):
    """Multiply by c0+c1 sqrt(p) in the squarefree radical basis."""
    out = Counter()
    for d, c in v.items():
        assert d % p
        out[d] += c0 * c
        out[d * p] += c1 * c
    return out


def divisor_weights():
    for q in [1, 3, 4, 6, 8, 15, 27, 42, 72, 105, 256, 675, 1155, 2310, 30030]:
        direct = Counter()
        for d in divisors(q):
            row = {1: Q(primitive(d), phi(q))}
            for p, _ in factors(q):
                if d % p:
                    row = multiply_linear(row, p, Q(p, p-1), Q(1, p-1))
            direct.update(row)
        factored = {1: Q(1)}
        for p, e in factors(q):
            c = Q(1, (p - 1) * phi(p**e))
            factored = multiply_linear(factored, p, 1 + c, c)
        assert direct == factored

    # The full primorial supremum converges. Bound the infinite tail using
    # 1/((p-1)(sqrt(p)-1)) <= (26/25)/p^(3/2) for p>1000.
    lo = hi = Q(1)
    for p in range(2, 1001):
        if factors(p) != [(p, 1)]:
            continue
        root = Decimal(p).sqrt()
        lo *= 1 + 1 / ((p - 1) * (Q(root.next_plus()) - 1))
        hi *= 1 + 1 / ((p - 1) * (Q(root.next_minus()) - 1))
        if p in (7, 31, 127, 997):
            print(f"Primorial through {p}: divisor weight {decimal_string(lo, 6)}")
    assert Q(1001, 1000)*Q(31, 30) < Q(26, 25)
    tail_upper = 1 / (1 - Q(52, 25 * 31))  # e^u <= 1/(1-u), 0<=u<1
    assert hi * tail_upper < 10
    print("Euler divisor sum: 15 exact radical comparisons; full primorial limit "
          "lies between the last lower bound and 10 (hence log log q is not tight).")


@lru_cache(None)
def h_integer(t):
    ez = Decimal(-t).exp()
    low = Q(ez.next_minus())
    high = Q(ez.next_plus())
    return -log_bounds(1 - low)[1], -log_bounds(1 - high)[0]


@lru_cache(None)
def bandwidth_j(a, v):
    # j-H(Aj/V)>=2 iff A j/V>=H(j-2).
    for j in range(4, 1000):
        x = Q(a * j, v)
        lo, hi = h_integer(j - 2)
        if x >= hi:
            return j
        assert x < lo
    raise AssertionError("test range too short")


@lru_cache(None)
def moment(v, width):
    slo, shi = log_bounds(v)
    lo = (1 - 1/slo) * v / width
    hi = (1 - 1/shi) * v / width
    r = lo.numerator // lo.denominator
    assert r <= lo <= hi < r + 1
    return r


def stopping():
    states = floors = high = end_shift = 0
    # For k=1/2 a Taylor cutoff ceil(12L) suffices: in Section 3 K<32.
    k_len = 32
    assert Q(2 * 13 * 8, 7) < k_len
    for d in (2**24, 2**48, 2**96):
        ell = log_bounds(d)[0]
        target = 1 - Q(4, 5) / ell
        layer = 2 * d
        while layer >= 2**10:
            cost = Q(k_len, layer**3)
            assert cost <= 1/(10*log_bounds(2*layer)[1])
            for v in [layer//2, layer, 2*layer]:
                slo, shi = log_bounds(v)
                assert cost + 1 - 1/shi <= target
                assert Q(9, 10) / log_bounds(4*d)[1] >= Q(4, 5)/ell
                for a in {1, max(1, v//1024), d//4}:
                    assert 1 <= a <= d//4
                    jmax = bandwidth_j(a, v)
                    states += 1
                    end_shift += a == 1
                    r0 = moment(v, 1)
                    assert r0 >= Q(v, 2)
                    assert cost + Q(r0, layer**4) <= target
                    assert Q(k_len, (2*layer)**3) + Q(1, layer**3) <= target
                    assert cost <= target
                    for w in range(1, jmax + 1):
                        r = moment(v, w)
                        assert cost + Q(r*w, v) <= target
                        floors += 1
                        if w > 1 and slo - jmax >= 33:
                            # Markov exponent analogue for test log C=2, C'=20.
                            gap = jmax + 1 - w
                            exponent = r * (slo - 6*log_bounds(gap)[1] - 2)
                            assert exponent >= v + Q(8*v, jmax)
                            high += 1
            layer //= 2
    assert min(states, high, end_shift) > 0
    print(f"Stopping: {states} states ({end_shift} at eta D=1), {floors} "
          f"certified floors, {high} long-block high-tail exponent checks; "
          "all five length budgets pass.")


def convolutions():
    # Phase is in Z/4, None means the character vanishes. Cases include the
    # quartic character modulo 5 and conductors 1,4,5,8; all sums in Z[i].
    maps = {1: {0: 0}, 4: {1: 0, 3: 2}, 5: {1: 0, 2: 1, 4: 2, 3: 3},
            8: {1: 0, 3: 2, 5: 2, 7: 0}}
    roots = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    xcap = 400
    cases = [(30, 1), (36, 4), (20, 5), (45, 5), (75, 5),
             (210, 5), (72, 8), (40, 8), (125, 5)]
    shrinking = 0
    for q, d in cases:
        phase = maps[d]
        missing = {p for p, _ in factors(q) if d % p}
        for is_lambda in (False, True):
            primitive_sum = [(0, 0)]
            induced_sum = [(0, 0)]
            smooth = []
            for n in range(1, xcap + 1):
                a = phase.get(n % d)
                sign = (-1)**sum(e for _, e in factors(n)) if is_lambda else mu(n)
                u, v = (0, 0) if a is None else roots[a]
                u, v = sign*u, sign*v
                h, k = primitive_sum[-1]
                primitive_sum.append((h + u, k + v))
                h, k = induced_sum[-1]
                if gcd(n, q) != 1:
                    u = v = 0
                induced_sum.append((h + u, k + v))
                # L(2s,chi^2)/L(s,chi) receives factors (1+chi*(p)p^-s).
                if all(p in missing and (not is_lambda or e == 1)
                       for p, e in factors(n)):
                    assert a is not None
                    smooth.append((n, roots[a]))
            for x in range(1, xcap + 1):
                real = imag = 0
                for m, (u, v) in smooth:
                    if m > x:
                        break
                    h, k = primitive_sum[x//m]
                    real += u*h - v*k
                    imag += u*k + v*h
                    shrinking += (m > 1 and d*d > x//m)
                assert (real, imag) == induced_sum[x]
    assert shrinking > 0
    print(f"Convolutions: {2*xcap*len(cases)} exact Gaussian-integer prefix "
          f"identities for mu and lambda, {shrinking} summands with m>1, d^2>floor(x/m).")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O; the verifier uses assertions.")
    with localcontext() as context:
        context.prec = 100
        hybrid_rows()
        density()
        divisor_weights()
        stopping()
        convolutions()
    print("PASS (finite arithmetic and parameter checks).")
