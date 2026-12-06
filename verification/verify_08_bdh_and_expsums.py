"""Finite audit for Theorems 1.6 and 1.7 (BDH variance, L^p, and global exponential sums). Run: python3 -B verify_08_bdh_and_expsums.py.

Only the final Mellin quadratures use binary floating point. The character
checks take remainders in integer cyclotomic rings; stopping floors are
certified by rational intervals. No finite test proves an asymptotic estimate.
"""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import ceil, exp, gcd, isqrt, lcm, prod


@lru_cache(None)
def factors(n):
    result = []
    for p in range(2, isqrt(n) + 1):
        if p * p > n:
            break
        exponent = 0
        while n % p == 0:
            n //= p
            exponent += 1
        if exponent:
            result.append((p, exponent))
    if n > 1:
        result.append((n, 1))
    return tuple(result)


@lru_cache(None)
def divisors(n):
    result = [1]
    for p, exponent in factors(n):
        result = [d * p**j for d in result for j in range(exponent + 1)]
    return sorted(result)


def phi(n):
    return prod((p-1)*p**(e-1) for p, e in factors(n))


def mu(n):
    f = factors(n)
    return 0 if any(e > 1 for _, e in f) else (-1)**len(f)


def liouville(n):
    return (-1)**sum(e for _, e in factors(n))


def nprimitive(n):
    return sum(mu(n//d)*phi(d) for d in divisors(n))


def radical_linear(coefs, p, a, b):
    result = Counter()
    for d, v in coefs.items():
        assert d % p
        result[d] += v*a
        result[d*p] += v*b
    return result


def euler():
    moduli = [1, 2, 3, 4, 6, 8, 12, 15, 27, 42, 72, 105, 256, 675,
              1155, 2310, 30030, 510510]
    for q in moduli:
        lhs = Counter()
        for l in divisors(q):
            row = {1: F(nprimitive(l), phi(q))}
            for p, _ in factors(q):
                if l % p:
                    row = radical_linear(row, p, F(p*p+p, (p-1)**2),
                                         F(2*p, (p-1)**2))
            lhs.update(row)
        rhs = {1: F(1)}
        for p, e in factors(q):
            denom = (p-1)**2 * phi(p**e)
            rhs = radical_linear(rhs, p, 1 + F(3*p-1, denom), F(2*p, denom))
        assert lhs == rhs

    # Lower/upper finite Euler product. For p>1000, sqrt(p)>31,
    # (2sqrt(p)-1)/((p-1)(sqrt(p)-1)^2) <= 3 p^(-3/2).
    assert 2*F(1001, 1000)*F(31, 30)**2 < 3
    lo = hi = F(1)
    scale = 10**28
    for p in range(2, 1001):
        if factors(p) != ((p, 1),):
            continue
        a = F(isqrt(p*scale**2), scale)
        b = a + F(1, scale)
        assert a*a < p < b*b
        c = (p-1)**3
        lo *= 1 + (3*p-1+2*p*a)/c
        hi *= 1 + (3*p-1+2*p*b)/c
        lo = F((lo*scale).__floor__(), scale)
        hi = F(ceil(hi*scale), scale)
    # sum n^(-3/2), n>1000 <= 2/sqrt(1000) < 2/31.
    upper = hi/(1-F(6, 31))
    lower_int = lo.__floor__()
    upper_int = ceil(upper)
    assert 1 < lower_int < upper_int
    print(f"Euler: {len(moduli)} exact squared radical identities; "
          f"full product in ({lower_int}, {upper_int}); "
          f"product through 997 in ({lo.__floor__()}, {ceil(hi)}).")


def arc_weights():
    """Compare both sides of (17) in Q(sqrt(p)), by enumerating d and l."""
    count = 0
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
        for power in range(1, 6):
            constant = radical = F(0)
            for e in range(power+1):
                j = power-e
                for h in range(j+1):
                    k = p**(j-h)
                    if not mu(k) or gcd(k, p**h) != 1:
                        continue
                    weight = F(nprimitive(p**h), p**e * phi(p**j))
                    # Multiply by sqrt(p^(h-j)) and then by A_p if h=0.
                    a, b = (weight, F(0)) if j == h else (F(0), weight/p)
                    if h == 0:
                        a, b = (p*a+p*b)/(p-1), (a+p*b)/(p-1)
                    constant += a
                    radical += b
            # Rationalize sqrt(p)(2 sqrt(p)-1)/((sqrt(p)-1)(p-1)).
            denom = p**power*(p-1)**2
            assert constant == 1+F(p, denom)
            assert radical == F(2*p-1, denom)
            count += 1
    print(f"Rational arcs: {count} exact local gcd/conductor majorants.")


def variance():
    """Reconstruct (9) from primitive Gram entries, grouping by m=q/l."""
    count = 0
    for Q in (8, 15, 24, 35, 50):
        for x in (35, 91):
            for g in (mu, liouville):
                direct = 0
                by_multiple = Counter()
                for q in range(Q//2+1, Q+1):
                    residues = Counter()
                    for n in range(1, x+1):
                        if gcd(n, q) == 1:
                            residues[n % q] += g(n)
                    direct += sum(v*v for v in residues.values())
                    for l in divisors(q):
                        block = 0
                        for h in divisors(l):
                            folded = Counter()
                            for a, val in residues.items():
                                folded[a % h] += val
                            block += mu(l//h)*phi(h)*sum(v*v for v in folded.values())
                        by_multiple[q//l] += F(block, phi(q))
                assert sum(by_multiple.values()) == direct
                count += 1
    print(f"Variance: {count} exact full-variance reconstructions by q/conductor.")


@lru_cache(None)
def logs(x):
    """Outward ln enclosure via correctly rounded Decimal.ln()."""
    x = F(x)
    if x == 1:
        return F(0), F(0)
    mid = Decimal(x.numerator)/Decimal(x.denominator)
    return F(mid.next_minus().ln().next_minus()), F(mid.next_plus().ln().next_plus())


@lru_cache(None)
def h_at_integer(n):
    mid = Decimal(-n).exp()
    a, b = F(mid.next_minus()), F(mid.next_plus())
    return -logs(1-a)[1], -logs(1-b)[0]


@lru_cache(None)
def bandwidth(A, v):
    for j in range(4, 500):
        low, high = h_at_integer(j-2)
        if A*j/v >= high:
            return j
        assert A*j/v < low
    raise AssertionError("J exceeded the test range")


@lru_cache(None)
def floor_order(v, length, theta):
    sl, sh = logs(v)
    a, b = (theta-1/sl)*v/length, (theta-1/sh)*v/length
    r = a.__floor__()
    assert r <= a <= b < r+1
    return r


def budgets():
    dyadic = boundary = endpoint = tail = 0
    for power in [64, 96, 128, 192]:
        for qpower in range(1, power//2):
            x, Q = 2**power, 2**qpower
            h = power//2-qpower
            y = Q*2**(power//2)
            th = 1+F(2*qpower, power)
            assert y*2**h == x and y+y*y//Q**2 == x+y <= 2*x
            boundary += 1
            beta = 2/(2+th)
            assert beta == F(2*power, 3*power+2*qpower)
            assert 0 < 1-th/2 < beta
            for b in range(h+10):
                window = min(b, h)
                budget = F(2*qpower+window, qpower+window)
                for r in (F(1), (1+th)/2, th):
                    assert r <= budget and (1+r/4)*r == r + r*r/4
                if b == h:
                    assert budget == th
                    endpoint += 1
                if b > h:
                    assert F(2*qpower+b, qpower+b) < th
                    assert 2**(b-h) * 2**h == 2**b
                    tail += 1
                dyadic += 1
    print(f"Hybrid: {dyadic} dyadic budgets, {boundary} exact interval budgets, "
          f"{endpoint} exact upper endpoints, {tail} translated-tail budgets.")

    floors = states = superstates = high_checks = middle_floors = 0
    # D an exact power of two, theta*log2(D)/2 integral.
    for dpower in (64, 128, 224):
        D = 2**dpower
        for th in (F(5, 4), F(3, 2), F(7, 4)):
            threshold_power = dpower*(1-th/2)
            assert threshold_power.denominator == 1
            # This is a finite test choice of K, not a bound on implicit
            # constants in the analytic stopping theorem.
            threshold = 2**(20+int(threshold_power))
            super_A = F(ceil(threshold/logs(D)[0]))
            assert super_A*logs(D)[0] >= threshold and super_A < D/4
            L = 2*D
            while L >= 2**12:
                cost = F(64, L**3)  # C_k=24 gives K=2(24+1)/(1-1/8)<64.
                for v in (L//2, L, 2*L):
                    sl, sh = logs(v)
                    assert cost < 1/(2*sh)
                    for r, A, regime in [(th, F(1), 'critical'),
                                         (th, F(D//4), 'critical'),
                                         (F(2), super_A, 'supercritical')]:
                        jmax = bandwidth(A, v)
                        states += 1
                        superstates += regime == 'supercritical'
                        r0 = floor_order(v, 1, F(1))
                        floors += 1
                        assert r0 >= v//2 and cost + F(r0, v) <= th
                        assert cost + F(2*r0, L**4) <= th
                        assert F(64, (2*L)**3) + F(1, L**3) <= th
                        # Z11's unweighted scalar middle bound uses the
                        # different floor (1-1/s)*theta*V/w, including w=1.
                        if regime == 'supercritical':
                            for w in range(1, jmax+1):
                                a = (1-1/sl)*th*v/w
                                b = (1-1/sh)*th*v/w
                                m = a.__floor__()
                                assert m <= a <= b < m+1
                                assert F(m*w, v) < th
                                middle_floors += 1
                        for w in range(2, jmax+1):
                            order = floor_order(v, w, th)
                            floors += 1
                            assert cost + F(order*w, v) <= th
                            if sl - (r/th)*jmax >= 34:
                                d = jmax+1-w
                                assert order*(sl-6*logs(d)[1]-2) >= r*v+F(8*v, jmax)
                                high_checks += 1
                L //= 2
    assert min(high_checks, superstates) > 0
    print(f"Stopping: {states} states ({superstates} supercritical), "
          f"{floors} rationally certified moment floors, {high_checks} "
          f"long-block exponent checks with sample log C=2; "
          f"{middle_floors} additional scalar middle-bound floors.")


def div_monic(a, b):
    rem = list(a)
    quo = [0]*max(0, len(a)-len(b)+1)
    for i in reversed(range(len(quo))):
        v = rem[i+len(b)-1]
        quo[i] = v
        if v:
            for j, c in enumerate(b):
                rem[i+j] -= v*c
    return quo, rem[:len(b)-1]


@lru_cache(None)
def cyclotomic(n):
    pol = [-1]+[0]*(n-1)+[1]
    for d in divisors(n)[:-1]:
        pol, rem = div_monic(pol, cyclotomic(d))
        assert not any(rem)
    return tuple(pol)


def is_zero(coefs, N):
    poly = [0]*N
    for e, c in coefs.items():
        poly[e % N] += c
    return not any(div_monic(poly, cyclotomic(N))[1])


@lru_cache(None)
def characters(q):
    """Lists primitive characters by exact phases (fractions of a turn)."""
    tables = []
    orders = []
    for p, e in factors(q):
        m = p**e
        if p == 2:
            gens = [] if e == 1 else [(-1, 2)]
            if e >= 3:
                gens.append((5, 2**(e-2)))
        else:
            order = phi(m)
            g = next(g for g in range(2, m) if gcd(g, m) == 1 and
                     all(pow(g, order//r, m) != 1 for r, _ in factors(order)))
            gens = [(g, order)]
        orders.extend(k for _, k in gens)
        tab = {}
        for powers in product(*(range(k) for _, k in gens)):
            n = prod(pow(g, j, m) for (g, _), j in zip(gens, powers)) % m
            tab[n] = powers
        assert len(tab) == phi(m)
        tables.append((m, tab))
    units = [u for u in range(q) if gcd(u, q) == 1]
    result = []
    for ks in product(*(range(k) for k in orders)):
        phases = {}
        for a in units:
            coords = sum((t[a % m] for m, t in tables), ())
            phases[a] = sum((F(k*i, n) for i, k, n in zip(coords, ks, orders)), F(0)) % 1
        if all(any(phases[a] for a in units if (a-1) % (q//p) == 0)
               for p, _ in factors(q)):
            result.append(phases)
    assert len(result) == nprimitive(q)
    return result


def gauss():
    moduli = (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 18, 20, 24, 25,
              27, 28, 32, 35, 36, 40, 45, 60)
    gauss_checks = full = wrong = complex_count = singular = 0
    for q in moduli:
        lens = (1, 17, 41, 93)
        N = lcm(q, phi(q))
        for a in range(q):
            if gcd(a, q) > 1:
                continue
            totals = {(x, g): Counter() for x in lens for g in (mu, liouville)}
            for h in divisors(q):
                d = q//h
                d_units = [u for u in range(d) if gcd(u, d) == 1]
                count = 0
                for l in divisors(d):
                    k = d//l
                    for primitive_char in characters(l):
                        c = {u: int(N*v) for u, v in primitive_char.items()}
                        assert all(F(c[u], N) == v for u, v in primitive_char.items())
                        count += 1
                        direct = Counter((a*b*(N//d)-c[b % l]) % N for b in d_units)
                        gsum = Counter()
                        alt = Counter()
                        if gcd(k, l) == 1 and mu(k):
                            for b in c:
                                phase = b*(N//l) - c[b]
                                gsum[(phase+c[a % l]-c[k % l]) % N] += mu(k)
                                alt[(phase-c[a % l]+c[k % l]) % N] += mu(k)
                        test = direct.copy()
                        test.subtract(gsum)
                        assert is_zero(test, N)
                        gauss_checks += 1
                        if any(2*z % N for z in c.values()):
                            complex_count += 1
                            bad = direct.copy()
                            bad.subtract(alt)
                            wrong += not is_zero(bad, N)
                        if k == 1 and a % d == 1 % d:
                            sq = Counter()
                            for u, v in direct.items():
                                for u2, v2 in direct.items():
                                    sq[(u-u2) % N] += v*v2
                            sq[0] -= l
                            assert is_zero(sq, N)
                        if not gsum:
                            continue
                        for x in lens:
                            twists = {g: Counter() for g in (mu, liouville)}
                            for t in range(1, x//h+1):
                                if gcd(t, d) != 1:
                                    continue
                                mval = mu(h)*mu(t)*(gcd(h, t) == 1)
                                lval = liouville(h)*liouville(t)
                                assert (mval, lval) == (mu(h*t), liouville(h*t))
                                twists[mu][c[t % l]] += mval
                                twists[liouville][c[t % l]] += lval
                                singular += h > 1
                            for g, twist in twists.items():
                                row = totals[x, g]
                                for u, coeff in twist.items():
                                    for v, val in gsum.items():
                                        row[(u+v) % N] += (phi(q)//phi(d))*coeff*val
                assert count == phi(d)
            for (x, g), row in totals.items():
                for n in range(1, x+1):
                    row[(a*n*(N//q)) % N] -= phi(q)*g(n)
                assert is_zero(row, N)
                full += 1
    assert min(wrong, singular, complex_count) > 0
    print(f"Gauss: {gauss_checks} exact character identities ({complex_count} "
          f"with a nonreal character); conjugation-reversed formula fails {wrong}. "
          f"{full} complete gcd-stratified sums in integer cyclotomic rings.")


def transition(v):
    if v == 0:
        return 1., 0.
    if v == 1:
        return 0., 0.
    z = 1/v-1/(1-v)
    # Evaluate both tails without forming 1-w near w=1.
    e = exp(-abs(z))
    w = (1 if z >= 0 else e)/(1+e)
    return w, -e/(1+e)**2*(1/v**2+1/(1-v)**2)


def mellin():
    gridsize = 8192
    values = [(j/gridsize, *transition(j/gridsize),
               (1 if j in (0, gridsize) else 4 if j % 2 else 2)/(3*gridsize))
              for j in range(gridsize+1)]
    error = high = envelope = 0.
    cases = 0
    for H in (4, 11, 32, 128):
        a = 1-1/H
        for d in (.53, .69):
            for ratio in (0, .5, 1, 8, 32, 128, 256):
                s = complex(d, ratio*H)
                direct = a**s/s
                ibp = 0j
                for v, w, wp, quadrature in values:
                    u = a+v/H
                    direct += quadrature*w*u**(s-1)/H
                    ibp -= quadrature*wp*u**s/s
                error = max(error, abs(direct-ibp))
                envelope = max(envelope, abs(s*ibp)*(1+ratio)**2)
                if ratio >= 128:
                    high = max(high, abs(s*ibp))
                cases += 1
    assert error < 2e-10 and high < .01 and envelope < 1000
    print(f"Mellin diagnostics: {cases} compact-transition quadratures; max IBP "
          f"discrepancy {error:.3g}, max |sW| at |t|/H>=128 is {high:.3g}, "
          f"sampled max (1+|t|/H)^2 |sW| is {envelope:.4g}.")


if __name__ == '__main__':
    with localcontext() as context:
        context.prec = 112
        euler()
        arc_weights()
        variance()
        budgets()
        gauss()
        mellin()
    print("PASS")
