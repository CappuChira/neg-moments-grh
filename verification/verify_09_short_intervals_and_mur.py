#!/usr/bin/env python3
"""Z15 finite certificates and oscillatory diagnostics. Run with python3 -B."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, lcm, prod


# Exact cyclotomic Gauss reconstruction from the verified Z14 replay.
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



def moment_checks():
    """Finite exact floors, bandwidths and Schur margins; constants C are illustrative."""
    from decimal import Decimal, localcontext
    from fractions import Fraction as Q
    from functools import lru_cache
    from math import ceil

    @lru_cache(None)
    def ln_box(x):
        x = Q(x)
        if x == 1:
            return Q(0), Q(0)
        with localcontext() as ctx:
            ctx.prec = 310
            d = Decimal(x.numerator) / Decimal(x.denominator)
            return Q(d.next_minus().ln().next_minus()), Q(d.next_plus().ln().next_plus())

    @lru_cache(None)
    def h_box(n):
        with localcontext() as ctx:
            ctx.prec = 310
            e = Decimal(-n).exp()
            low, high = Q(e.next_minus()), Q(e.next_plus())
        return -ln_box(1 - low)[1], -ln_box(1 - high)[0]

    def minimal_j(A, v):
        def eligible(j):
            low, high = h_box(j - 2)
            arg = A * j / v
            if arg >= high:
                return True
            assert arg < low, "bandwidth ambiguous"
            return False

        lo, hi = 3, 4
        while not eligible(hi):
            lo, hi = hi, 2 * hi
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if eligible(mid):
                hi = mid
            else:
                lo = mid
        assert eligible(hi) and (hi == 4 or not eligible(hi - 1))
        return hi

    def order(v, s, theta, i):
        left = (theta - 1 / s[0]) * v / i
        right = (theta - 1 / s[1]) * v / i
        m = left.numerator // left.denominator
        assert m <= left <= right < m + 1, "floor ambiguous"
        return m

    def run_state(v, A, theta, rho, D, L):
        S = ln_box(v)
        J = minimal_j(A, v)
        D_b = theta * D
        sl, su = S
        reserve = Q(4, 5) * theta / ln_box(D_b)[0]
        assert ln_box(D_b)[0] >= 100
        assert Q(9, 10) / ln_box(4 * D)[1] >= reserve
        short = Q(64, L**3) if L else Q(0)
        if L:
            assert short <= Q(1, 10) / ln_box(2 * L)[1]
            assert Q(66, L**3) <= theta / 2
        assert theta - 1/sl > 0
        high = sl - rho*J >= 18 + 12/theta
        kappa = min(Q(1, 3), rho/2)
        compare = (sl-18)/J >= kappa
        checks = first = 0
        for i in range(1, J + 1):
            m = order(v, S, theta, i)
            assert short + Q(m*i, v) <= theta - reserve
            if i == 1:
                assert m >= theta*v/2
                continue
            d = J + 1 - i
            # The next two inequalities test the displayed proof with log C=2.
            # C'=18 works for kappa>=1/4. No claim on analytic implicit C.
            logbase = sl - 6*ln_box(d)[1] - 2
            if compare:
                assert logbase > 0
                # Enough margin to absorb the intervals around log V.
                assert logbase >= i*(su-18)/J
                assert m*logbase >= (theta-1/su)*v*(su-18)/J - sl
                first += 1
            if high:
                assert m*logbase >= rho*theta*v + 8*Q(v, J)
                checks += 1
        return J, checks, first

    states = sharp = middle = firsts = high = deficit = deficit_checks = 0
    for Dexp in (176, 256, 320):
        D = 2**Dexp
        for theta in (Q(1,4), Q(1,2), Q(2,3), Q(7,8), Q(1)):
            for rho in (Q(1,2), Q(1), Q(2)):
                # Supercritical A = eta D is chosen above a sample K floor.
                power = Dexp*(1-1/rho) if rho > 1 else 0
                A_min = Q(ceil(Q(2**(ceil(power)+20))/ln_box(D)[0])) if rho > 1 else Q(1,4)
                if rho > 1:
                    assert A_min * ln_box(D)[0] >= 2**(power+20)
                for A in (A_min, Q(D,4)):
                    for Lexp in (24, 48, Dexp//2, Dexp, Dexp+1):
                        L = 2**Lexp
                        for v in (L//2, L, 2*L):
                            j, h, f = run_state(v,A,theta,rho,D,L)
                            states += 1
                            sharp += j
                            high += h
                            firsts += f
    for k in (320, 384):
        a_low, a_high = ln_box(2**k)
        for theta in (Q(1,4), Q(2,3), Q(1)):
            for rho in (Q(1,2), Q(1), Q(2)):
                n, den = rho.numerator, rho.denominator
                D = 2**int(k*rho)
                A = Q(D,2**k)
                # Use approximate values solely to pick integers and then
                # prove D>=E and v>=E by rational inequalities.
                with localcontext() as ctx:
                    ctx.prec = 40
                    a = Decimal(k)*Decimal(2).ln()
                    R = Decimal(n)/den
                    U = Decimal(D)/(a**R)
                    vals = (int(2*U/a)+1, int(U/4)+1, int(U)+1, D)
                for v in vals:
                    assert E_bound(v, a_low, n, den, k)
                    assert E_bound(D, a_low, n, den, k)
                    j, h, f = run_state(v,A,theta,rho,D,None)
                    middle += j
                    firsts += f
                    high += h
                    states += 1
                    sl, su = ln_box(v)
                    deficit += su-rho*j < 18+12/theta
                    # Bound rV minus the first Markov exponent by an explicit
                    # multiple of E on these finite samples, also when eta D < 1.
                    gap = max(Q(0), rho*theta*v - (theta-1/sl)*v*(sl-18)/j + su)
                    assert gap**den * a_high**(n+den) <= 10**(8*den) * 2**(k*n)
                    deficit_checks += 1
    assert min(high, middle, deficit) > 0
    print(f"Moments: {states} certified bandwidths; {sharp} sharp and {middle} "
          f"middle integer orders; {firsts} Markov log lower bounds and "
          f"{high} high-tail exponents at sample log C=2; {deficit} middle-band states, "
          f"{deficit_checks} rational scalar deficit bounds at sample C=10^8.")


def E_bound(v, a_low, numerator, denominator, k):
    """Lower interval endpoint certifies v >= exp(rho*a)/a**(rho+1)."""
    return v**denominator * a_low**(numerator+denominator) >= 2**(k*numerator)


def check_arithmetic():
    """Formal Euler-coefficient identities and rational enclosures at real orders."""
    from collections import Counter
    from fractions import Fraction as Q
    from functools import lru_cache
    from math import comb, gcd, isqrt, prod

    @lru_cache(None)
    def parts(n):
        factors = []
        p = 2
        while p * p <= n:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            if e:
                factors.append((p, e))
            p += 1
        if n > 1:
            factors.append((n, 1))
        return tuple(factors)

    @lru_cache(None)
    def divisors(n):
        low = [k for k in range(1, isqrt(n) + 1) if n % k == 0]
        return sorted(set(low) | {n // k for k in low})

    @lru_cache(None)
    def phi(n):
        return sum(gcd(a, n) == 1 for a in range(1, n + 1))

    @lru_cache(None)
    def primitive(n):
        return phi(n) - sum(primitive(d) for d in divisors(n) if d < n)

    def root_bounds(x, degree, bits=96):
        # X = x * 2^(degree*bits); m^degree <= X iff m^degree <= floor(X).
        count = (x.numerator << (degree * bits)) // x.denominator
        if degree == 2:
            low = isqrt(count)
        else:
            low, high = 0, 1 << ((count.bit_length() + degree - 1) // degree)
            while high - low > 1:
                middle = (low + high) // 2
                if middle ** degree <= count:
                    low = middle
                else:
                    high = middle
        unit = 1 << bits
        lower, upper = Q(low, unit), Q(low + 1, unit)
        assert lower ** degree <= x < upper ** degree
        return lower, upper

    orders = tuple(map(Q, ('1/3', '1/2', '4/5', '1', '3/2', '2', '11/4', '5')))
    @lru_cache(None)
    def factor_bounds(p, r):
        # t/(t-1) decreases for t=sqrt(p)>1.
        lo, hi = root_bounds(Q(p), 2)
        a = (hi / (hi - 1)) ** r.numerator
        b = (lo / (lo - 1)) ** r.numerator
        if r.denominator == 1:
            return a, b
        return root_bounds(a, r.denominator)[0], root_bounds(b, r.denominator)[1]

    q_values = list(range(1, 241)) + [256, 270, 512, 675, 900, 1155, 2310, 7560, 27720]
    formal = enclosures = coefficients = 0
    for q in q_values:
        factors = parts(q)
        masses = Counter()
        for l in divisors(q):
            key = tuple(p for p, _ in factors if l % p != 0)
            masses[key] += primitive(l)
        # In independent indeterminates Y_p the local polynomial is
        # (phi(p^m)-1)+Y_p. This checks arbitrary fixed real powers at once.
        expected = {(): 1}
        for p, e in factors:
            expected = {k + extra: v * w
                        for k, v in expected.items()
                        for extra, w in (((), phi(p**e)-1), ((p,), 1))}
        assert all(masses[k] == expected.get(k, 0) for k in set(masses) | set(expected))
        assert sum(masses.values()) == phi(q)
        assert (primitive(q) == 0) == (q % 4 == 2)
        formal += 1
        for r in orders:
            left, right = [], []
            for side in (0, 1):
                lhs = sum(Q(count, phi(q)) * prod(factor_bounds(p, r)[side] for p in key)
                          for key, count in masses.items())
                rhs = prod(1 + (factor_bounds(p, r)[side]-1) / phi(p**e) for p, e in factors)
                left.append(lhs)
                right.append(rhs)
            assert left == right
            assert 0 <= left[1] - left[0] < (1 + left[0]) / (1 << 65)
            enclosures += 1

    def local_series(r, n):
        values = [Q(1)]
        for j in range(1, n + 1):
            values.append(-values[-1] * (r - j + 1) / j)
        return values

    for r in orders:
        a = local_series(r, 32)
        m = -(-r.numerator // r.denominator)
        for j, value in enumerate(a):
            assert abs(value) <= comb(m+j-1, j)
            if r.denominator == 1 and j > r.numerator:
                assert value == 0
        for t in orders:
            b, c = local_series(t, 32), local_series(r + t, 32)
            for j in range(33):
                assert sum(a[i]*b[j-i] for i in range(j+1)) == c[j]
                coefficients += 1
    print(f"AP Euler polynomials {formal}, certified real-order Euler products {enclosures}, "
          f"binomial convolutions {coefficients}")


def check_geometry():
    """Check powers in height, cutoff, and widening using rational log coordinates."""
    from fractions import Fraction as Q
    states = below_unit = extra_width = 0
    for numerator in range(24, 49):
        phi_power = Q(numerator, 48)
        j = phi_power - Q(1, 2)
        log_r = 1 - phi_power
        for tau in {Q(1, 2), 1 / (3 - 2*phi_power)}:
            for qi in range(numerator-24+1):
                q = Q(qi, 48)
                for li in range(qi+1):
                    l = Q(li, 48)
                    # B>=1. B<1 belongs to the bounded-height argument.
                    for bi in range(49-qi-(numerator-24)):
                        b = Q(bi, 48)
                        raw = b-log_r
                        pad = tau*(l+b)-l
                        width = max(0, raw, pad)
                        assert width <= b
                        assert l+width >= tau*(l+b)
                        assert l/2 <= j/2
                        assert (l+b)/2-log_r <= j/2
                        assert (tau-Q(1,2))*(l+b) <= j/2
                        assert l/2+width-b/2 <= j/2
                        assert (q+b)/2-log_r <= j/2
                        below_unit += raw < 0
                        extra_width += pad > max(0, raw)
                        states += 1
    # Fixed sqrt(x)/l widening at the counterexample in the report.
    assert Q(1, 2) + Q(1, 2) - Q(1, 3) - Q(7, 12) == Q(1, 12)
    print(f"Geometry: {states} exact rational log-scale cases, {below_unit} "
          f"subunit native widths, {extra_width} cases requiring padding.")


def check_kernel():
    """Finite kernel diagnostics with a C^3 spline and independent far-tail formula."""
    from cmath import exp
    from fractions import Fraction as Q
    from math import ceil, comb, floor, log, log1p, prod
    from itertools import pairwise

    # Uniform (0,1) draws U_1,...,U_4 give an explicit spline density for their mean.
    def weight(v, h):
        u = 4*h*(1-v)
        if u <= 0:
            return 0
        if u >= 4:
            return 1
        # Symmetry avoids cancellation at the full-weight end.
        z = min(u, 4-u)
        cdf = (z**4 - 4*max(0, z-1)**4) / 24
        return cdf if u <= 2 else 1-cdf

    integers = 0
    for i in range(24, 44):
        x = Q(i*4+1, 4)
        for y in (Q(1), Q(5, 4), Q(15, 4), Q(8), x):
            z1, z2 = floor(x)+Q(1,2), floor(x+y)+Q(1,2)
            for n in range(1, floor(x+y)+3):
                assert weight(n/z2, 4*z2)-weight(n/z1, 4*z2) == int(x < n <= x+y)
                integers += 1

    nodes = (.1834346424956498, .5255324099163290, .7966664774136267, .9602898564975363)
    weights = (.3626837833783620, .3137066458778873, .2223810344533745, .1012285362903763)
    nodes_weights = [(sign*u,w) for u,w in zip(nodes,weights) for sign in (-1,1)]

    def integrate(z1, z2, omega, t, refine, via_log):
        ratio, h = z1/z2, 4*z2
        cut = sorted({c*(1-k/(4*h)) for c in (1,ratio) for k in range(5)})
        acc = 0j
        for left, right in pairwise(cut):
            panels = max(1, ceil((right-left)*(abs(omega)+abs(t)/left)/3))*refine
            v1, v2 = (log(left),log(right)) if via_log else (left,right)
            half = (v2-v1)/(2*panels)
            for j in range(panels):
                for u, w in nodes_weights:
                    point = v1 + half*(2*j+1+u)
                    v = exp(point).real if via_log else point
                    amp = (weight(v,h)-weight(v/ratio,h))*v**(-.375)
                    acc += w*half*amp*(v if via_log else 1)*exp(1j*(omega*v+t*log(v)))
        return acc

    def plain_exact(s, ratio, h):
        # Four integrations over [0,1] of (1-sum(U_j)/(4h))^s,
        # followed by the scale subtraction. Used at large heights only.
        diff = sum((-1)**k*comb(4,k)*exp((s+4)*log1p(-k/(4*h))) for k in range(5))
        return (1-exp(s*log(ratio))) * (4*h)**4 * diff / prod(s+k for k in range(5))

    samples = tails = 0
    worst = 0.0
    for z1,z2 in ((30.5,31.5),(24.5,31.5),(48.5,71.5),(30.5,60.5)):
        h, ratio = 4*z2, z1/z2
        width = 1-ratio*(1-1/h)
        # All the interior breaks give exact total variation since the ramps are disjoint.
        breaks = sorted({c*(1-k/(4*h)) for c in (1,ratio) for k in range(5)})
        values = [weight(v,h)-weight(v/ratio,h) for v in breaks]
        assert abs(sum(abs(a-b) for a,b in pairwise(values))-2) < 1e-12
        for omega in (0, .375, -3.5, 24., -69., 192.):
            ends = sorted((-omega, -omega*ratio))
            band_width = ends[1]-ends[0]
            tests = {0., 1., -2., *ends, sum(ends)/2, 2*abs(omega)+3, -3*abs(omega)-5}
            for direction, edge in ((-1, ends[0]), (1,ends[1])):
                for gap in (.25, 2., max(3.,band_width), 80.):
                    tests.add(edge+direction*gap)
            for t in tests:
                value = integrate(z1,z2,omega,t,1,False)
                independent = integrate(z1,z2,omega,t,2,True)
                worst = max(worst, abs(value-independent))
                assert abs(value-independent) < 8e-12
                dist = max(0., ends[0]-t, t-ends[1])
                assert abs(value) <= 1.5*width
                assert abs(value) <= 10/(1+abs(omega))**.5
                assert abs(value) <= 12/(1+dist)
                samples += 1
        for t in (z2**3/2, z2**3, 8*z2**3, -100*z2**3):
            for omega in (0., .125, -1.):
                # Taylor expansion with absolute integrated remainder < 5e-42.
                s, multiplier, value = .625+1j*t, 1+0j, 0j
                for k in range(36):
                    value += multiplier*plain_exact(s+k, ratio, h)
                    multiplier *= (1j*omega)/(k+1)
                tail_bound = 8*(1+h+abs(omega))**2/(1+t*t)
                assert abs(value) < tail_bound
                tails += 1
    print(f"Kernel: {integers} exact endpoint identities; {samples} spline quadratures "
          f"(max independent difference {worst:.3g}); {tails} far-tail diagnostics.")


def check_weight_geometry():
    """Enumerate Z15-2 layers and compare their sums to prime-power aggregation."""
    from functools import lru_cache
    from math import gcd, prod
    @lru_cache(None)
    def divs(n):
        return tuple(k for k in range(1,n+1) if n % k == 0)
    def prime_powers(q):
        for p in range(2, q+1):
            if q % p:
                continue
            m = 0
            while q % p == 0:
                m += 1
                q //= p
            yield p,m
            if q == 1:
                break
    def phi(q):
        return prod(p**(m-1)*(p-1) for p,m in prime_powers(q))
    @lru_cache(None)
    def star(l):
        return phi(l)-sum(star(d) for d in divs(l) if d < l)
    cases = 0
    for q in (*range(1,121), 192,210,256,420,924):
        for exponent in (0., .125, .25, .375, .5):
            tau = .5 + exponent
            total = 0.
            for d in divs(q):
                h = q//d
                for l in divs(h):
                    k = h//l
                    if gcd(k,l)>1 or any(m>1 for _,m in prime_powers(k)):
                        continue
                    A = prod(1/(1-p**-.5) for p,m in prime_powers(q) if l%p)
                    total += d**-.5 * star(l)/phi(h) * A * (l/q)**exponent
            def local(p,m):
                A = 1/(1-p**-.5)
                full = sum(p**(-tau*e)*star(p**(m-e))/phi(p**(m-e)) for e in range(m))
                return full + A*(p**(-tau*m)+p**(-tau*(m-1)-exponent)/(p-1))
            expected = prod(local(p,m) for p,m in prime_powers(q))
            assert abs(total-expected) <= 5e-13*expected
            if exponent == .5:
                z = prod(1+p**(-m)*p**.5*(2*p**.5-1)/((p**.5-1)*(p-1)) for p,m in prime_powers(q))
                assert abs(total-z) <= 5e-13*z
            cases += 1
    print(f"Weights: {cases} full gcd/conductor sums vs. independent local products (floating point).")



def check_gram():
    """Primitive Gram entries in a cyclotomic ring; exact spacing and row counts."""
    from decimal import Decimal, localcontext
    gram = spacing = rows = 0
    for l in (1,2,3,4,5,8,9,12,15,16,24,25,35,45,60):
        chars = characters(l)
        units = [n for n in range(1, 26) if gcd(n,l) == 1]
        ring = phi(l)
        for n in units:
            for m in units:
                raw = Counter(int(ring*((c[n%l]-c[m%l]) % 1)) for c in chars)
                predicted = sum(mu(l//h)*phi(h) for h in divisors(l) if (n-m) % h == 0)
                raw[0] -= predicted
                assert is_zero(raw,ring)
                gram += 1
        if not chars:
            continue
        for b in (1,2,5,17,40):
            N = 100
            for n in range(1,N+1):
                if gcd(n,l)>1:
                    continue
                upper = sum(sum(abs(mu(l//h))*phi(h) for h in divisors(l)
                                if (n-m)%h == 0)
                            for m in range(max(1,n-N//(2*b)), min(N,n+N//(2*b))+1)
                            if m != n and gcd(m,l)==1)
                assert upper*b <= N*2**len(factors(l))
                rows += 1
    with localcontext() as ctx:
        ctx.prec=60
        for b in range(1,161):
            # ln(N/(N-1)) is the smallest positive log spacing up to N.
            N = 2*b
            below = (Decimal(N)/Decimal(N-1)).next_minus().ln().next_minus()
            assert below*2*b > 1
            spacing += 1
        db = Decimal(15).ln()
        assert (Decimal('0.8')*db/db.ln()).exp() < 9 < 20
        assert 15*2**len(factors(15)) == 20*nprimitive(15)
        # The hard [T,T+b] cross term has magnitude |2 sin(b log 2 /2)/(b log 2)|.
        assert 0 < Decimal(2).ln()*2 < 2  # b=4,N=2: sine at this argument is positive.
    print(f"Gram: {gram} cyclotomic entries, {rows} exact Schur row majorants, "
          f"{spacing} enclosed Fejer spacing tests.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    moment_checks()
    check_arithmetic()
    gauss()
    check_weight_geometry()
    check_geometry()
    check_gram()
    check_kernel()
    print('PASS')
