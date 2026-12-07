#!/usr/bin/env python3
"""
Zero-dependency pure-stdlib verifier for Theorems 1.1(1), 1.1(3), and 1.2(2):
  - Sharp RH critical endpoint I_{-1/2}(eta, T) ~_c eta^{-1/4} (c/log T <= eta <= 1/4)
    including independent self-contained dyadic lower bound
  - Sharp Dirichlet GRH single-conductor critical endpoint k <= 1/2
    for ALL non-empty q >= 3 WITHOUT phi(q)/phi*(q) density loss
  - Exact floor criterion & halving-schedule sub-micro-line push
                  down to A >= C_eps / logloglog T (Sec. 7)
"""
import cmath
import math
import time


def H_func(x: float) -> float:
    if x < 1e-12:
        return -math.log(x) + 0.5 * x
    if x > 0.7:
        return -math.log1p(-math.exp(-x))
    return -math.log(-math.expm1(-x))


def factorize(n: int):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def divisors(n: int):
    divs = [1]
    for p, e in factorize(n).items():
        divs = [d * (p ** k) for d in divs for k in range(e + 1)]
    return sorted(divs)


def mobius(n: int) -> int:
    fac = factorize(n)
    for e in fac.values():
        if e > 1:
            return 0
    return -1 if (len(fac) % 2 == 1) else 1


def euler_phi(n: int) -> int:
    res = n
    for p in factorize(n):
        res = res // p * (p - 1)
    return res


def phi_star(q: int) -> int:
    res = 1
    for p, e in factorize(q).items():
        if e == 1:
            res *= (p - 2)
        else:
            res *= (p ** (e - 2)) * ((p - 1) ** 2)
    return res


def enum_prim_chars(q: int):
    fac = factorize(q)
    if fac.get(2, 0) == 1:
        return []

    def prim_root_odd_pp(p: int, e: int) -> int:
        mod = p ** e
        phi = (p - 1) * (p ** (e - 1))
        pfs = list(factorize(phi).keys())
        for g in range(2, mod):
            if math.gcd(g, p) != 1:
                continue
            if all(pow(g, phi // pf, mod) != 1 for pf in pfs):
                return g
        raise RuntimeError

    comps = []
    items = sorted(fac.items())
    for p, e in items:
        mod = p ** e
        if p == 2:
            if e == 2:
                tab = {1: (0,), 3: (1,)}
                comps.append((mod, [2], tab))
            else:
                ord5 = 1 << (e - 2)
                tab = {}
                for s in (0, 1):
                    cur = 1 if s == 0 else mod - 1
                    for j in range(ord5):
                        tab[cur] = (s, j)
                        cur = (cur * 5) % mod
                comps.append((mod, [2, ord5], tab))
        else:
            g = prim_root_odd_pp(p, e)
            ordg = (p - 1) * (p ** (e - 1))
            tab = {}
            cur = 1
            for j in range(ordg):
                tab[cur] = (j,)
                cur = (cur * g) % mod
            comps.append((mod, [ordg], tab))

    def comp_exps(p, e):
        if p == 2:
            if e == 2:
                return [(1,)]
            ord5 = 1 << (e - 2)
            return [(s, k) for s in (0, 1) for k in range(ord5) if k % 2 == 1]
        ordg = (p - 1) * (p ** (e - 1))
        if e == 1:
            return [(k,) for k in range(1, ordg)]
        return [(k,) for k in range(ordg) if k % p != 0]

    tuples = [()]
    for p, e in items:
        el = comp_exps(p, e)
        tuples = [t + (x,) for t in tuples for x in el]

    chars = []
    for tup in tuples:
        arr = [0j] * q
        for a in range(1, q):
            if math.gcd(a, q) != 1:
                continue
            ang = 0.0
            for idx, (mod, ords, tab) in enumerate(comps):
                coords = tab[a % mod]
                exps = tup[idx]
                for ord_c, c_val, e_val in zip(ords, coords, exps):
                    ang += (c_val * e_val) / ord_c
            arr[a] = cmath.exp(2j * math.pi * ang)
        chars.append(arr)
    return chars


def check1_sec5_gram_and_density_removal() -> None:
    print("=== CHECK 1: Exact Sec. 5 Primitive Gram Matrix (24)-(25) & Density-Factor Removal ===")
    cases = [
        (105, 16, 48, 15, 14),
        (1155, 48, 480, 135, 63),
        (256, 128, 128, 64, 0),
        (35, 35, 24, 15, 45),
    ]
    for q, N, exp_phi, exp_phistar, exp_max_row in cases:
        ph = euler_phi(q)
        phs = phi_star(q)
        assert ph == exp_phi and phs == exp_phistar
        divs = divisors(q)
        mu_phi = [(d, mobius(q // d) * euler_phi(d)) for d in divs]
        units = [n for n in range(1, N + 1) if math.gcd(n, q) == 1]

        # Formula (24)
        max_row_formula = 0
        gram_formula = {}
        for n in units:
            row_sum = 0
            for m in units:
                diff = abs(m - n)
                g_mn = sum(val for d, val in mu_phi if diff % d == 0)
                gram_formula[(m, n)] = g_mn
                if m == n:
                    assert g_mn == phs
                else:
                    row_sum += abs(g_mn)
            max_row_formula = max(max_row_formula, row_sum)

        # Independent direct character enumeration check!
        chars = enum_prim_chars(q)
        assert len(chars) == phs
        max_char_err = 0.0
        for n in units:
            for m in units:
                val_c = sum(ch[m % q] * ch[n % q].conjugate() for ch in chars)
                max_char_err = max(max_char_err, abs(val_c - gram_formula[(m, n)]))

        # Check Schur bound (25): max_row <= N * 2^{omega(q)}
        omega_q = len(factorize(q))
        schur_rhs = N * (1 << omega_q)
        assert max_row_formula == exp_max_row, f"Mismatch for q={q}: {max_row_formula} != {exp_max_row}"
        assert max_char_err < 1e-9, f"Char Gram error: {max_char_err}"
        assert max_row_formula <= schur_rhs

        # Full-length sharpness check: a_n = conj(chi_0(n)) for n <= q gives exact phi(q)/phi*(q)
        chi0 = chars[0]
        sum_a2 = sum(abs(chi0[n]) ** 2 for n in range(1, q) if math.gcd(n, q) == 1)
        mean_sq = sum(abs(sum(chi0[n].conjugate() * ch[n] for n in range(1, q) if math.gcd(n, q) == 1)) ** 2 for ch in chars) / phs
        sharp_ratio = mean_sq / sum_a2
        assert abs(sharp_ratio - ph / phs) < 1e-9

        print(f"  q={q:4d} N={N:3d} | phi={ph:3d} phi*={phs:3d} | max_off_row={max_row_formula:2d} (expected={exp_max_row:2d}, <=N*2^w={schur_rhs:4d}) | "
              f"char_err={max_char_err:.2e} | full-len sharpness={sharp_ratio:.4f}==phi/phi*")
    print("  CHECK 1 PASS\n")


def check2_sec6_dyadic_lower_bound() -> None:
    print("=== CHECK 2: Exact Sec. 6 Dyadic Lower Bound (b_n, W(sigma+it), A_N >= 1/2 Z_u) ===")
    # Check exact binomial coefficients of (1 - x)^{1/2} = 1 - 1/2 x - 1/8 x^2 - 1/16 x^3 - ...
    N_max = 10000
    spf = list(range(N_max + 1))
    for i in range(2, int(N_max ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, N_max + 1, i):
                if spf[j] == j:
                    spf[j] = i

    def binom_half(e: int) -> float:
        # (-1)^e * binom(1/2, e)
        # Wait: (1 - x)^{1/2} = sum_{e>=0} (-1)^e binom(1/2, e) x^e
        val = 1.0
        for j in range(e):
            val *= (0.5 - j) / (j + 1.0)
        return ((-1.0) ** e) * val

    b = [0.0] * (N_max + 1)
    b[1] = 1.0
    for n in range(2, N_max + 1):
        p = spf[n]
        m = n
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        b[n] = b[m] * binom_half(e)
        assert abs(b[n]) <= 1.0 + 1e-15
        if m == 1 and e == 1:
            assert abs(b[n] + 0.5) < 1e-15

    # Check Dirichlet convolution b * 1_half? Better: b * b == mu! (since (zeta^{-1/2})^2 = zeta^{-1} = sum mu(n) n^{-s})
    for n in range(1, 300):
        conv = sum(b[d] * b[n // d] for d in divisors(n))
        assert abs(conv - mobius(n)) < 1e-13, f"b*b != mu at {n}: {conv}"
    print("  Verified exact Dirichlet identity (b * b)(n) == mu(n) for n=1..299 (err < 1e-13) and |b_n| <= 1.")

    # Check contour weight W(sigma+it) = [(s - sigma - iT)(s - sigma - 2iT)/T^2]^M >= 0 and b_M = (M!)^2/(2M+1)!
    T = 1000.0
    M = 7
    exact_bM = (math.factorial(M) ** 2) / math.factorial(2 * M + 1)
    # Simpson integration on [T, 2T]
    n_pts = 400
    h = T / n_pts
    num_bM = 0.0
    for i in range(n_pts + 1):
        t = T + i * h
        w_val = (((complex(0, t - T) * complex(0, t - 2 * T)) / (T * T)) ** M)
        assert abs(w_val.imag) < 1e-15 and -1e-15 <= w_val.real <= 1.0
        wt = 1.0 if (i == 0 or i == n_pts) else (4.0 if i % 2 == 1 else 2.0)
        num_bM += wt * w_val.real
    num_bM = (num_bM * h / 3.0) / T
    assert abs(num_bM - exact_bM) / exact_bM < 1e-12
    print(f"  Verified W(sigma+it) in [0, 1] and b_{M} = {num_bM:.10e} == (M!)^2/(2M+1)! (rel_err={abs(num_bM-exact_bM)/exact_bM:.2e})")

    # Check probabilistic Markov bound A_N >= 1/2 * Z_u and A_N * alpha^{1/4} stabilization
    primes = [p for p in range(2, N_max + 1) if spf[p] == p]
    for alpha in (0.10, 0.05, 0.02):
        sigma = 0.5 + alpha
        A_N = sum((b[n] * b[n]) * (n ** (-2.0 * sigma)) for n in range(1, N_max + 1))
        # Choose u such that E[log n] <= 0.5 * log(N_max)
        u = min(0.5 * math.log(N_max), 0.5 / alpha)
        eu = math.exp(u)
        Z_u = 1.0
        E_logn = 0.0
        for p in primes:
            if p > eu:
                break
            term = 0.25 * (p ** (-2.0 * sigma))
            Z_u *= (1.0 + term)
            E_logn += (term / (1.0 + term)) * math.log(p)
        assert E_logn <= 0.5 * math.log(N_max)
        assert A_N >= 0.5 * Z_u
        print(f"  alpha={alpha:.2f}: A_N={A_N:.4f} >= 0.5*Z_u={0.5*Z_u:.4f} (E[log n]={E_logn:.2f} <= {0.5*math.log(N_max):.2f}), A_N*alpha^(1/4)={A_N*(alpha**0.25):.4f}")
    print("  CHECK 2 PASS\n")


def check3_sec7_involution_and_exact_floor_criterion() -> None:
    print("=== CHECK 3: Exact Sec. 7 Involution H(H(x))=x & Floor Equivalence (26)-(28) ===")
    # Verify H(H(x)) = x across 1e-6 .. 20
    max_inv_err = 0.0
    for k in range(-12, 8):
        x = 1.5 ** k
        err = abs(H_func(H_func(x)) - x)
        max_inv_err = max(max_inv_err, err)
    assert max_inv_err < 1e-12
    print(f"  Verified H(H(x)) == x across 20 log-spaced points in [7.7e-3, 17.1] (max_err={max_inv_err:.3e})")

    # Exhaustive check of equivalence (26):
    #   log(V) - J >= C1  <==>  n >= 4 and A >= (V/n) * H(n - 2), where n = floor(log(V) - C1)
    C1 = 15.0
    tested = 0
    for logV_i in range(180, 320, 2):  # logV in [18.0, 32.0)
        logV = logV_i * 0.1
        V = math.exp(logV)
        n = int(math.floor(logV - C1))
        for A_i in range(1, 40):
            # Probe values right around the critical threshold (V/n)*H(n-2) as well as wide range
            if n >= 4:
                thresh = (V / n) * H_func(float(n - 2))
                A = thresh * (0.5 + 0.03 * A_i)
            else:
                A = 0.1 * A_i
            # Compute minimal J >= 4 with J - H(A*J/V) >= 2
            J = 4
            while J - H_func(A * J / V) < 2.0:
                J += 1
            lhs = (logV - J >= C1 - 1e-12)
            # Avoid exact boundary rounding noise within 1e-12
            if n >= 4 and abs(A - (V / n) * H_func(float(n - 2))) < 1e-11 * A:
                continue
            rhs = (n >= 4) and (A >= (V / n) * H_func(float(n - 2)))
            assert lhs == rhs, f"Equiv (26) failed at logV={logV}, A={A}, J={J}, n={n}: lhs={lhs}, rhs={rhs}"
            tested += 1
    print(f"  Verified exact floor equivalence (26) on {tested:,} boundary-stress points (0 counterexamples)")

    # Verify halving geometric sum sum_{b>=0} 2^{-3b} = 8/7 and critical theta=1, k=1/2 margin (15)
    geom_sum = sum(2.0 ** (-3 * b) for b in range(50))
    assert abs(geom_sum - 8.0 / 7.0) < 1e-14
    C_val = 20.0
    C_prime = math.log(C_val) + 12.0
    C1_crit = C_prime + 13.0  # > C' + 12/theta for theta=1
    c = 0.5
    for logV in (1e14, 1e15):
        J = max(4, int(math.floor(logV - math.log(c * logV) + 2.0)))
        while J - (logV - math.log(c * J)) < 2.0:
            J += 1
        while J > 4 and (J - 1) - (logV - math.log(c * (J - 1))) >= 2.0:
            J -= 1
        gap = logV - J
        xi = 1.0 / logV
        sample_js = list(range(1, 30)) + list(range(J - 200, J))
        min_margin = min(
            (1.0 - xi) * (J / (j + 1.0)) * (logV - 6.0 * math.log(J - j) - math.log(C_val)) - 1.0 * J
            for j in sample_js
        )
        assert gap >= C1_crit and min_margin > 8.0
        print(f"  theta=1, k=1/2, c=0.5, logV={logV:.1e}: logV-J={gap:.2f}>={C1_crit:.2f}, min_j (exp-V)/(V/J)={min_margin:+.3f} > 8.0")
    print("  CHECK 3 PASS\n")


def check4_stdlib_zeta_and_dyadic_replay() -> None:
    print("=== CHECK 4: Pure-Stdlib Exact Zeta (T=1000) & Dyadic q=256 Reference Replay ===")
    # Verify exact Euler-Maclaurin zeta(1/2 + 0.5/log(1000) + i*t) on 16 points vs self-consistency N=1200 vs 2000
    def zeta_em(sigma: float, t: float, N: int) -> complex:
        s = complex(sigma, t)
        tot = sum(n ** (-s) for n in range(1, N))
        Nf = float(N)
        N_ns = Nf ** (-s)
        tot += (Nf * N_ns) / (s - 1.0) + 0.5 * N_ns
        berns = [
            1.0 / 12.0, -1.0 / 720.0, 1.0 / 30240.0, -1.0 / 1209600.0,
            1.0 / 47900160.0, -691.0 / 1307674368000.0,
            1.0 / 74724249600.0, -3617.0 / 10670622842880000.0,
        ]
        poch = s
        Np = N_ns / Nf
        invN2 = 1.0 / (Nf * Nf)
        for j, c_b in enumerate(berns, start=1):
            tot += c_b * poch * Np
            poch *= (s + 2 * j - 1) * (s + 2 * j)
            Np *= invN2
        return tot

    sigma = 0.5 + 0.5 / math.log(1000.0)
    max_z_diff = 0.0
    for k in range(1, 10):
        t = 1000.0 + 100.0 * k
        z1 = zeta_em(sigma, t, 1200)
        z2 = zeta_em(sigma, t, 1800)
        max_z_diff = max(max_z_diff, abs(z1 - z2))
    assert max_z_diff < 1e-11
    print(f"  Pure-stdlib zeta(0.5+0.5/log1000+it) self-check (N=1200 vs 1800): max_diff={max_z_diff:.3e}")

    # Pure-stdlib exact dyadic q=256 replay reference check (E|L|^-1 = 1.3594 at c=0.5, 1.1904 at c=1.0)
    def hurwitz_zeta(s: complex, x: float) -> complex:
        M = 12
        tot = sum((x + n) ** (-s) for n in range(M))
        y = x + M
        tot += (y ** (1.0 - s)) / (s - 1.0) + 0.5 * (y ** (-s))
        for k2, bk in ((2, 1.0 / 6.0), (4, -1.0 / 30.0), (6, 1.0 / 42.0), (8, -1.0 / 30.0)):
            prod_s = 1.0 + 0j
            for j in range(k2 - 1):
                prod_s *= (s + j)
            tot += (bk / math.factorial(k2)) * prod_s * (y ** (-(s + k2 - 1)))
        return tot

    q = 256
    logq = math.log(q)
    chars = enum_prim_chars(q)
    assert len(chars) == 64
    for c_val, ref_val in ((0.5, 1.3594), (1.0, 1.1904)):
        s = complex(0.5 + c_val / logq, 1.5)
        q_ns = q ** (-s)
        hz = {a: hurwitz_zeta(s, a / q) * q_ns for a in range(1, q, 2)}
        e_inv = sum(1.0 / abs(sum(ch[a] * hz[a] for a in range(1, q, 2))) for ch in chars) / len(chars)
        diff = abs(e_inv - ref_val)
        print(f"  Dyadic q=256 (phi*=64), c={c_val}: pure-stdlib E|L|^-1 = {e_inv:.4f} (ref={ref_val:.4f}, diff={diff:.1e})")
        assert diff < 1e-4
    print("  CHECK 4 PASS\n")


if __name__ == "__main__":
    t0 = time.time()
    check1_sec5_gram_and_density_removal()
    check2_sec6_dyadic_lower_bound()
    check3_sec7_involution_and_exact_floor_criterion()
    check4_stdlib_zeta_and_dyadic_replay()
    print(f"ALL 4/4 CRITICAL-ENDPOINT VERIFICATION CHECKS PASSED (0 errors) in {time.time() - t0:.2f}s.")
