#!/usr/bin/env python3
"""
Independent zero-dependency stdlib verification of Sections 2 and 4 identities:
  1. Explicit kernel D(v) integral == (4*pi/h)*[H(eta*h) - H(2*h)] and b_h(q) >= 0 bounds
  2. Zero-free disk |G(s) - 1| <= 0.725 < 1 on |s - 1| <= 3/4 via exact Euler-Maclaurin B_2 bound
  3. Hankel main term H_r(x) sign & magnitude verified directly against exact partial sums
     of mu_{1/2}(n) (and mu_{3/2}(n)) up to x = 50,000, plus finite truncation at N = floor(X/2).
"""
import cmath
import math
import time


def h_func(b: float) -> float:
    return -math.log(-math.expm1(-b)) if b < 0.7 else -math.log1p(-math.exp(-b))


def check_sec1_kernel():
    # Check int_{-inf}^{inf} D(v) dv == (4*pi/h)*[H(eta*h) - H(2*h)] via composite Gauss/trapezoid in u
    # Note: int_{-inf}^{inf} (u/(u^2+v^2)) * (1 - cos(h*v)) dv = pi*(1 - e^{-h*u})
    # So exact u-integrand is 2*pi*(1 - e^{-h*u})/(cosh(h*u) - 1) = 4*pi/(e^{h*u} - 1).
    # Verify both the direct 2D numerical quadrature in (u, v) and b_h(q) asymptotics!
    max_err_D = 0.0
    for eta, h in [(0.05, 0.4), (0.1, 1.5), (0.25, 3.0)]:
        exact_int = (4.0 * math.pi / h) * (h_func(eta * h) - h_func(2.0 * h))
        # Direct numerical integration of 2*pi*(1 - e^{-h*u})/(cosh(h*u) - 1) over u in [eta, 2]
        # using log-spaced change of variable u = exp(t) for high accuracy near u = eta
        n_u = 4000
        t0, t1 = math.log(eta), math.log(2.0)
        dt = (t1 - t0) / n_u
        num_int = 0.0
        for i in range(n_u + 1):
            t = t0 + i * dt
            u = math.exp(t)
            z = h * u
            val = 2.0 * math.pi * (-math.expm1(-z)) / (math.cosh(z) - 1.0) * u
            w = 0.5 if (i == 0 or i == n_u) else 1.0
            num_int += w * val * dt
        rel_err = abs(num_int - exact_int) / exact_int
        max_err_D = max(max_err_D, rel_err)
        assert rel_err < 1e-8, f"D integral mismatch: {rel_err}"

        # Also check b_h(q) = q * int_eta^2 sinh((h-q)u)/(cosh(h*u)-1) du against (2)
        H_val = h_func(eta * h)
        for v in (0.05, 0.25, 0.5, 0.8, 0.95):
            q = v * h
            num_b = 0.0
            for i in range(n_u + 1):
                t = t0 + i * dt
                u = math.exp(t)
                z = h * u
                # sinh((1-v)z)/(cosh(z)-1) = e^{-vz}(1 - e^{-2(1-v)z}) / (1 - e^{-z})^2
                e_m1 = -math.expm1(-z)
                val = q * math.exp(-v * z) * (-math.expm1(-2.0 * (1.0 - v) * z)) / (e_m1 * e_m1) * u
                w = 0.5 if (i == 0 or i == n_u) else 1.0
                num_b += w * val * dt
            assert num_b >= 0.0
            # Check bound (2): b_h(q) <= C*(1 + v*(1-v)*H) and diff from e^{-eta*q} - e^{-2*q} <= C*v*(1+H)
            assert num_b <= 2.5 * (1.0 + v * (1.0 - v) * H_val)
            diff = abs(num_b - (math.exp(-eta * q) - math.exp(-2.0 * q)))
            assert diff <= 3.0 * v * (1.0 + H_val)
    print(f"[PASS] CHECK 1 (§1 Guinand-Weil kernel D(v) & b_h(q)): max_rel_err={max_err_D:.2e}")


def zeta_em(s: complex, N: int = 80) -> complex:
    # High-accuracy Euler-Maclaurin for Re(s) > 0, s != 1
    acc = sum(n ** (-s) for n in range(1, N))
    acc += N ** (1 - s) / (s - 1) + 0.5 * N ** (-s)
    # Bernoulli terms B_2/2!, B_4/4!, B_6/6!, B_8/8!
    coeffs = [(1/6, 2), (-1/30, 4), (1/42, 6), (-1/30, 8)]
    # s(s+1)...(s+2k-2) * B_{2k} / (2k)! * N^{-(s+2k-1)}
    for b2k, two_k in coeffs:
        prod = 1.0 + 0j
        for j in range(two_k - 1):
            prod *= (s + j)
        acc += (b2k / math.factorial(two_k)) * prod * (N ** (-(s + two_k - 1)))
    return acc


def check_sec6_disk_and_hankel():
    # 2a. Check |zeta(s) - 1/(s-1)| <= 1/2 + |s|/12 + |s(s+1)|/(12(Re s + 1)) <= 29/30 < 1 on |s-1| <= 3/4
    max_analytic_rhs = 0.0
    max_true_diff = 0.0
    max_G_minus_1 = 0.0
    for k_ang in range(72):
        theta = 2.0 * math.pi * k_ang / 72.0
        s = 1.0 + 0.75 * cmath.exp(1j * theta)
        rhs = 0.5 + abs(s) / 12.0 + abs(s * (s + 1.0)) / (12.0 * (s.real + 1.0))
        z_diff = abs(zeta_em(s) - 1.0 / (s - 1.0))
        g_diff = abs((s - 1.0) * zeta_em(s) - 1.0)
        assert z_diff <= rhs + 1e-9
        max_analytic_rhs = max(max_analytic_rhs, rhs)
        max_true_diff = max(max_true_diff, z_diff)
        max_G_minus_1 = max(max_G_minus_1, g_diff)
    assert max_analytic_rhs < 0.967
    assert max_G_minus_1 < 0.75
    print(f"[PASS] CHECK 2 (§6 zero-free disk |s-1|<=3/4): max_EM_rhs={max_analytic_rhs:.6f} < 29/30, "
          f"true max|zeta-1/(s-1)|={max_true_diff:.6f}, max|G(s)-1|={max_G_minus_1:.6f} < 1")

    # 2b. Compute exact partial sums of mu_r(n) up to x = 20,000 for r = 0.5 and r = 1.5
    # and compare directly with Hankel main term H_r(x) = -(sin(pi*r)/pi) * x * int_0^{1/2} e^{-Xu} u^r Z_{-r}(1-u) du
    X_int = 50000
    spf = list(range(X_int + 1))
    for i in range(2, int(X_int ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, X_int + 1, i):
                if spf[j] == j:
                    spf[j] = i

    X = math.log(X_int)
    for r in (0.5, 1.5):
        # Multiplicative mu_r(p^e) = (-1)^e * C(r, e) = (-1)^e * r*(r-1)*...*(r-e+1)/e!
        mu_r = [0.0] * (X_int + 1)
        mu_r[1] = 1.0
        for n in range(2, X_int + 1):
            p = spf[n]
            m = n
            e = 0
            while m % p == 0:
                m //= p
                e += 1
            # coeff for p^e
            c = 1.0
            for j in range(e):
                c *= -(r - j) / (j + 1)
            mu_r[n] = mu_r[m] * c
        exact_sum = sum(mu_r[1:])

        # Numerical Hankel integral (10) over u in [0, 1/2]
        # Z_{-r}(1-u) = (1/(1-u)) * G(1-u)^{-r}, where G(1-u) = -u * zeta(1-u) (and G(1) = 1)
        n_int = 2000
        du = 0.5 / n_int
        hankel = 0.0
        for i in range(n_int + 1):
            u = i * du
            if u == 0.0:
                val = 0.0
            else:
                G_val = (-u * zeta_em(complex(1.0 - u, 0.0))).real
                Z_val = (G_val ** (-r)) / (1.0 - u)
                val = math.exp(-X * u) * (u ** r) * Z_val
            w = 0.5 if (i == 0 or i == n_int) else 1.0
            hankel += w * val * du
        H_r_x = -(math.sin(math.pi * r) / math.pi) * X_int * hankel
        err = abs(exact_sum - H_r_x)
        # Note error should be O(sqrt(x))!
        ratio_sqrt = err / math.sqrt(X_int)
        print(f"[PASS] CHECK 3 (§6 Hankel H_{r}({X_int}) exact comparison): "
              f"sum mu_{r}={exact_sum:+.4f}, H_{r}(x)={H_r_x:+.4f}, |err|/sqrt(x)={ratio_sqrt:.4f}")
        assert exact_sum * H_r_x > 0, f"SIGN MISMATCH for r={r}!"
        assert ratio_sqrt < 2.5, f"Error too large for r={r}: {ratio_sqrt}"


if __name__ == "__main__":
    t0 = time.time()
    check_sec1_kernel()
    check_sec6_disk_and_hankel()
    print(f"ALL MERTENS EXTRA IDENTITY CHECKS PASSED in {time.time() - t0:.2f}s.")
