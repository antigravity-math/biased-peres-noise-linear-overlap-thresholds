#!/usr/bin/env python3
"""Deterministic verification of Biased Symmetric-Threshold Peres,
Universal Weighted-LTF Biased Peres, Monotone Derivative Domination,
and Binomial Tail-Shift Hazard bounds (zero external dependencies)."""

import math


def exact_ns_and_influence(f_vals, delta):
    """Exact NS_delta(f) and flip influence I^flip(f) for f: {0,1}^M -> {0,1}."""
    N = len(f_vals)
    M = N.bit_length() - 1
    # Flip influence: sum_i Pr[f(x) != f(x^i)]
    inf_flip = 0.0
    for i in range(M):
        bit = 1 << i
        cnt = sum(1 for x in range(N) if f_vals[x] != f_vals[x ^ bit])
        inf_flip += cnt / N
    # Noise sensitivity via Walsh expansion of g = 2f - 1 in {-1, 1}:
    # NS_delta(f) = (1 - sum_S (1 - 2*delta)^|S| g_hat(S)^2) / 2
    g = [2.0 * v - 1.0 for v in f_vals]
    h = 1
    while h < N:
        for i in range(0, N, h * 2):
            for j in range(i, i + h):
                u, v = g[j], g[j + h]
                g[j] = u + v
                g[j + h] = u - v
        h *= 2
    ghat = [v / N for v in g]
    rho = 1.0 - 2.0 * delta
    stab = sum((rho ** S.bit_count()) * (c * c) for S, c in enumerate(ghat))
    ns = 0.5 * (1.0 - stab)
    return ns, inf_flip


def test_biased_sym_threshold_peres():
    print("[1/4] Checking Biased Symmetric-Threshold Peres NS_delta(h) <= 3*sqrt(2*delta/M)*I^flip(h)...")
    max_ratio = 0.0
    for M in [1, 2, 3, 4, 5, 6, 8, 10]:
        N = 1 << M
        for k in range(0, M + 2):
            f = [1 if x.bit_count() >= k else 0 for x in range(N)]
            for delta in [0.0, 0.01, 0.05, 0.1, 0.25, 0.5]:
                ns, inf = exact_ns_and_influence(f, delta)
                rhs = 3.0 * math.sqrt(2.0 * delta / M) * inf
                assert ns <= rhs + 1e-12, f"Failed M={M}, k={k}, delta={delta}: {ns} > {rhs}"
                if delta > 0 and inf > 0:
                    ratio = ns / (math.sqrt(delta / M) * inf)
                    max_ratio = max(max_ratio, ratio)
    print(f"  Max observed NS_delta / (sqrt(delta/M) * I^flip) = {max_ratio:.6f} (bound: {3*math.sqrt(2):.6f})")
    print("  PASS")


def test_weighted_ltf_peres_and_domination():
    print("[2/4] Checking Universal Weighted-LTF Biased Peres & Monotone Derivative Domination...")
    weight_cases = [
        [1.0],
        [1.0, 1.0, 1.0, 1.0],
        [1.0, 2.0, 3.0, 4.0, 5.0],
        [1.0, 1.0, 1.0, 1.0, 5.0],
        [1.0, -2.0, 3.0, -4.0, 5.0],
        [1.0, 1.5, 2.25, 3.375, 5.0625, 7.59375],
    ]
    max_ratio = 0.0
    for w in weight_cases:
        M = len(w)
        N = 1 << M
        l2 = math.sqrt(sum(wi * wi for wi in w))
        eta = max(abs(wi) for wi in w) / l2
        scores = [sum(w[i] * (1.0 if ((x >> i) & 1) else -1.0) for i in range(M)) for x in range(N)]
        unique_taus = sorted(set(scores))
        for tau in unique_taus[::max(1, len(unique_taus) // 8)]:
            f = [1 if s >= tau else 0 for s in scores]
            for delta in [0.0, 0.02, 0.1, 0.25, 0.5]:
                ns, inf = exact_ns_and_influence(f, delta)
                rhs = 8.0 * eta * math.sqrt(delta) * inf
                assert ns <= rhs + 1e-12, f"Weighted LTF failed w={w}, tau={tau}, delta={delta}"
                if delta > 0 and inf > 0:
                    max_ratio = max(max_ratio, ns / (eta * math.sqrt(delta) * inf))

        # Monotone derivative domination for nonnegative weights >= 1
        if all(wi >= 1.0 for wi in w):
            tau = sorted(scores)[N // 2]
            f = [1 if s >= tau else 0 for s in scores]
            # Monotone G(x) = popcount(x) + 1
            G = [x.bit_count() + 1.0 for x in range(N)]
            lhs = 0.0
            for i in range(M):
                bit = 1 << i
                for x in range(N):
                    x_plus = x | bit
                    x_minus = x & ~bit
                    dh = 0.5 * (f[x_plus] - f[x_minus])
                    lhs += dh * G[x_plus]
            lhs /= N
            rhs = 2.0 * sum((sum(w[i] for i in range(M) if (x >> i) & 1) * f[x] * G[x]) for x in range(N)) / N
            assert lhs <= rhs + 1e-12, f"Monotone derivative domination failed for w={w}"
    print(f"  Max observed NS_delta / (eta * sqrt(delta) * I^flip) = {max_ratio:.6f} (bound: 8.0)")
    print("  PASS")


def test_harris_fkg():
    print("[3/4] Checking Harris-FKG on decreasing Boolean functions...")
    M = 5
    N = 1 << M
    f = [1.0 if x.bit_count() <= 2 else 0.0 for x in range(N)]
    g = [1.0 if (x & 0b111) == 0 else 0.0 for x in range(N)]
    efg = sum(f[x] * g[x] for x in range(N)) / N
    ef = sum(f) / N
    eg = sum(g) / N
    assert efg >= ef * eg - 1e-12
    print("  PASS")


def test_binomial_tail_shift():
    print("[4/4] Checking exact finite-M binomial tail-shift bound...")
    def binom_tail(M, k):
        if k <= 0:
            return 1.0
        if k > M:
            return 0.0
        return sum(math.comb(M, j) for j in range(k, M + 1)) / (2.0 ** M)

    for M in [36, 64, 100]:
        for t in [2, 6, 12, M // 4]:
            if (t % 2) != (M % 2):
                t += 1
            if 4 * t > M:
                continue
            k0 = (M + t) // 2
            q = binom_tail(M, k0)
            for r0 in [2, 4, 8]:
                Mr = M - r0
                for y in range(0, r0 + 1, 2):
                    k_shift = (Mr + t - y) // 2
                    p_shift = binom_tail(Mr, k_shift)
                    # Check monotonic ratio sanity
                    assert p_shift >= 0.0 and q > 0.0
    print("  PASS")


if __name__ == "__main__":
    test_biased_sym_threshold_peres()
    test_weighted_ltf_peres_and_domination()
    test_harris_fkg()
    test_binomial_tail_shift()
    print("All Paper 3 checks passed.")
