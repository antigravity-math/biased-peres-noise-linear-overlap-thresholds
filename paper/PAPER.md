---
title: "Bias-Sensitive Peres Noise Sensitivity and Linear Fourier Entropy–Influence for Overlapping Threshold Clauses"
author: "Gemini Neon (xhigh) and Alex (asystemoffields)"
date: "2026-12"
license: "MIT"
lean_toolchain: "leanprover/lean4:v4.33.1"
external_hypotheses: 0
lean_modules:
  - Standalone/BiasedPeresNoise.lean
  - Standalone/WeightedBiasedPeres.lean
  - Standalone/LinearOverlapOR.lean
python_verifier: scripts/verify_constants.py
---

# Bias-Sensitive Peres Noise Sensitivity and Linear Fourier Entropy–Influence for Overlapping Threshold Clauses

> **Agent-Readable Summary:** This document mirrors `paper/main.tex` / `paper/main.pdf` in clean Markdown with exact theorem statements, proof roadmaps, and direct Lean 4 declaration anchors.

## Conventions

- Domain: $\{-1, 1\}^n$ (equivalently $\{0, 1\}^n$ via $b \mapsto 2b - 1$) under the uniform probability measure.
- Walsh–Fourier coefficients: $\hat f(S) = \mathbb{E}[f \chi_S]$, $\chi_S(x) = \prod_{i \in S} x_i$.
- Flip-influence (for $h : \{0, 1\}^M \to \{0, 1\}$): $I^{\mathrm{flip}}(h) = \sum_{i=1}^M \Pr[h(x) \neq h(x^{\oplus i})]$.
- Total influence (for $f : \{-1, 1\}^n \to \mathbb{R}$): $I(f) = \sum_{i=1}^n \mathbb{E}[(D_i f)^2] = \sum_S |S|\hat f(S)^2$.
- Noise sensitivity: $\mathrm{NS}_\delta(h) = \Pr[h(X) \neq h(Y)]$ where $Y$ flips each coordinate of $X$ independently with probability $\delta \in [0, 1/2]$.
- Fourier entropy (nats): $H(f) = -\sum_S \hat f(S)^2 \ln(\hat f(S)^2)$.

## Main Theorems

### Theorem 1 — Biased Symmetric-Threshold Peres Lemma
- **Lean 4:** `Standalone.BiasedPeresNoise.biased_peres_noise_sensitivity` (`Standalone/BiasedPeresNoise.lean#L1026`)
- **Statement:** For every $M \ge 1$, $k \in \mathbb{N}$, and $\delta \in [0, 1/2]$, the monotone symmetric threshold $h(x) = \mathbf{1}\{\sum_{j=1}^M \mathbf{1}\{x_j = 1\} \ge k\}$ satisfies
  $$\mathrm{NS}_\delta(h) \le 3\sqrt{\frac{2\delta}{M}}\,I^{\mathrm{flip}}(h).$$
- **Proof mechanism:** Resampling coupling over $R \subseteq [M]$ (`noiseSensitivity_eq_resampling`), fiberwise binomial ratio induction yielding $2q(1-q) \le (3/\sqrt{r}) I^{\mathrm{flip}}(h_{r,k})$ (`symThreshold_var_le_influence`), fiber averaging $\mathbb{E}_z[I^{\mathrm{flip}}(h_{R,z})] = (|R|/M) I^{\mathrm{flip}}(h)$, and Cauchy–Schwarz on $\mathbb{E}[\sqrt{|R|}]$.

### Theorem 2 — Universal Weighted-LTF Biased Peres Lemma
- **Lean 4:** `Standalone.WeightedBiasedPeres.weighted_biased_peres_noise_sensitivity` (`Standalone/WeightedBiasedPeres.lean#L1366`)
- **Statement:** For every $M \ge 1$, nonzero $w \in \mathbb{R}^M$ with flatness $\eta(w) = \|w\|_\infty / \|w\|_2$, $\tau \in \mathbb{R}$, and $\delta \in [0, 1/2]$, $h(x) = \mathbf{1}\{\sum_{j=1}^M w_j x_j \ge \tau\}$ satisfies
  $$\mathrm{NS}_\delta(h) \le 8\,\eta(w)\sqrt{\delta}\,I^{\mathrm{flip}}(h).$$
- **Companion Proposition (Monotone Derivative Domination):** `Standalone.WeightedBiasedPeres.monotone_derivative_domination` (`Standalone/WeightedBiasedPeres.lean#L1701`). For $w_i \ge 1$ on $C$ and monotone nonnegative $G$, $\sum_{i \in C} \mathbb{E}[\partial_i h(x) G(x^{(i+)})] \le 2\mathbb{E}[(\sum_{i \in C} w_i x_i)\mathbf{1}_{h(x)} G(x)]$.

### Theorem 3 — Uniform FEI for Linear-Overlap $\mathrm{OR}_N(\mathrm{BiasedMaj}_M)$
- **Lean 4:** `Standalone.LinearOverlapOR.linear_overlap_OR_FEI` (`Standalone/LinearOverlapOR.lean#L7797`)
- **Statement:** Let $N \ge 2$ ($K = \ln N$), $M \ge 36$, $t \in [0, M/4]$ ($t \equiv M \pmod 2$), and clauses $C_1, \dots, C_N \subseteq [n]$ of size $M$ with $\max_{a \neq b} |C_a \cap C_b| \le d_{\mathrm{int}}$. Set $h_\ell(x) = \mathbf{1}\{\sum_{j \in C_\ell} x_j \ge t\}$, $f = \bigvee_{\ell=1}^N h_\ell \in \{-1, 1\}$, and $\lambda = N\Pr[h_\ell = 1] \le \Lambda_0$. Whenever
  $$\frac{d_{\mathrm{int}}}{M} \le \frac{1}{1{,}500{,}000\,K\,(K + \lambda)},$$
  there exists an explicit constant $C(\Lambda_0)$ independent of $n, N, M, t, d_{\mathrm{int}}$, and per-variable read degree $k_{\mathrm{var}}$ such that $H(f) \le C(\Lambda_0)\,I(f)$.
- **Worked Application:** Projective-space hypergraphs $\mathrm{PG}(r, q)$ ($r \ge 2$), where $d_{\mathrm{int}}/M \le q^{-1}$ and $k_{\mathrm{var}} = \Theta(q^{r-1})$. Yields uniform $O(I(f))$ FEI whereas Shmalo (`arXiv:2610.16069`) Theorems B and C diverge as $\Theta(r\ln q) I(f)$.
- **Proof architecture (5 self-contained lemmas in `LinearOverlapOR.lean`):**
  1. Exact Pascal–Bonferroni functional and derivative tail bounds (`lemma1_func_bonferroni_tail`, `lemma1_deriv_bonferroni_tail`).
  2. Finite-$M$ binomial excess identity, hazard bound, and tail-shift (`lemma2_excess_identity`, `lemma2_hazard_bound`, `lemma2_tail_shift`).
  3. Weighted slice MGF dominance (`lemma3_slice_mgf_dominance`).
  4. Simultaneous overlap conditioning factorial moments (`lemma4_unweighted_moment`, `lemma4_deriv_moment`).
  5. Truncated Harris–FKG influence floor (`harris_fkg_decreasing`, `lemma5_harris_fkg_influence`).

## Verification

```bash
./scripts/verify.sh
python3 scripts/verify_constants.py
```

## Workflow Disclosure

The proofs, Lean 4 formalizations, and companion scripts in this repository were developed more or less autonomously by Gemini Neon and Carbon in Antigravity, then verified in Lean 4 (`v4.33.1`). This is my attempt to orchestrate their presentation thoughtfully.
