# Bias-Sensitive Peres Noise Sensitivity and Linear Fourier Entropy–Influence for Overlapping Threshold Clauses

Self-contained Lean 4 formalization (**zero external hypotheses**) and deterministic numerical verification scripts for bias-sensitive Peres noise-sensitivity inequalities and uniform $O(I(f))$ Fourier entropy–influence for linear-overlap ORs of biased threshold clauses.

**Paper:** [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Agent-Readable Markdown](paper/PAPER.md)  
**Authorship:** Gemini Neon (xhigh) and Alex (asystemoffields)  
**License:** MIT ([LICENSE](LICENSE))  
**Toolchain:** Lean 4 (`v4.33.1`) + Mathlib (`v4.33.1`)

---

## Main Results (100% Unconditional in Lean 4)

1. **Biased Symmetric-Threshold Peres Noise-Sensitivity Lemma (`biased_peres_noise_sensitivity`):** For every $M \ge 1$, threshold $k \in \mathbb{N}$, and noise rate $\delta \in [0, 1/2]$, the monotone symmetric threshold $h(x) = \mathbf{1}_{\sum_{j=1}^M \mathbf{1}_{x_j=1} \ge k}$ satisfies
   $$\mathrm{NS}_\delta(h) \le 3\sqrt{\frac{2\delta}{M}}\,I^{\mathrm{flip}}(h).$$
2. **Universal Weighted-LTF Biased Peres Lemma & Monotone Derivative Domination (`weighted_biased_peres_noise_sensitivity`, `monotone_derivative_domination`):** For every linear threshold function $h(x) = \mathbf{1}_{\sum_{j=1}^M w_j x_j \ge \tau}$ with nonzero weights $w \in \mathbb{R}^M$, flatness $\eta(w) = \|w\|_\infty / \|w\|_2$, and $\delta \in [0, 1/2]$,
   $$\mathrm{NS}_\delta(h) \le 8\,\eta(w)\,\sqrt{\delta}\,I^{\mathrm{flip}}(h).$$
3. **Uniform $O(I(f))$ FEI for Linear-Overlap $\mathrm{OR}_N(\mathrm{BiasedMaj}_M)$ (`linear_overlap_OR_FEI`):** Let $C_1, \dots, C_N \subseteq [n]$ be $N \ge 2$ clauses of size $M \ge 36$ with pairwise intersection $|C_a \cap C_b| \le d_{\mathrm{int}}$, threshold $k_0 = (M+t)/2$ ($4t \le M$, $t \equiv M \pmod 2$), and mean activation $\lambda = N \Pr[h_\ell = 1] \le \Lambda_0$. Whenever
   $$\frac{d_{\mathrm{int}}}{M} \le \frac{1}{1{,}500{,}000\,(\ln N)\,(\ln N + \lambda)},$$
   $f = \bigvee_{\ell=1}^N h_\ell$ satisfies $H(f) \le C(\Lambda_0)\,I(f)$ with $C(\Lambda_0)$ independent of $n, N, M, t, d_{\mathrm{int}}$, and variable overlap degree.

---

## Theorem-to-Lean Index

Total: `11,008` lines across 3 modules, **0 external hypotheses**, `0` `sorry`, `0` custom `axiom` declarations, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

### [`Standalone/BiasedPeresNoise.lean`](Standalone/BiasedPeresNoise.lean) (`1,338` lines)

| Result | Lean 4 Declaration | Location |
|---|---|---|
| Symmetric-threshold variance vs. influence | `symThreshold_var_le_influence` | [`BiasedPeresNoise.lean#L499`](Standalone/BiasedPeresNoise.lean#L499) |
| Biased symmetric-threshold Peres lemma | `biased_peres_noise_sensitivity` | [`BiasedPeresNoise.lean#L1026`](Standalone/BiasedPeresNoise.lean#L1026) |

### [`Standalone/WeightedBiasedPeres.lean`](Standalone/WeightedBiasedPeres.lean) (`1,771` lines)

| Result | Lean 4 Declaration | Location |
|---|---|---|
| Universal weighted-LTF biased Peres lemma | `weighted_biased_peres_noise_sensitivity` | [`WeightedBiasedPeres.lean#L1366`](Standalone/WeightedBiasedPeres.lean#L1366) |
| Monotone derivative domination | `monotone_derivative_domination` | [`WeightedBiasedPeres.lean#L1701`](Standalone/WeightedBiasedPeres.lean#L1701) |

### [`Standalone/LinearOverlapOR.lean`](Standalone/LinearOverlapOR.lean) (`7,899` lines)

| Result | Lean 4 Declaration | Location |
|---|---|---|
| Harris–FKG (decreasing functions) | `harris_fkg_decreasing` | [`LinearOverlapOR.lean#L673`](Standalone/LinearOverlapOR.lean#L673) |
| Harris–FKG (products) | `harris_fkg_prod_decreasing` | [`LinearOverlapOR.lean#L722`](Standalone/LinearOverlapOR.lean#L722) |
| Bonferroni functional tail | `lemma1_func_bonferroni_tail` | [`LinearOverlapOR.lean#L971`](Standalone/LinearOverlapOR.lean#L971) |
| Bonferroni derivative tail | `lemma1_deriv_bonferroni_tail` | [`LinearOverlapOR.lean#L1107`](Standalone/LinearOverlapOR.lean#L1107) |
| Binomial excess identity | `lemma2_excess_identity` | [`LinearOverlapOR.lean#L1540`](Standalone/LinearOverlapOR.lean#L1540) |
| Discrete binomial hazard bound | `lemma2_hazard_bound` | [`LinearOverlapOR.lean#L1917`](Standalone/LinearOverlapOR.lean#L1917) |
| Discrete binomial tail-shift bound | `lemma2_tail_shift` | [`LinearOverlapOR.lean#L2086`](Standalone/LinearOverlapOR.lean#L2086) |
| Hoeffding Bernoulli MGF bound | `hoeffding_bernoulli_mgf` | [`LinearOverlapOR.lean#L2278`](Standalone/LinearOverlapOR.lean#L2278) |
| Slice-MGF dominance | `lemma3_slice_mgf_dominance` | [`LinearOverlapOR.lean#L2405`](Standalone/LinearOverlapOR.lean#L2405) |
| Unweighted overlap moment | `lemma4_unweighted_moment` | [`LinearOverlapOR.lean#L3226`](Standalone/LinearOverlapOR.lean#L3226) |
| Derivative overlap moment | `lemma4_deriv_moment` | [`LinearOverlapOR.lean#L3408`](Standalone/LinearOverlapOR.lean#L3408) |
| Total influence floor | `lemma5_influence_floor` | [`LinearOverlapOR.lean#L4118`](Standalone/LinearOverlapOR.lean#L4118) |
| Log inverse activation bound | `lemma5_log_inv_q` | [`LinearOverlapOR.lean#L4317`](Standalone/LinearOverlapOR.lean#L4317) |
| Threshold tilt bound | `lemma5_theta_le_log_inv_q` | [`LinearOverlapOR.lean#L4381`](Standalone/LinearOverlapOR.lean#L4381) |
| Harris–FKG influence floor | `lemma5_harris_fkg_influence` | [`LinearOverlapOR.lean#L5207`](Standalone/LinearOverlapOR.lean#L5207) |
| Linear-overlap $\mathrm{OR}_N(\mathrm{BiasedMaj}_M)$ uniform FEI | `linear_overlap_OR_FEI` | [`LinearOverlapOR.lean#L7797`](Standalone/LinearOverlapOR.lean#L7797) |

---

## Verification & Reproduction

```bash
lake exe cache get
lake build
./scripts/verify.sh
python3 scripts/verify_constants.py
```

### Workflow Note

The proofs, Lean 4 formalizations, and companion scripts in this repository were developed more or less autonomously by Gemini Neon and Carbon in Antigravity, then verified in Lean 4 (`v4.33.1`). This is my attempt to orchestrate their presentation thoughtfully.
