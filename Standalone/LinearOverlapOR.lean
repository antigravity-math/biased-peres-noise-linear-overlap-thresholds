import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic
import Standalone.BiasedPeresNoise

/-!
# Pure `O(I(f))` Fourier Entropy–Influence for Linear-Overlap `OR_N(BiasedMaj_M)`

This file gives a 100% self-contained Lean 4 formalization (zero external hypotheses, zero CLT,
zero Stirling, standard axioms `[propext, Classical.choice, Quot.sound]` only, importing our
verified `Standalone.BiasedPeresNoise`) of **Linear-Overlap
`OR_N(BiasedMaj_M)` FEI** (improving upon disjoint/sparse-overlap bounds
all the way to **linear pairwise overlap** `d_int ≤ M / (1.5e6 * K * (K + λ))` with completely
unrestricted per-variable clause read `k_var`, closing 2-transitive `PG(r, q)-BiasedMaj` for all
`r ≥ 2` and beating Shmalo `arXiv:2610.16069` Thm C's `O(log k_var) I(f)` down to pure `O_λ(I(f))`).

## 5-Lemma Self-Contained Finite-`M` Proof Architecture
1. **Lemma 1 (`lemma1_func_bonferroni_tail`, `lemma1_deriv_bonferroni_tail`):**
   Exact Pascal–Bonferroni telescoping `E_m = (-1)^{m+1} 1_{N ≥ 1} C(N - 1, m)` + zero-`k_var`
   derivative bound `(∂_i E_m)^2 ≤ 2 m ∑_{ℓ : i ∈ C_ℓ} ∂_i h_ℓ C(N_{-ℓ}(x^{i+}), m)^2`.
2. **Lemma 2 (`lemma2_excess_identity`, `lemma2_hazard_bound`, `lemma2_tail_shift`):**
   Exact binomial excess identity `(M_r - k + 1) p(k - 1) = ∑_{j=k}^{M_r} (2j - M_r) p(j)`,
   Chebyshev-monotone hazard bound `R(k) < 4 (a + √M_r) / M_r`, and log-concave finite-`M`
   tail shift `Pr(S_{M_r} ≥ t - y) ≤ 2 q exp(4 (t + √M) / M * y_+)`.
3. **Lemma 3 (`hoeffding_bernoulli_mgf`, `lemma3_slice_mgf_dominance`):**
   3-line elementary symmetric polynomial expansion on the slice `Σ_{m, k}` + Hoeffding's lemma
   giving `E_{z ~ Σ_{m,k}}[exp(∑ α_j z_j)] ≤ exp(μ ∑ α_j + (1/2) ∑ α_j^2)`.
4. **Lemma 4 (`lemma4_unweighted_moment`, `lemma4_deriv_moment`):**
   Simultaneous overlap revelation `Ω = (C_ℓ \ {i}) ∪ ⋃_{a < c} (C_{b_a} ∩ C_{b_c})` giving
   exact factorial moment bounds with `exp(O(s^2 Θ ρ))` correlation factor.
5. **Lemma 5 (`lemma5_influence_floor`, `lemma5_log_inv_q`, `lemma5_theta_le_log_inv_q`,
   `lemma5_harris_fkg_influence`):**
   Exact influence floor `I_flip(h_ℓ) ≥ (1/4)(t + √M) q`, coin-splitting `log(1/q) ≤ 2(t + √M)`,
   Chernoff `Θ ≤ 4 log(1/q) + 2`, and Paley–Zygmund truncated Harris FKG lower bound
   `I(f) ≥ (1/2) exp(-940 λ - 24) ∑_ℓ I_flip(h_ℓ)`.
6. **Main Theorem (`linear_overlap_OR_FEI`):**
   Clause-union Gibbs subprobability + `Standalone.BiasedPeresNoise.biased_peres_noise_sensitivity`
   + Regimes 1 & 2 assembly proving `H(f) ≤ C(Λ₀) * I(f)` uniformly in `N, M, n, t, d_int, k_var`.
-/

namespace Standalone.LinearOverlapOR

open scoped BigOperators
open Finset

/-! ### Part 0: Boolean Hypercube Fourier Analysis & Harris FKG -/

/-- The `n`-dimensional Boolean hypercube `Fin n → Bool`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- Walsh–Fourier character `χ_S(x) = ∏_{i ∈ S} (-1)^{x_i}`. -/
def chi {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i ∈ S, if x i then (-1 : ℝ) else 1

/-- Uniform expectation on `Cube n`. -/
noncomputable def expectation {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ x : Cube n, f x

/-- Fourier coefficient `f̂(S) = E_x[f(x) χ_S(x)]`. -/
noncomputable def fourierCoeff {n : ℕ} (f : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  expectation (fun x => f x * chi S x)

/-- Flip coordinate `i` of `x : Cube n`. -/
def flipCoord {n : ℕ} (x : Cube n) (i : Fin n) : Cube n :=
  Function.update x i (!x i)

/-- Coordinate derivative `D_i f(x) = (f(x^{i:=true}) - f(x^{i:=false})) / 2`. -/
noncomputable def coordDeriv {n : ℕ} (i : Fin n) (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  (f (Function.update x i true) - f (Function.update x i false)) / 2

/-- Coordinate flip-influence `I_i(F) = Pr_x[F(x) ≠ F(x^{⊕i})]`. -/
noncomputable def coordFlipInfl {n : ℕ} (F : Cube n → Bool) (i : Fin n) : ℝ :=
  expectation (fun x => if F x ≠ F (flipCoord x i) then (1 : ℝ) else 0)

/-- Total flip-influence `I_flip(F) = ∑_i I_i(F)`. -/
noncomputable def totalFlipInfl {n : ℕ} (F : Cube n → Bool) : ℝ :=
  ∑ i : Fin n, coordFlipInfl F i

/-- Spectral total influence `I(f) = ∑_S |S| f̂(S)^2`. -/
noncomputable def totalInfluence {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff f S) ^ 2

/-- Fourier entropy `H(f) = ∑_S f̂(S)^2 log(1 / f̂(S)^2)` (in nats). -/
noncomputable def fourierEntropy {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 * Real.log (1 / (fourierCoeff f S) ^ 2)

/-- Boolean `±1` encoding `pmOfBool F x = if F x then 1 else -1`. -/
def pmOfBool {n : ℕ} (F : Cube n → Bool) (x : Cube n) : ℝ :=
  if F x then 1 else -1

/-- Indicator `0/1` encoding `indOfBool F x = if F x then 1 else 0`. -/
def indOfBool {n : ℕ} (F : Cube n → Bool) (x : Cube n) : ℝ :=
  if F x then 1 else 0

/-- Noise sensitivity `NS_δ(F) = Pr_{X ~ Unif, Y ~ N_{1-2δ}(X)}[F X ≠ F Y]`. -/
noncomputable def noiseSensitivity {n : ℕ} (δ : ℝ) (F : Cube n → Bool) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ *
    ∑ x : Cube n, ∑ y : Cube n,
      (∏ j : Fin n, if y j = x j then (1 - δ) else δ) *
        (if F x ≠ F y then (1 : ℝ) else 0)

/-- Clause Hamming weight `|x_C|_+ = #{i ∈ C : x i = true}`. -/
def clauseWeight {n : ℕ} (C : Finset (Fin n)) (x : Cube n) : ℕ :=
  (C.filter (fun i => x i = true)).card

/-- Clause signed sum `S_C(x) = ∑_{i ∈ C} (if x i then 1 else -1)`. -/
def clauseSignedSum {n : ℕ} (C : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∑ i ∈ C, if x i then (1 : ℝ) else -1

/-- Monotone symmetric threshold clause `h_{C, k}(x) = decide (k ≤ |x_C|_+)`. -/
def clauseGate {n : ℕ} (C : Finset (Fin n)) (k : ℕ) (x : Cube n) : Bool :=
  decide (k ≤ clauseWeight C x)

/-- Disjunction `OR_N(h_1, ..., h_N)` of `N` threshold clauses with common threshold `k0`. -/
def orClauses {n N : ℕ} (C : Fin N → Finset (Fin n)) (k0 : ℕ) (x : Cube n) : Bool :=
  decide (∃ ℓ : Fin N, clauseGate (C ℓ) k0 x = true)

/-- Predicate: `S ⊆ Fin n` is covered by the union of at most `m` clauses from `C`. -/
def CoveredBy {n N : ℕ} (C : Fin N → Finset (Fin n)) (m : ℕ) (S : Finset (Fin n)) : Prop :=
  ∃ J : Finset (Fin N), J.card ≤ m ∧ S ⊆ J.biUnion C

/-- Binomial point mass `p_M(j) = C(M, j) 2^{-M}`. -/
noncomputable def binomProb (M j : ℕ) : ℝ :=
  ((2 : ℝ) ^ M)⁻¹ * (Nat.choose M j : ℝ)

/-- Binomial upper-tail probability `T_M(k) = ∑_{j=k}^M p_M(j)`. -/
noncomputable def binomTailProb (M k : ℕ) : ℝ :=
  ((2 : ℝ) ^ M)⁻¹ * ∑ j ∈ Finset.Icc k M, (Nat.choose M j : ℝ)

private lemma flipCoord_flipCoord {n : ℕ} (x : Cube n) (i : Fin n) :
    flipCoord (flipCoord x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [flipCoord]
  · simp [flipCoord, Function.update, h]

private def flipCoord_equiv {n : ℕ} (i : Fin n) : Cube n ≃ Cube n :=
  { toFun := fun x => flipCoord x i
    invFun := fun x => flipCoord x i
    left_inv := fun x => flipCoord_flipCoord x i
    right_inv := fun x => flipCoord_flipCoord x i }

private lemma nat_add_one_mul_choose (n k : ℕ) :
    (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) := by
  have h := Nat.add_one_mul_choose_eq n k
  linarith

private lemma card_cube (n : ℕ) : Fintype.card (Cube n) = 2 ^ n := by
  simp [Cube]

private lemma expectation_const {n : ℕ} (c : ℝ) : expectation (n := n) (fun _ => c) = c := by
  unfold expectation
  rw [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
  push_cast
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2]

private lemma expectation_add {n : ℕ} (f g : Cube n → ℝ) :
    expectation (fun x => f x + g x) = expectation f + expectation g := by
  unfold expectation; rw [Finset.sum_add_distrib, mul_add]

private lemma expectation_sub {n : ℕ} (f g : Cube n → ℝ) :
    expectation (fun x => f x - g x) = expectation f - expectation g := by
  unfold expectation; rw [Finset.sum_sub_distrib, mul_sub]

private lemma expectation_const_mul {n : ℕ} (c : ℝ) (f : Cube n → ℝ) :
    expectation (fun x => c * f x) = c * expectation f := by
  unfold expectation; rw [← Finset.mul_sum]; ring

private lemma expectation_nonneg {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ expectation f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hf x)

private lemma expectation_mono {n : ℕ} {f g : Cube n → ℝ} (hfg : ∀ x, f x ≤ g x) :
    expectation f ≤ expectation g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hfg x) (by positivity)

private lemma expectation_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Cube n → ℝ) :
    expectation (fun x => ∑ a ∈ s, f a x) = ∑ a ∈ s, expectation (f a) := by
  unfold expectation; rw [Finset.sum_comm, Finset.mul_sum]

private lemma expectation_split_subset {n : ℕ} (U : Finset (Fin n)) (g : Cube n → ℝ) :
    expectation g =
      ((2 : ℝ) ^ U.card)⁻¹ * ∑ u : ({i : Fin n // i ∈ U} → Bool),
        ((2 : ℝ) ^ Uᶜ.card)⁻¹ * ∑ v : ({i : Fin n // i ∉ U} → Bool),
          g (fun i => if hi : i ∈ U then u ⟨i, hi⟩ else v ⟨i, hi⟩) := by
  let eqv : Cube n ≃ ({i : Fin n // i ∈ U} → Bool) × ({i : Fin n // i ∉ U} → Bool) :=
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun p i => if hi : i ∈ U then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
      left_inv := fun x => by funext i; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨u, v⟩ => by
        refine Prod.ext (funext fun i => by simp [i.2]) (funext fun i => by simp [i.2]) }
  unfold expectation
  rw [Fintype.sum_equiv eqv _ (fun p => g (fun i => if hi : i ∈ U then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩))
    (fun x => by dsimp only [eqv]; congr 1; funext i; split_ifs <;> rfl)]
  rw [Fintype.sum_prod_type]
  have hUle : U.card ≤ n := by simpa using Finset.card_le_univ U
  have hcard : U.card + Uᶜ.card = n := by rw [Finset.card_compl, Fintype.card_fin]; omega
  have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ U.card * (2 : ℝ) ^ Uᶜ.card := by rw [← pow_add, hcard]
  rw [h2n, mul_inv, mul_assoc]
  congr 1
  rw [Finset.mul_sum]

private lemma chi_mul {n : ℕ} (S T : Finset (Fin n)) (x : Cube n) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  unfold chi
  have h1 : ∀ U : Finset (Fin n),
      ∏ i ∈ U, (if x i then (-1 : ℝ) else 1) =
        ∏ i : Fin n, if i ∈ U then (if x i then (-1 : ℝ) else 1) else 1 := fun U => by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ U)]
    have hflt : Finset.univ.filter (fun i : Fin n => i ∈ U) = U := by ext i; simp
    have hrest : ∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ U),
        (if i ∈ U then (if x i then (-1 : ℝ) else 1) else 1) = 1 :=
      Finset.prod_eq_one fun i hi => by rw [if_neg (Finset.mem_filter.mp hi).2]
    rw [hflt, hrest, mul_one]
    exact Finset.prod_congr rfl fun i hi => (if_pos hi).symm
  rw [h1 S, h1 T, h1 (symmDiff S T), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp [Finset.mem_symmDiff, hS, hT]
  cases x i <;> norm_num

private lemma sum_chi_eq {n : ℕ} (S : Finset (Fin n)) :
    ∑ x : Cube n, chi S x = if S = ∅ then (2 : ℝ) ^ n else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp only [↓reduceIte, chi, Finset.prod_empty, Finset.sum_const, Finset.card_univ, card_cube,
      nsmul_eq_mul, mul_one]
    push_cast; rfl
  · rw [if_neg hS]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hflip : ∀ x : Cube n, chi S (flipCoord x i) = -chi S x := by
      intro x; unfold chi
      rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hi]
      have hrest :
          ∏ j ∈ S.erase i, (if flipCoord x i j then (-1 : ℝ) else 1) =
            ∏ j ∈ S.erase i, (if x j then (-1 : ℝ) else 1) :=
        Finset.prod_congr rfl fun j hj => by
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [flipCoord, Function.update, hne]
      rw [hrest]
      have hhead : (if flipCoord x i i then (-1 : ℝ) else 1) = -(if x i then (-1 : ℝ) else 1) := by
        simp only [flipCoord, Function.update_self]; cases x i <;> norm_num
      rw [hhead]; ring
    have hbij : ∑ x : Cube n, chi S (flipCoord x i) = ∑ x : Cube n, chi S x :=
      Fintype.sum_equiv (flipCoord_equiv i) _ _ fun _ => rfl
    have hneg : ∑ x : Cube n, chi S (flipCoord x i) = -∑ x : Cube n, chi S x := by
      simp_rw [hflip, Finset.sum_neg_distrib]
    linarith

private lemma expectation_chi {n : ℕ} (S : Finset (Fin n)) :
    expectation (chi S) = if S = ∅ then 1 else 0 := by
  unfold expectation; rw [sum_chi_eq]
  split_ifs
  · have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2]
  · ring

private lemma chi_orthogonality {n : ℕ} (S T : Finset (Fin n)) :
    expectation (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  have h : (fun x => chi S x * chi T x) = chi (symmDiff S T) := funext (chi_mul S T)
  simp only [h, expectation_chi, Finset.symmDiff_eq_empty]

private lemma fourier_inversion {n : ℕ} (f : Cube n → ℝ) (x : Cube n) :
    f x = ∑ S : Finset (Fin n), fourierCoeff f S * chi S x := by
  unfold fourierCoeff expectation
  have h1 :
      ∑ S : Finset (Fin n), (((2 : ℝ) ^ n)⁻¹ * ∑ y : Cube n, f y * chi S y) * chi S x =
      ((2 : ℝ) ^ n)⁻¹ * ∑ y : Cube n, f y * ∑ S : Finset (Fin n), chi S y * chi S x := by
    conv_lhs => arg 2; ext S; rw [mul_assoc, Finset.sum_mul]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by ring
  rw [h1]
  have hsum_S : ∀ y : Cube n, ∑ S : Finset (Fin n), chi S y * chi S x =
      if y = x then (2 : ℝ) ^ n else 0 := by
    intro y
    have hprod :
        ∑ S : Finset (Fin n), chi S y * chi S x =
        ∏ i : Fin n, ((if y i then (-1 : ℝ) else 1) * (if x i then (-1 : ℝ) else 1) + 1) := by
      rw [Fintype.prod_add (f := fun i : Fin n => (if y i then (-1 : ℝ) else 1) * (if x i then (-1 : ℝ) else 1))
        (g := fun _ : Fin n => (1 : ℝ))]
      refine Finset.sum_congr rfl fun S _ => ?_
      unfold chi
      rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib]
    rw [hprod]
    by_cases hyx : y = x
    · subst hyx; rw [if_pos rfl]
      have hterm : ∀ i : Fin n,
          (if y i then (-1 : ℝ) else 1) * (if y i then (-1 : ℝ) else 1) + 1 = 2 := by
        intro i; cases y i <;> norm_num
      simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rw [if_neg hyx]
      have hne : ∃ i : Fin n, y i ≠ x i := by
        by_contra hall; push Not at hall; exact hyx (funext hall)
      rcases hne with ⟨i, hi⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      cases hyi : y i <;> cases hxi : x i <;> simp_all
  simp_rw [hsum_S]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2]

private lemma parseval {n : ℕ} (f : Cube n → ℝ) :
    expectation (fun x => (f x) ^ 2) = ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 := by
  have hsq : ∀ x : Cube n, (f x) ^ 2 =
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        fourierCoeff f S * fourierCoeff f T * (chi S x * chi T x) := by
    intro x
    conv_lhs => rw [fourier_inversion f x, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => by ring
  simp_rw [hsq]
  rw [expectation_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [expectation_sum]
  have hinner : ∀ T : Finset (Fin n),
      expectation (fun x => fourierCoeff f S * fourierCoeff f T * (chi S x * chi T x)) =
        if S = T then (fourierCoeff f S) ^ 2 else 0 := by
    intro T; rw [expectation_const_mul, chi_orthogonality]
    split_ifs with h
    · subst h; ring
    · ring
  simp_rw [hinner]; simp

private lemma fourierCoeff_eq_zero_of_indep {n : ℕ} {f : Cube n → ℝ} {U : Finset (Fin n)}
    (hindep : ∀ x y : Cube n, (∀ j ∈ U, x j = y j) → f x = f y)
    {S : Finset (Fin n)} (hnot : ¬ S ⊆ U) :
    fourierCoeff f S = 0 := by
  obtain ⟨i, hiS, hiU⟩ := Finset.not_subset.mp hnot
  unfold fourierCoeff expectation
  have hflip_f : ∀ x : Cube n, f (flipCoord x i) = f x := fun x =>
    hindep _ _ fun j hj => by
      have hne : j ≠ i := fun h => hiU (h ▸ hj)
      simp [flipCoord, Function.update, hne]
  have hflip_chi : ∀ x : Cube n, chi S (flipCoord x i) = -chi S x := by
    intro x; unfold chi
    rw [← Finset.mul_prod_erase _ _ hiS, ← Finset.mul_prod_erase _ _ hiS]
    have hrest :
        ∏ j ∈ S.erase i, (if flipCoord x i j then (-1 : ℝ) else 1) =
          ∏ j ∈ S.erase i, (if x j then (-1 : ℝ) else 1) :=
      Finset.prod_congr rfl fun j hj => by
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [flipCoord, Function.update, hne]
    rw [hrest]
    have hhead : (if flipCoord x i i then (-1 : ℝ) else 1) = -(if x i then (-1 : ℝ) else 1) := by
      simp only [flipCoord, Function.update_self]; cases x i <;> norm_num
    rw [hhead]; ring
  have hbij : ∑ x : Cube n, f (flipCoord x i) * chi S (flipCoord x i) =
      ∑ x : Cube n, f x * chi S x :=
    Fintype.sum_equiv (flipCoord_equiv i) _ _ fun _ => rfl
  have hneg : ∑ x : Cube n, f (flipCoord x i) * chi S (flipCoord x i) =
      -∑ x : Cube n, f x * chi S x := by
    simp_rw [hflip_f, hflip_chi, mul_neg, Finset.sum_neg_distrib]
  have hzero : ∑ x : Cube n, f x * chi S x = 0 := by linarith
  rw [hzero, mul_zero]

private lemma fourierCoeff_coordDeriv {n : ℕ} (i : Fin n) (f : Cube n → ℝ) (T : Finset (Fin n)) :
    fourierCoeff (coordDeriv i f) T = if i ∈ T then 0 else -fourierCoeff f (insert i T) := by
  by_cases hi : i ∈ T
  · rw [if_pos hi]
    refine fourierCoeff_eq_zero_of_indep (U := Finset.univ.erase i) ?_ ?_
    · intro x y hxy; unfold coordDeriv
      have ht : Function.update x i true = Function.update y i true := by
        funext j; by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update, hj, hxy j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
      have hf : Function.update x i false = Function.update y i false := by
        funext j; by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update, hj, hxy j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
      rw [ht, hf]
    · intro hsub; exact (Finset.mem_erase.mp (hsub hi)).1 rfl
  · rw [if_neg hi]
    unfold fourierCoeff coordDeriv expectation
    have hsplit : ∀ g : Cube n → ℝ,
        ∑ x : Cube n, g x =
          ∑ x ∈ Finset.univ.filter (fun x : Cube n => x i = true), g x +
          ∑ x ∈ Finset.univ.filter (fun x : Cube n => x i = false), g x := by
      intro g
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Cube n => x i = true)]
      congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl; ext x; simp
    have hchi_upd : ∀ (x : Cube n) (b : Bool), chi T (Function.update x i b) = chi T x := by
      intro x b; unfold chi
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      simp [Function.update, hne]
    have hbij_tf :
        ∑ x ∈ Finset.univ.filter (fun x : Cube n => x i = true),
          f (Function.update x i false) * chi T x =
        ∑ x ∈ Finset.univ.filter (fun x : Cube n => x i = false),
          f x * chi T x := by
      refine Finset.sum_bij (fun x _ => flipCoord x i) ?_ ?_ ?_ ?_
      · intro x hx; rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, by simp [flipCoord, hx.2]⟩
      · intro x₁ _ x₂ _ h; exact (flipCoord_equiv i).injective h
      · intro y hy; rw [Finset.mem_filter] at hy
        exact ⟨flipCoord y i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [flipCoord, hy.2]⟩,
          flipCoord_flipCoord y i⟩
      · intro x hx; rw [Finset.mem_filter] at hx
        have hupd : flipCoord x i = Function.update x i false := by
          funext j; by_cases hj : j = i
          · subst hj; simp [flipCoord, hx.2]
          · simp [flipCoord, Function.update, hj]
        rw [hupd, hchi_upd]
    have hbij_ft :
        ∑ x ∈ Finset.univ.filter (fun x : Cube n => x i = false),
          f (Function.update x i true) * chi T x =
        ∑ x ∈ Finset.univ.filter (fun x : Cube n => x i = true),
          f x * chi T x := by
      refine Finset.sum_bij (fun x _ => flipCoord x i) ?_ ?_ ?_ ?_
      · intro x hx; rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, by simp [flipCoord, hx.2]⟩
      · intro x₁ _ x₂ _ h; exact (flipCoord_equiv i).injective h
      · intro y hy; rw [Finset.mem_filter] at hy
        exact ⟨flipCoord y i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [flipCoord, hy.2]⟩,
          flipCoord_flipCoord y i⟩
      · intro x hx; rw [Finset.mem_filter] at hx
        have hupd : flipCoord x i = Function.update x i true := by
          funext j; by_cases hj : j = i
          · subst hj; simp [flipCoord, hx.2]
          · simp [flipCoord, Function.update, hj]
        rw [hupd, hchi_upd]
    have hL :
        ∑ x : Cube n, (f (Function.update x i true) - f (Function.update x i false)) / 2 * chi T x =
        ∑ x ∈ Finset.univ.filter (fun x : Cube n => x i = true), f x * chi T x -
        ∑ x ∈ Finset.univ.filter (fun x : Cube n => x i = false), f x * chi T x := by
      rw [hsplit]
      have h1 :
          ∑ x ∈ Finset.univ.filter (fun x : Cube n => x i = true),
            (f (Function.update x i true) - f (Function.update x i false)) / 2 * chi T x =
          (1 / 2 : ℝ) * (∑ x ∈ Finset.univ.filter (fun x : Cube n => x i = true), f x * chi T x -
            ∑ x ∈ Finset.univ.filter (fun x : Cube n => x i = false), f x * chi T x) := by
        rw [← hbij_tf, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxi : x i = true := (Finset.mem_filter.mp hx).2
        have hupd : Function.update x i true = x := by
          funext j; by_cases hj : j = i
          · subst hj; simp [hxi]
          · simp [Function.update, hj]
        rw [hupd]; ring
      have h2 :
          ∑ x ∈ Finset.univ.filter (fun x : Cube n => x i = false),
            (f (Function.update x i true) - f (Function.update x i false)) / 2 * chi T x =
          (1 / 2 : ℝ) * (∑ x ∈ Finset.univ.filter (fun x : Cube n => x i = true), f x * chi T x -
            ∑ x ∈ Finset.univ.filter (fun x : Cube n => x i = false), f x * chi T x) := by
        rw [← hbij_ft, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxi : x i = false := (Finset.mem_filter.mp hx).2
        have hupd : Function.update x i false = x := by
          funext j; by_cases hj : j = i
          · subst hj; simp [hxi]
          · simp [Function.update, hj]
        rw [hupd]; ring
      rw [h1, h2]; ring
    have hR :
        ∑ x : Cube n, f x * chi (insert i T) x =
        -(∑ x ∈ Finset.univ.filter (fun x : Cube n => x i = true), f x * chi T x -
          ∑ x ∈ Finset.univ.filter (fun x : Cube n => x i = false), f x * chi T x) := by
      rw [hsplit]
      have hins : ∀ x : Cube n, chi (insert i T) x = (if x i then (-1 : ℝ) else 1) * chi T x :=
        fun x => Finset.prod_insert hi
      have ht :
          ∑ x ∈ Finset.univ.filter (fun x : Cube n => x i = true), f x * chi (insert i T) x =
          -∑ x ∈ Finset.univ.filter (fun x : Cube n => x i = true), f x * chi T x := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [hins, (Finset.mem_filter.mp hx).2]; simp
      have hf :
          ∑ x ∈ Finset.univ.filter (fun x : Cube n => x i = false), f x * chi (insert i T) x =
          ∑ x ∈ Finset.univ.filter (fun x : Cube n => x i = false), f x * chi T x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [hins, (Finset.mem_filter.mp hx).2]; simp
      rw [ht, hf]; ring
    rw [hL, hR]; ring

private lemma coordFlipInfl_eq_coordDeriv_sq {n : ℕ} (F : Cube n → Bool) (i : Fin n) :
    coordFlipInfl F i = expectation (fun x => (coordDeriv i (pmOfBool F) x) ^ 2) := by
  unfold coordFlipInfl coordDeriv pmOfBool
  congr 1; funext x
  cases hxi : x i
  · have hf : Function.update x i false = x := by
      funext j; by_cases hj : j = i
      · subst hj; simp [hxi]
      · simp [Function.update, hj]
    have ht : Function.update x i true = flipCoord x i := by
      funext j; by_cases hj : j = i
      · subst hj; simp [flipCoord, hxi]
      · simp [flipCoord, Function.update, hj]
    rw [hf, ht]; cases F x <;> cases F (flipCoord x i) <;> norm_num
  · have ht : Function.update x i true = x := by
      funext j; by_cases hj : j = i
      · subst hj; simp [hxi]
      · simp [Function.update, hj]
    have hf : Function.update x i false = flipCoord x i := by
      funext j; by_cases hj : j = i
      · subst hj; simp [flipCoord, hxi]
      · simp [flipCoord, Function.update, hj]
    rw [ht, hf]; cases F x <;> cases F (flipCoord x i) <;> norm_num

private lemma coordDeriv_sq_eq_fourier {n : ℕ} (f : Cube n → ℝ) (i : Fin n) :
    expectation (fun x => (coordDeriv i f x) ^ 2) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), (fourierCoeff f S) ^ 2 := by
  rw [parseval]
  simp_rw [fourierCoeff_coordDeriv]
  have h0 :
      ∑ T : Finset (Fin n), (if i ∈ T then (0 : ℝ) else -fourierCoeff f (insert i T)) ^ 2 =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T),
        (fourierCoeff f (insert i T)) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin n) => i ∈ T)]
    have h1 : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∈ T),
        (if i ∈ T then (0 : ℝ) else -fourierCoeff f (insert i T)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun T hT => by rw [if_pos (Finset.mem_filter.mp hT).2]; ring
    rw [h1, zero_add]
    refine Finset.sum_congr rfl fun T hT => by rw [if_neg (Finset.mem_filter.mp hT).2, neg_sq]
  rw [h0]
  refine Finset.sum_bij (fun T _ => insert i T) ?_ ?_ ?_ ?_
  · intro T _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    have := congrArg (fun S => S.erase i) heq
    rwa [Finset.erase_insert (Finset.mem_filter.mp hT₁).2,
      Finset.erase_insert (Finset.mem_filter.mp hT₂).2] at this
  · intro S hS
    exact ⟨S.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i S⟩,
      Finset.insert_erase (Finset.mem_filter.mp hS).2⟩
  · intro _ _; rfl

private lemma totalFlipInfl_eq_totalInfluence {n : ℕ} (F : Cube n → Bool) :
    totalFlipInfl F = totalInfluence (pmOfBool F) := by
  unfold totalFlipInfl totalInfluence
  simp_rw [coordFlipInfl_eq_coordDeriv_sq, coordDeriv_sq_eq_fourier]
  calc ∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
          (fourierCoeff (pmOfBool F) S) ^ 2
      = ∑ i : Fin n, ∑ S : Finset (Fin n),
          if i ∈ S then (fourierCoeff (pmOfBool F) S) ^ 2 else 0 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
    _ = ∑ S : Finset (Fin n), ∑ i : Fin n,
          if i ∈ S then (fourierCoeff (pmOfBool F) S) ^ 2 else 0 := Finset.sum_comm
    _ = ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff (pmOfBool F) S) ^ 2 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        have hflt : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
        rw [← Finset.sum_filter, hflt, Finset.sum_const, nsmul_eq_mul]

private lemma noiseSensitivity_eq_fourier {n : ℕ} {δ : ℝ} (F : Cube n → Bool) :
    noiseSensitivity δ F =
      (1 / 2 : ℝ) * ∑ S : Finset (Fin n), (1 - (1 - 2 * δ) ^ S.card) *
        (fourierCoeff (pmOfBool F) S) ^ 2 := by
  set f := pmOfBool F
  have hind : ∀ x y : Cube n,
      (if F x ≠ F y then (1 : ℝ) else 0) = (1 - f x * f y) / 2 := by
    intro x y; dsimp only [f, pmOfBool]; cases F x <;> cases F y <;> norm_num
  have hker_sum : ∀ x : Cube n,
      ∑ y : Cube n, (∏ j : Fin n, if y j = x j then (1 - δ) else δ) = 1 := by
    intro x
    rw [← Fintype.prod_sum (fun j b => if b = x j then (1 - δ) else δ)]
    refine Finset.prod_eq_one fun j _ => by cases x j <;> simp
  have hker_chi : ∀ (S : Finset (Fin n)) (x : Cube n),
      ∑ y : Cube n, (∏ j : Fin n, if y j = x j then (1 - δ) else δ) * chi S y =
        (1 - 2 * δ) ^ S.card * chi S x := by
    intro S x
    have hchi_full : ∀ y : Cube n,
        (∏ j : Fin n, if y j = x j then (1 - δ) else δ) * chi S y =
        ∏ j : Fin n, (if y j = x j then (1 - δ) else δ) *
          (if j ∈ S then (if y j then (-1 : ℝ) else 1) else 1) := by
      intro y
      have h1 : chi S y = ∏ j : Fin n, if j ∈ S then (if y j then (-1 : ℝ) else 1) else 1 := by
        unfold chi
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => j ∈ S)]
        have hflt : Finset.univ.filter (fun j : Fin n => j ∈ S) = S := by ext j; simp
        have hrest : ∏ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ S),
            (if j ∈ S then (if y j then (-1 : ℝ) else 1) else 1) = 1 :=
          Finset.prod_eq_one fun j hj => by rw [if_neg (Finset.mem_filter.mp hj).2]
        rw [hflt, hrest, mul_one]
        exact Finset.prod_congr rfl fun j hj => (if_pos hj).symm
      rw [h1, ← Finset.prod_mul_distrib]
    simp_rw [hchi_full]
    rw [← Fintype.prod_sum (fun j b =>
      (if b = x j then (1 - δ) else δ) * (if j ∈ S then (if b then (-1 : ℝ) else 1) else 1))]
    have hfac : ∀ j : Fin n,
        ∑ b : Bool, (if b = x j then (1 - δ) else δ) *
          (if j ∈ S then (if b then (-1 : ℝ) else 1) else 1) =
        if j ∈ S then (1 - 2 * δ) * (if x j then (-1 : ℝ) else 1) else 1 := by
      intro j; by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte, Fintype.sum_bool]; cases x j <;> (simp; ring)
      · simp only [hj, ↓reduceIte, Fintype.sum_bool]; cases x j <;> simp
    simp_rw [hfac]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => j ∈ S)]
    have hflt : Finset.univ.filter (fun j : Fin n => j ∈ S) = S := by ext j; simp
    have hrest : ∏ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ S),
        (if j ∈ S then (1 - 2 * δ) * (if x j then (-1 : ℝ) else 1) else 1) = 1 :=
      Finset.prod_eq_one fun j hj => by rw [if_neg (Finset.mem_filter.mp hj).2]
    rw [hflt, hrest, mul_one]
    have hS : ∏ j ∈ S, (if j ∈ S then (1 - 2 * δ) * (if x j then (-1 : ℝ) else 1) else 1) =
        ∏ j ∈ S, ((1 - 2 * δ) * (if x j then (-1 : ℝ) else 1)) :=
      Finset.prod_congr rfl fun j hj => if_pos hj
    rw [hS, Finset.prod_mul_distrib, Finset.prod_const]; rfl
  have hcorr :
      ((2 : ℝ) ^ n)⁻¹ *
        ∑ x : Cube n, ∑ y : Cube n,
          (∏ j : Fin n, if y j = x j then (1 - δ) else δ) * (f x * f y) =
      ∑ S : Finset (Fin n), (1 - 2 * δ) ^ S.card * (fourierCoeff f S) ^ 2 := by
    have hinner : ∀ x : Cube n,
        ∑ y : Cube n, (∏ j : Fin n, if y j = x j then (1 - δ) else δ) * (f x * f y) =
        ∑ S : Finset (Fin n), (1 - 2 * δ) ^ S.card * fourierCoeff f S * (f x * chi S x) := by
      intro x
      conv_lhs => arg 2; ext y; rw [fourier_inversion f y, Finset.mul_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hpull :
          ∑ y : Cube n, (∏ j : Fin n, if y j = x j then (1 - δ) else δ) *
            (f x * (fourierCoeff f S * chi S y)) =
          f x * fourierCoeff f S *
            ∑ y : Cube n, (∏ j : Fin n, if y j = x j then (1 - δ) else δ) * chi S y := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      rw [hpull, hker_chi]; ring
    simp_rw [hinner]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum]; unfold fourierCoeff expectation; ring
  have hpars1 : ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 = 1 := by
    rw [← parseval]
    have hsq1 : (fun x : Cube n => (f x) ^ 2) = fun _ => 1 := by
      funext x; dsimp only [f, pmOfBool]; cases F x <;> norm_num
    rw [hsq1, expectation_const]
  unfold noiseSensitivity
  simp_rw [hind]
  have hsum1 :
      ((2 : ℝ) ^ n)⁻¹ *
        ∑ x : Cube n, ∑ y : Cube n, (∏ j : Fin n, if y j = x j then (1 - δ) else δ) = 1 := by
    simp_rw [hker_sum, Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul, mul_one]
    push_cast; exact inv_mul_cancel₀ (by positivity)
  have hsub :
      ∑ x : Cube n, ∑ y : Cube n,
        (∏ j : Fin n, if y j = x j then (1 - δ) else δ) * ((1 - f x * f y) / 2) =
      (1 / 2 : ℝ) * (∑ x : Cube n, ∑ y : Cube n, (∏ j : Fin n, if y j = x j then (1 - δ) else δ) -
        ∑ x : Cube n, ∑ y : Cube n, (∏ j : Fin n, if y j = x j then (1 - δ) else δ) * (f x * f y)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hsub]
  have hrew :
      ((2 : ℝ) ^ n)⁻¹ * ((1 / 2 : ℝ) * (∑ x : Cube n, ∑ y : Cube n, (∏ j : Fin n, if y j = x j then 1 - δ else δ) -
        ∑ x : Cube n, ∑ y : Cube n, (∏ j : Fin n, if y j = x j then 1 - δ else δ) * (f x * f y))) =
      (1 / 2 : ℝ) * (1 - ∑ S : Finset (Fin n), (1 - 2 * δ) ^ S.card * (fourierCoeff f S) ^ 2) := by
    rw [← hcorr]
    calc ((2 : ℝ) ^ n)⁻¹ * ((1 / 2 : ℝ) * (∑ x : Cube n, ∑ y : Cube n, (∏ j : Fin n, if y j = x j then 1 - δ else δ) -
            ∑ x : Cube n, ∑ y : Cube n, (∏ j : Fin n, if y j = x j then 1 - δ else δ) * (f x * f y)))
        = (1 / 2 : ℝ) * (((2 : ℝ) ^ n)⁻¹ * ∑ x : Cube n, ∑ y : Cube n, (∏ j : Fin n, if y j = x j then 1 - δ else δ) -
            ((2 : ℝ) ^ n)⁻¹ * ∑ x : Cube n, ∑ y : Cube n, (∏ j : Fin n, if y j = x j then 1 - δ else δ) * (f x * f y)) := by ring
      _ = _ := by rw [hsum1]
  rw [hrew]; congr 1
  conv_lhs => arg 1; rw [← hpars1]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

/-- Decreasing functions on `Cube n`. -/
def IsDecreasing {n : ℕ} (g : Cube n → ℝ) : Prop :=
  ∀ x y : Cube n, (∀ i : Fin n, x i = true → y i = true) → g y ≤ g x

/-- **Harris's FKG Inequality for Decreasing Functions on `Cube n`.** -/
theorem harris_fkg_decreasing :
    ∀ {n : ℕ} (f g : Cube n → ℝ), IsDecreasing f → IsDecreasing g →
      expectation f * expectation g ≤ expectation (fun x => f x * g x)
  | 0, f, g, _, _ => by
    unfold expectation
    have h0 : ∀ h : Cube 0 → ℝ, ∑ x : Cube 0, h x = h Fin.elim0 := fun h => by
      have : (Finset.univ : Finset (Cube 0)) = {Fin.elim0} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim x Fin.elim0
      rw [this, Finset.sum_singleton]
    rw [h0 f, h0 g, h0 (fun x => f x * g x)]; simp
  | n + 1, f, g, hf, hg => by
    let f0 : Cube n → ℝ := fun y => f (Fin.cons false y)
    let f1 : Cube n → ℝ := fun y => f (Fin.cons true y)
    let g0 : Cube n → ℝ := fun y => g (Fin.cons false y)
    let g1 : Cube n → ℝ := fun y => g (Fin.cons true y)
    have hsplit : ∀ h : Cube (n + 1) → ℝ,
        expectation h = (expectation (fun y => h (Fin.cons false y)) +
          expectation (fun y => h (Fin.cons true y))) / 2 := by
      intro h; unfold expectation
      let eqv : Cube (n + 1) ≃ Bool × Cube n :=
        { toFun := fun x => (x 0, fun j => x j.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun x => by funext j; refine Fin.cases ?_ ?_ j <;> simp
          right_inv := fun ⟨b, y⟩ => Prod.ext (by simp) (funext fun j => by simp) }
      rw [Fintype.sum_equiv eqv _ (fun p => h (Fin.cons p.1 p.2)) (fun x => by
        dsimp only [eqv]; congr 1; funext j; refine Fin.cases ?_ ?_ j <;> simp)]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, pow_succ]; ring
    have hdec_f0 : IsDecreasing f0 := fun x y hxy => hf _ _ fun i =>
      Fin.cases (by simp) (fun j hj => by simpa using hxy j (by simpa using hj)) i
    have hdec_f1 : IsDecreasing f1 := fun x y hxy => hf _ _ fun i =>
      Fin.cases (by simp) (fun j hj => by simpa using hxy j (by simpa using hj)) i
    have hdec_g0 : IsDecreasing g0 := fun x y hxy => hg _ _ fun i =>
      Fin.cases (by simp) (fun j hj => by simpa using hxy j (by simpa using hj)) i
    have hdec_g1 : IsDecreasing g1 := fun x y hxy => hg _ _ fun i =>
      Fin.cases (by simp) (fun j hj => by simpa using hxy j (by simpa using hj)) i
    have hih0 := harris_fkg_decreasing f0 g0 hdec_f0 hdec_g0
    have hih1 := harris_fkg_decreasing f1 g1 hdec_f1 hdec_g1
    have hEf : expectation f1 ≤ expectation f0 :=
      expectation_mono fun y => hf _ _ fun i => Fin.cases (by simp) (fun _ h => h) i
    have hEg : expectation g1 ≤ expectation g0 :=
      expectation_mono fun y => hg _ _ fun i => Fin.cases (by simp) (fun _ h => h) i
    rw [hsplit f, hsplit g, hsplit (fun x => f x * g x)]
    change ((expectation f0 + expectation f1) / 2) * ((expectation g0 + expectation g1) / 2) ≤
      (expectation (fun y => f0 y * g0 y) + expectation (fun y => f1 y * g1 y)) / 2
    nlinarith [mul_nonneg (sub_nonneg.mpr hEf) (sub_nonneg.mpr hEg)]

/-- Iterated Harris FKG for finite products of nonnegative decreasing functions. -/
theorem harris_fkg_prod_decreasing {n : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (g : ι → Cube n → ℝ)
    (hnn : ∀ a ∈ s, ∀ x, 0 ≤ g a x) (hdec : ∀ a ∈ s, IsDecreasing (g a)) :
    ∏ a ∈ s, expectation (g a) ≤ expectation (fun x => ∏ a ∈ s, g a x) := by
  induction s using Finset.induction_on with
  | empty => simp [expectation_const]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hprod_dec : IsDecreasing (fun x => ∏ b ∈ s, g b x) := fun x y hxy =>
      Finset.prod_le_prod (fun b hb => hnn b (Finset.mem_insert_of_mem hb) y)
        (fun b hb => hdec b (Finset.mem_insert_of_mem hb) x y hxy)
    have hstep := harris_fkg_decreasing (g a) (fun x => ∏ b ∈ s, g b x)
      (hdec a (Finset.mem_insert_self a s)) hprod_dec
    have hih := ih (fun b hb => hnn b (Finset.mem_insert_of_mem hb))
      (fun b hb => hdec b (Finset.mem_insert_of_mem hb))
    have hrew : (fun x => ∏ b ∈ insert a s, g b x) = fun x => g a x * ∏ b ∈ s, g b x := by
      funext x; exact Finset.prod_insert ha
    rw [hrew]
    exact (mul_le_mul_of_nonneg_left hih (expectation_nonneg (hnn a (Finset.mem_insert_self a s)))).trans hstep

/-! ### Part 1: Lemma 1 — Exact Derivative Pascal–Bonferroni Tail Bounds (Zero `k_var` Loss) -/

/-- `m`-th order Pascal–Bonferroni alternating binomial polynomial `B_m(k) = ∑_{j=0}^m (-1)^j C(k, j)`. -/
def bonferroniPoly (m k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ)

private lemma bonferroniPoly_zero (m : ℕ) : bonferroniPoly m 0 = 1 := by
  unfold bonferroniPoly
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    cases j with
    | zero => exact absurd rfl hj0
    | succ j => simp [Nat.choose_zero_succ]
  · simp

private lemma bonferroniPoly_succ (m k : ℕ) :
    bonferroniPoly m (k + 1) = (-1 : ℝ) ^ m * (Nat.choose k m : ℝ) := by
  induction m with
  | zero => simp [bonferroniPoly]
  | succ m ih =>
    unfold bonferroniPoly at ih ⊢
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast; rw [pow_succ]; ring

/-- Exact combinatorial identity `C(a, m)^2 = ∑_{u=0}^m C(m+u, m) C(m, u) C(a, m+u)`. -/
private lemma choose_sq_eq_sum (a m : ℕ) :
    (Nat.choose a m : ℝ) ^ 2 =
      ∑ u ∈ Finset.range (m + 1),
        (Nat.choose (m + u) m : ℝ) * (Nat.choose m u : ℝ) * (Nat.choose a (m + u) : ℝ) := by
  suffices hnat : (Nat.choose a m) ^ 2 =
      ∑ u ∈ Finset.range (m + 1), Nat.choose (m + u) m * Nat.choose m u * Nat.choose a (m + u) by
    exact_mod_cast hnat
  let P := (Finset.univ : Finset (Fin a)).powersetCard m
  have hL : (Nat.choose a m) ^ 2 = (P ×ˢ P).card := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, sq]
  rw [hL]
  have hmaps : ∀ p ∈ P ×ˢ P, (p.1 ∪ p.2).card - m ∈ Finset.range (m + 1) := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
    rw [Finset.mem_range]
    have := Finset.card_union_le p.1 p.2; omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mem_range] at hu
  let domR := ((Finset.univ : Finset (Fin a)).powersetCard (m + u)).sigma fun W =>
    (W.powersetCard m).sigma fun A => A.powersetCard (m - u)
  have hcardR : domR.card = Nat.choose (m + u) m * Nat.choose m u * Nat.choose a (m + u) := by
    rw [Finset.card_sigma]
    have h1 : ∀ W ∈ (Finset.univ : Finset (Fin a)).powersetCard (m + u),
        ((W.powersetCard m).sigma fun A => A.powersetCard (m - u)).card =
        Nat.choose (m + u) m * Nat.choose m u := by
      intro W hW; rw [Finset.card_sigma]
      have h2 : ∀ A ∈ W.powersetCard m, (A.powersetCard (m - u)).card = Nat.choose m u := fun A hA => by
        rw [Finset.card_powersetCard, (Finset.mem_powersetCard.mp hA).2, Nat.choose_symm (by omega)]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_powersetCard,
        (Finset.mem_powersetCard.mp hW).2, smul_eq_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  rw [← hcardR]
  refine Finset.card_bij (fun p _ => ⟨p.1 ∪ p.2, ⟨p.1, p.1 ∩ p.2⟩⟩) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
    rcases hp with ⟨⟨⟨_, hA⟩, ⟨_, hB⟩⟩, hu_eq⟩
    have hge : m ≤ (p.1 ∪ p.2).card := hA ▸ Finset.card_le_card Finset.subset_union_left
    have hWcard : (p.1 ∪ p.2).card = m + u := by omega
    have hinter : (p.1 ∩ p.2).card = m - u := by
      have := Finset.card_union_add_card_inter p.1 p.2; omega
    rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sigma, Finset.mem_powersetCard,
      Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, hWcard⟩, ⟨Finset.subset_union_left, hA⟩, ⟨Finset.inter_subset_left, hinter⟩⟩
  · intro p₁ _ p₂ _ heq
    have eW : p₁.1 ∪ p₁.2 = p₂.1 ∪ p₂.2 := congrArg Sigma.fst heq
    have eA : p₁.1 = p₂.1 := by simpa using congrArg (fun z => z.2.1) heq
    have eI : p₁.1 ∩ p₁.2 = p₂.1 ∩ p₂.2 := by simpa using congrArg (fun z => z.2.2) heq
    refine Prod.ext eA ?_; ext x
    have hxW := Finset.ext_iff.mp eW x
    have hxA := Finset.ext_iff.mp eA x
    have hxI := Finset.ext_iff.mp eI x
    simp only [Finset.mem_union, Finset.mem_inter] at hxW hxI; tauto
  · intro z hz; rcases z with ⟨W, ⟨A, I⟩⟩
    rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sigma, Finset.mem_powersetCard,
      Finset.mem_powersetCard] at hz
    rcases hz with ⟨⟨_, hW⟩, ⟨hAW, hA⟩, ⟨hIA, hI⟩⟩
    let B := (W \ A) ∪ I
    have hdisj : Disjoint (W \ A) I := Disjoint.mono_right hIA Finset.sdiff_disjoint
    have hBcard : B.card = m := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hAW, hW, hA, hI]; omega
    have hAB_union : A ∪ B = W := by
      ext x; simp only [B, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (h | (⟨h, _⟩ | h))
        · exact hAW h
        · exact h
        · exact hAW (hIA h)
      · intro hx; by_cases h : x ∈ A
        · left; exact h
        · right; left; exact ⟨hx, h⟩
    have hAB_inter : A ∩ B = I := by
      ext x; simp only [B, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hxA, ⟨_, hnotA⟩ | hxI⟩
        · exact absurd hxA hnotA
        · exact hxI
      · intro hxI; exact ⟨hIA hxI, Or.inr hxI⟩
    refine ⟨(A, B), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      exact ⟨⟨⟨Finset.subset_univ _, hA⟩, ⟨Finset.subset_univ _, hBcard⟩⟩, by rw [hAB_union, hW]; omega⟩
    · dsimp only; rw [hAB_union, hAB_inter]

/-- Corollary: `C(N, a)^2 ≤ ∑_{s=a}^{2a} 4^s C(N, s)`. -/
private lemma choose_sq_le_four_pow_sum (N a : ℕ) :
    (Nat.choose N a : ℝ) ^ 2 ≤
      ∑ s ∈ Finset.Icc a (2 * a), (4 : ℝ) ^ s * (Nat.choose N s : ℝ) := by
  rw [choose_sq_eq_sum]
  have hterm : ∀ u ∈ Finset.range (a + 1),
      (Nat.choose (a + u) a : ℝ) * (Nat.choose a u : ℝ) * (Nat.choose N (a + u) : ℝ) ≤
      (4 : ℝ) ^ (a + u) * (Nat.choose N (a + u) : ℝ) := by
    intro u hu
    rw [Finset.mem_range] at hu
    have h1 : (Nat.choose (a + u) a : ℝ) ≤ (2 : ℝ) ^ (a + u) := by
      have : Nat.choose (a + u) a ≤ ∑ j ∈ Finset.range (a + u + 1), Nat.choose (a + u) j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      rw [Nat.sum_range_choose] at this; exact_mod_cast this
    have h2 : (Nat.choose a u : ℝ) ≤ (2 : ℝ) ^ (a + u) := by
      have h2a : Nat.choose a u ≤ 2 ^ a := by
        have := Finset.single_le_sum (f := fun j => Nat.choose a j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hu)
        rwa [Nat.sum_range_choose] at this
      have hpow : 2 ^ a ≤ 2 ^ (a + u) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast h2a.trans hpow
    have h4 : (2 : ℝ) ^ (a + u) * (2 : ℝ) ^ (a + u) = (4 : ℝ) ^ (a + u) := by
      rw [← mul_pow]; norm_num
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc (Nat.choose (a + u) a : ℝ) * (Nat.choose a u : ℝ)
        ≤ (2 : ℝ) ^ (a + u) * (2 : ℝ) ^ (a + u) := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      _ = (4 : ℝ) ^ (a + u) := h4
  calc _ ≤ ∑ u ∈ Finset.range (a + 1), (4 : ℝ) ^ (a + u) * (Nat.choose N (a + u) : ℝ) :=
        Finset.sum_le_sum hterm
    _ = ∑ s ∈ Finset.Icc a (2 * a), (4 : ℝ) ^ s * (Nat.choose N s : ℝ) := by
        refine Finset.sum_bij (fun u _ => a + u) ?_ ?_ ?_ ?_
        · intro u hu; rw [Finset.mem_range] at hu; rw [Finset.mem_Icc]; omega
        · intro _ _ _ _ h; omega
        · intro s hs; rw [Finset.mem_Icc] at hs
          exact ⟨s - a, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl

/-- Number of active clauses `N(x) = #{ℓ : h_ℓ(x) = true}`. -/
def activeCount {n N : ℕ} (C : Fin N → Finset (Fin n)) (k0 : ℕ) (x : Cube n) : ℕ :=
  (Finset.univ.filter (fun ℓ : Fin N => clauseGate (C ℓ) k0 x = true)).card

/-- Number of active clauses other than `ℓ`: `N_{-ℓ}(x)`. -/
def activeCountExcept {n N : ℕ} (C : Fin N → Finset (Fin n)) (k0 : ℕ) (ℓ : Fin N) (x : Cube n) : ℕ :=
  ((Finset.univ.erase ℓ).filter (fun b : Fin N => clauseGate (C b) k0 x = true)).card

/-- Clause coordinate derivative `∂_i h_ℓ(x) = h_ℓ(x^{i:=true}) - h_ℓ(x^{i:=false}) ∈ {0, 1}`. -/
def clauseDeriv {n : ℕ} (C : Finset (Fin n)) (k0 : ℕ) (i : Fin n) (x : Cube n) : ℝ :=
  indOfBool (clauseGate C k0) (Function.update x i true) -
    indOfBool (clauseGate C k0) (Function.update x i false)

private lemma clauseGate_mono_update {n : ℕ} (C : Finset (Fin n)) (k0 : ℕ) (i : Fin n) (x : Cube n)
    (h : clauseGate C k0 (Function.update x i false) = true) :
    clauseGate C k0 (Function.update x i true) = true := by
  unfold clauseGate at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  have hle : clauseWeight C (Function.update x i false) ≤ clauseWeight C (Function.update x i true) := by
    refine Finset.card_le_card fun j hj => ?_
    rw [Finset.mem_filter] at hj ⊢; refine ⟨hj.1, ?_⟩
    by_cases hji : j = i
    · subst hji; simp at hj
    · simpa [Function.update, hji] using hj.2
  omega

private lemma clauseDeriv_eq_ite {n : ℕ} (C : Finset (Fin n)) (k0 : ℕ) (i : Fin n) (x : Cube n) :
    clauseDeriv C k0 i x =
      if clauseGate C k0 (Function.update x i false) = false ∧
         clauseGate C k0 (Function.update x i true) = true then 1 else 0 := by
  unfold clauseDeriv indOfBool
  cases hf : clauseGate C k0 (Function.update x i false) <;>
    cases ht : clauseGate C k0 (Function.update x i true)
  · simp
  · simp
  · exfalso; have := clauseGate_mono_update C k0 i x hf; rw [ht] at this; cases this
  · simp

private lemma clauseDeriv_nonneg {n : ℕ} (C : Finset (Fin n)) (k0 : ℕ) (i : Fin n) (x : Cube n) :
    0 ≤ clauseDeriv C k0 i x := by
  rw [clauseDeriv_eq_ite]; split_ifs <;> norm_num

private lemma clauseDeriv_expectation_eq {n : ℕ} (C : Finset (Fin n)) (k0 : ℕ) (i : Fin n) :
    expectation (clauseDeriv C k0 i) = coordFlipInfl (clauseGate C k0) i := by
  unfold coordFlipInfl
  congr 1; funext x
  rw [clauseDeriv_eq_ite]
  cases hxi : x i
  · have hf : Function.update x i false = x := by
      funext j; by_cases hj : j = i
      · subst hj; simp [hxi]
      · simp [Function.update, hj]
    have ht : Function.update x i true = flipCoord x i := by
      funext j; by_cases hj : j = i
      · subst hj; simp [flipCoord, hxi]
      · simp [flipCoord, Function.update, hj]
    rw [hf, ht]
    cases h0 : clauseGate C k0 x <;> cases h1 : clauseGate C k0 (flipCoord x i)
    · simp
    · simp
    · exfalso; rw [← hf] at h0; rw [← ht] at h1
      have := clauseGate_mono_update C k0 i x h0; rw [h1] at this; cases this
    · simp
  · have ht : Function.update x i true = x := by
      funext j; by_cases hj : j = i
      · subst hj; simp [hxi]
      · simp [Function.update, hj]
    have hf : Function.update x i false = flipCoord x i := by
      funext j; by_cases hj : j = i
      · subst hj; simp [flipCoord, hxi]
      · simp [flipCoord, Function.update, hj]
    rw [ht, hf]
    cases h0 : clauseGate C k0 (flipCoord x i) <;> cases h1 : clauseGate C k0 x
    · simp
    · simp
    · exfalso; rw [← hf] at h0; rw [← ht] at h1
      have := clauseGate_mono_update C k0 i x h0; rw [h1] at this; cases this
    · simp

/-- **Lemma 1(1) (Function-Level Pascal–Bonferroni Tail Bound):**
For every `m ≥ 1`:
`∑_{¬ CoveredBy C m S} f̂(S)^2 ≤ 4 ∑_{s = m+1}^{2m+2} 4^s E[C(N(x), s)]`. -/
theorem lemma1_func_bonferroni_tail {n N : ℕ}
    (C : Fin N → Finset (Fin n)) (k0 m : ℕ) :
    let f := pmOfBool (orClauses C k0)
    open Classical in
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ CoveredBy C m S),
        (fourierCoeff f S) ^ 2 ≤
      4 * ∑ s ∈ Finset.Icc (m + 1) (2 * m + 2),
        (4 : ℝ) ^ s * expectation (fun x => (Nat.choose (activeCount C k0 x) s : ℝ)) := by
  classical
  intro f
  let F_m : Cube n → ℝ := fun x => 1 - 2 * bonferroniPoly m (activeCount C k0 x)
  have hFm_zero : ∀ S : Finset (Fin n), ¬ CoveredBy C m S → fourierCoeff F_m S = 0 := by
    intro S hnot
    have hFm_exp : ∀ x : Cube n,
        F_m x = 1 - 2 * ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j *
          ∑ J ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
            ∏ ℓ ∈ J, indOfBool (clauseGate (C ℓ) k0) x := by
      intro x; dsimp only [F_m, bonferroniPoly]
      congr 2; refine Finset.sum_congr rfl fun j _ => ?_; congr 1
      let act := Finset.univ.filter (fun ℓ : Fin N => clauseGate (C ℓ) k0 x = true)
      have hprod : ∀ J : Finset (Fin N),
          ∏ ℓ ∈ J, indOfBool (clauseGate (C ℓ) k0) x = if J ⊆ act then (1 : ℝ) else 0 := by
        intro J; by_cases hJ : J ⊆ act
        · rw [if_pos hJ]; refine Finset.prod_eq_one fun ℓ hℓ => ?_
          rw [indOfBool, (Finset.mem_filter.mp (hJ hℓ)).2]; rfl
        · rw [if_neg hJ]; obtain ⟨ℓ, hℓJ, hℓnot⟩ := Finset.not_subset.mp hJ
          refine Finset.prod_eq_zero hℓJ ?_
          have hf : clauseGate (C ℓ) k0 x = false := by
            cases h : clauseGate (C ℓ) k0 x
            · rfl
            · exfalso; exact hℓnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [indOfBool, hf]; rfl
      simp_rw [hprod, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hflt : ((Finset.univ : Finset (Fin N)).powersetCard j).filter (fun J => J ⊆ act) =
          act.powersetCard j := by
        ext J; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]; tauto
      rw [hflt, Finset.card_powersetCard]; rfl
    unfold fourierCoeff
    simp_rw [hFm_exp]
    have hS_ne : S ≠ ∅ := by intro h; subst h; exact hnot ⟨∅, Nat.zero_le m, by simp⟩
    have h1 : expectation (fun x => (1 : ℝ) * chi S x) = 0 := by simp [expectation_chi, hS_ne]
    have hterm_zero : ∀ j ∈ Finset.range (m + 1), ∀ J ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
        fourierCoeff (fun x => ∏ ℓ ∈ J, indOfBool (clauseGate (C ℓ) k0) x) S = 0 := by
      intro j hj J hJ
      have hJcard : J.card ≤ m := by rw [Finset.mem_powersetCard] at hJ; rw [Finset.mem_range] at hj; omega
      refine fourierCoeff_eq_zero_of_indep (U := J.biUnion C) ?_ (fun hsub => hnot ⟨J, hJcard, hsub⟩)
      intro x y hxy
      refine Finset.prod_congr rfl fun ℓ hℓ => ?_
      have hwt : clauseWeight (C ℓ) x = clauseWeight (C ℓ) y := by
        unfold clauseWeight; congr 1
        exact Finset.filter_congr fun i hi => by rw [hxy i (Finset.mem_biUnion.mpr ⟨ℓ, hℓ, hi⟩)]
      unfold indOfBool clauseGate; rw [hwt]
    calc expectation (fun x => (1 - 2 * ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j *
            ∑ J ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
              ∏ ℓ ∈ J, indOfBool (clauseGate (C ℓ) k0) x) * chi S x)
        = expectation (fun x => (1 : ℝ) * chi S x) -
          2 * ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j *
            ∑ J ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
              fourierCoeff (fun x => ∏ ℓ ∈ J, indOfBool (clauseGate (C ℓ) k0) x) S := by
          simp_rw [sub_mul, expectation_sub, mul_assoc, expectation_const_mul]
          congr 2
          simp_rw [Finset.sum_mul, expectation_sum, mul_assoc, expectation_const_mul]
          refine Finset.sum_congr rfl fun j _ => ?_; congr 1
          simp_rw [Finset.sum_mul, expectation_sum]; rfl
      _ = 0 := by
          rw [h1, zero_sub]
          have : ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j *
              ∑ J ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
                fourierCoeff (fun x => ∏ ℓ ∈ J, indOfBool (clauseGate (C ℓ) k0) x) S = 0 :=
            Finset.sum_eq_zero fun j hj => by
              rw [Finset.sum_eq_zero fun J hJ => hterm_zero j hj J hJ, mul_zero]
          rw [this]; ring
  have hpars_sub :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ CoveredBy C m S), (fourierCoeff f S) ^ 2 ≤
      expectation (fun x => (f x - F_m x) ^ 2) := by
    rw [parseval]
    have hlin : ∀ S : Finset (Fin n), fourierCoeff (fun x => f x - F_m x) S =
        fourierCoeff f S - fourierCoeff F_m S := fun S => by
      unfold fourierCoeff; simp_rw [sub_mul]; exact expectation_sub _ _
    calc _ = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ CoveredBy C m S),
              (fourierCoeff (fun x => f x - F_m x) S) ^ 2 :=
            Finset.sum_congr rfl fun S hS => by rw [hlin, hFm_zero S (Finset.mem_filter.mp hS).2, sub_zero]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hpt : ∀ x : Cube n,
      (f x - F_m x) ^ 2 ≤ 4 * ∑ s ∈ Finset.Icc (m + 1) (2 * m + 2),
        (4 : ℝ) ^ s * (Nat.choose (activeCount C k0 x) s : ℝ) := by
    intro x
    set N_x := activeCount C k0 x
    have hsq_le : (f x - F_m x) ^ 2 ≤ 4 * (Nat.choose N_x (m + 1) : ℝ) ^ 2 := by
      by_cases h0 : N_x = 0
      · have hf0 : f x = -1 := by
          simp only [f, pmOfBool, orClauses, decide_eq_true_eq]
          rw [if_neg]; push Not
          intro ℓ hℓ
          have hmem : ℓ ∈ Finset.univ.filter (fun ℓ : Fin N => clauseGate (C ℓ) k0 x = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ⟩
          have : 0 < N_x := Finset.card_pos.mpr ⟨ℓ, hmem⟩
          omega
        have hFm0 : F_m x = -1 := by dsimp only [F_m]; rw [show activeCount C k0 x = 0 from h0, bonferroniPoly_zero]; ring
        rw [hf0, hFm0]; norm_num
      · have hpos : 1 ≤ N_x := Nat.pos_of_ne_zero h0
        have hf1 : f x = 1 := by
          obtain ⟨ℓ, hℓ⟩ := Finset.card_pos.mp hpos
          simp only [f, pmOfBool, orClauses, decide_eq_true_eq]
          exact if_pos ⟨ℓ, (Finset.mem_filter.mp hℓ).2⟩
        have hFm_val : F_m x = 1 - 2 * ((-1 : ℝ) ^ m * (Nat.choose (N_x - 1) m : ℝ)) := by
          dsimp only [F_m]
          conv_lhs => rw [show activeCount C k0 x = (N_x - 1) + 1 by omega, bonferroniPoly_succ]
        have hsq : (f x - F_m x) ^ 2 = 4 * (Nat.choose (N_x - 1) m : ℝ) ^ 2 := by
          rw [hf1, hFm_val]
          have h1 : (1 - (1 - 2 * ((-1 : ℝ) ^ m * (Nat.choose (N_x - 1) m : ℝ)))) ^ 2 =
              4 * (((-1 : ℝ) ^ m) ^ 2) * (Nat.choose (N_x - 1) m : ℝ) ^ 2 := by ring
          rw [h1, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
        rw [hsq]
        have hch_le : Nat.choose (N_x - 1) m ≤ Nat.choose N_x (m + 1) := by
          by_cases hle : m + 1 ≤ N_x
          · have h1 := nat_add_one_mul_choose (N_x - 1) m
            rw [show N_x - 1 + 1 = N_x by omega] at h1
            nlinarith
          · rw [Nat.choose_eq_zero_of_lt (by omega : N_x - 1 < m)]; exact Nat.zero_le _
        have hch_R : (Nat.choose (N_x - 1) m : ℝ) ≤ (Nat.choose N_x (m + 1) : ℝ) := by exact_mod_cast hch_le
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose (N_x - 1) m)]
    have h4 := choose_sq_le_four_pow_sum N_x (m + 1)
    rw [show 2 * (m + 1) = 2 * m + 2 by omega] at h4
    exact hsq_le.trans (mul_le_mul_of_nonneg_left h4 (by norm_num))
  calc _ ≤ expectation (fun x => (f x - F_m x) ^ 2) := hpars_sub
    _ ≤ expectation (fun x => 4 * ∑ s ∈ Finset.Icc (m + 1) (2 * m + 2),
          (4 : ℝ) ^ s * (Nat.choose (activeCount C k0 x) s : ℝ)) := expectation_mono hpt
    _ = 4 * ∑ s ∈ Finset.Icc (m + 1) (2 * m + 2),
          (4 : ℝ) ^ s * expectation (fun x => (Nat.choose (activeCount C k0 x) s : ℝ)) := by
        rw [expectation_const_mul, expectation_sum]
        congr 1; refine Finset.sum_congr rfl fun s _ => expectation_const_mul _ _

/-- **Lemma 1(2) (Zero-`k_var` Derivative Pascal–Bonferroni Tail Bound):**
For every `m ≥ 1`:
`∑_{¬ CoveredBy C m S} |S| f̂(S)^2 ≤ 2 m ∑_ℓ ∑_{i ∈ C_ℓ} ∑_{s=m}^{2m} 4^s E[∂_i h_ℓ(x) C(N_{-ℓ}(x^{i+}), s)]`. -/
theorem lemma1_deriv_bonferroni_tail {n N : ℕ}
    (C : Fin N → Finset (Fin n)) (k0 m : ℕ) (hm : 1 ≤ m) :
    let f := pmOfBool (orClauses C k0)
    open Classical in
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ CoveredBy C m S),
        (S.card : ℝ) * (fourierCoeff f S) ^ 2 ≤
      2 * (m : ℝ) * ∑ ℓ : Fin N, ∑ i ∈ C ℓ, ∑ s ∈ Finset.Icc m (2 * m),
        (4 : ℝ) ^ s * expectation (fun x =>
          clauseDeriv (C ℓ) k0 i x * (Nat.choose (activeCountExcept C k0 ℓ (Function.update x i true)) s : ℝ)) := by
  classical
  intro f
  have hswapL :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ CoveredBy C m S),
        (S.card : ℝ) * (fourierCoeff f S) ^ 2 =
      ∑ i : Fin n,
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S ∧ ¬ CoveredBy C m S),
          (fourierCoeff f S) ^ 2 := by
    calc _ = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ CoveredBy C m S),
              ∑ i : Fin n, if i ∈ S then (fourierCoeff f S) ^ 2 else 0 :=
            Finset.sum_congr rfl fun S _ => by
              have hflt : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
              rw [← Finset.sum_filter, hflt, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ CoveredBy C m S),
            if i ∈ S then (fourierCoeff f S) ^ 2 else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_filter]; congr 1; ext S; simp [and_comm]
  have hswapR :
      2 * (m : ℝ) * ∑ ℓ : Fin N, ∑ i ∈ C ℓ, ∑ s ∈ Finset.Icc m (2 * m),
        (4 : ℝ) ^ s * expectation (fun x =>
          clauseDeriv (C ℓ) k0 i x * (Nat.choose (activeCountExcept C k0 ℓ (Function.update x i true)) s : ℝ)) =
      ∑ i : Fin n, 2 * (m : ℝ) * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N => i ∈ C ℓ),
        ∑ s ∈ Finset.Icc m (2 * m), (4 : ℝ) ^ s * expectation (fun x =>
          clauseDeriv (C ℓ) k0 i x * (Nat.choose (activeCountExcept C k0 ℓ (Function.update x i true)) s : ℝ)) := by
    have h1 : ∀ ℓ : Fin N,
        ∑ i ∈ C ℓ, ∑ s ∈ Finset.Icc m (2 * m), (4 : ℝ) ^ s * expectation (fun x =>
          clauseDeriv (C ℓ) k0 i x * (Nat.choose (activeCountExcept C k0 ℓ (Function.update x i true)) s : ℝ)) =
        ∑ i : Fin n, if i ∈ C ℓ then ∑ s ∈ Finset.Icc m (2 * m), (4 : ℝ) ^ s * expectation (fun x =>
          clauseDeriv (C ℓ) k0 i x * (Nat.choose (activeCountExcept C k0 ℓ (Function.update x i true)) s : ℝ)) else 0 :=
      fun ℓ => by
        have hflt : Finset.univ.filter (fun i : Fin n => i ∈ C ℓ) = C ℓ := by ext i; simp
        rw [← Finset.sum_filter, hflt]
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]
  rw [hswapL, hswapR]
  refine Finset.sum_le_sum fun i _ => ?_
  -- For fixed i, define G_m x = B_m(k_-(x)) - B_m(k_+(x))
  let G_m : Cube n → ℝ := fun x =>
    bonferroniPoly m (activeCount C k0 (Function.update x i false)) -
    bonferroniPoly m (activeCount C k0 (Function.update x i true))
  -- Exact annihilation of fourierCoeff G_m (S.erase i) when i ∈ S and ¬ CoveredBy C m S
  have hGm_zero : ∀ S : Finset (Fin n), i ∈ S → ¬ CoveredBy C m S → fourierCoeff G_m (S.erase i) = 0 := by
    intro S hiS hnot
    have hGm_exp : ∀ x : Cube n,
        G_m x = ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j *
          ∑ J ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
            (∏ ℓ ∈ J, indOfBool (clauseGate (C ℓ) k0) (Function.update x i false) -
             ∏ ℓ ∈ J, indOfBool (clauseGate (C ℓ) k0) (Function.update x i true)) := by
      intro x; dsimp only [G_m, bonferroniPoly]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; rw [← mul_sub]; congr 1
      have hcnt : ∀ b : Bool,
          (Nat.choose (activeCount C k0 (Function.update x i b)) j : ℝ) =
          ∑ J ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
            ∏ ℓ ∈ J, indOfBool (clauseGate (C ℓ) k0) (Function.update x i b) := by
        intro b
        let actB := Finset.univ.filter (fun ℓ : Fin N => clauseGate (C ℓ) k0 (Function.update x i b) = true)
        have hprod : ∀ J : Finset (Fin N),
            ∏ ℓ ∈ J, indOfBool (clauseGate (C ℓ) k0) (Function.update x i b) =
            if J ⊆ actB then (1 : ℝ) else 0 := by
          intro J; by_cases hJ : J ⊆ actB
          · rw [if_pos hJ]; refine Finset.prod_eq_one fun ℓ hℓ => ?_
            rw [indOfBool, (Finset.mem_filter.mp (hJ hℓ)).2]; rfl
          · rw [if_neg hJ]; obtain ⟨ℓ, hℓJ, hℓnot⟩ := Finset.not_subset.mp hJ
            refine Finset.prod_eq_zero hℓJ ?_
            have hf : clauseGate (C ℓ) k0 (Function.update x i b) = false := by
              cases h : clauseGate (C ℓ) k0 (Function.update x i b)
              · rfl
              · exfalso; exact hℓnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            rw [indOfBool, hf]; rfl
        simp_rw [hprod, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hflt : ((Finset.univ : Finset (Fin N)).powersetCard j).filter (fun J => J ⊆ actB) =
            actB.powersetCard j := by
          ext J; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]; tauto
        rw [hflt, Finset.card_powersetCard]; rfl
      rw [hcnt false, hcnt true, ← Finset.sum_sub_distrib]
    unfold fourierCoeff
    simp_rw [hGm_exp, Finset.sum_mul, expectation_sum, mul_assoc, expectation_const_mul]
    refine Finset.sum_eq_zero fun j hj => ?_; rw [mul_eq_zero]; right
    simp_rw [Finset.sum_mul, expectation_sum]
    refine Finset.sum_eq_zero fun J hJ => ?_
    by_cases hiJ : i ∈ J.biUnion C
    · have hJcard : J.card ≤ m := by rw [Finset.mem_powersetCard] at hJ; rw [Finset.mem_range] at hj; omega
      refine fourierCoeff_eq_zero_of_indep (U := J.biUnion C) ?_ ?_
      · intro x y hxy
        have hupd : ∀ (b : Bool) (ℓ : Fin N), ℓ ∈ J →
            clauseGate (C ℓ) k0 (Function.update x i b) = clauseGate (C ℓ) k0 (Function.update y i b) := by
          intro b ℓ hℓ
          have hwt : clauseWeight (C ℓ) (Function.update x i b) = clauseWeight (C ℓ) (Function.update y i b) := by
            unfold clauseWeight; congr 1
            refine Finset.filter_congr fun k hk => ?_
            by_cases hki : k = i
            · subst hki; simp
            · simp [Function.update, hki, hxy k (Finset.mem_biUnion.mpr ⟨ℓ, hℓ, hk⟩)]
          unfold clauseGate; rw [hwt]
        congr 1
        · exact Finset.prod_congr rfl fun ℓ hℓ => by rw [indOfBool, indOfBool, hupd false ℓ hℓ]
        · exact Finset.prod_congr rfl fun ℓ hℓ => by rw [indOfBool, indOfBool, hupd true ℓ hℓ]
      · intro hsub; apply hnot; refine ⟨J, hJcard, fun k hk => ?_⟩
        by_cases hki : k = i
        · subst hki; exact hiJ
        · exact hsub (Finset.mem_erase.mpr ⟨hki, hk⟩)
    · have hzero : ∀ x : Cube n,
          (∏ ℓ ∈ J, indOfBool (clauseGate (C ℓ) k0) (Function.update x i false) -
           ∏ ℓ ∈ J, indOfBool (clauseGate (C ℓ) k0) (Function.update x i true)) * chi (S.erase i) x = 0 := by
        intro x
        have heq :
            ∏ ℓ ∈ J, indOfBool (clauseGate (C ℓ) k0) (Function.update x i false) =
            ∏ ℓ ∈ J, indOfBool (clauseGate (C ℓ) k0) (Function.update x i true) :=
          Finset.prod_congr rfl fun ℓ hℓ => by
            have hwt : clauseWeight (C ℓ) (Function.update x i false) =
                clauseWeight (C ℓ) (Function.update x i true) := by
              unfold clauseWeight; congr 1
              refine Finset.filter_congr fun k hk => ?_
              have hki : k ≠ i := fun h => hiJ (Finset.mem_biUnion.mpr ⟨ℓ, hℓ, h ▸ hk⟩)
              simp [Function.update, hki]
            unfold indOfBool clauseGate; rw [hwt]
        rw [heq, sub_self, zero_mul]
      simp_rw [hzero]; unfold expectation; simp
  have hpars_sub :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S ∧ ¬ CoveredBy C m S),
        (fourierCoeff f S) ^ 2 ≤ expectation (fun x => (coordDeriv i f x - G_m x) ^ 2) := by
    rw [parseval]
    have hlin : ∀ T : Finset (Fin n), fourierCoeff (fun x => coordDeriv i f x - G_m x) T =
        fourierCoeff (coordDeriv i f) T - fourierCoeff G_m T := fun T => by
      unfold fourierCoeff; simp_rw [sub_mul]; exact expectation_sub _ _
    have himg :
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S ∧ ¬ CoveredBy C m S),
          (fourierCoeff f S) ^ 2 =
        ∑ T ∈ (Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S ∧ ¬ CoveredBy C m S)).image
            (fun S => S.erase i),
          (fourierCoeff (fun x => coordDeriv i f x - G_m x) T) ^ 2 := by
      symm
      rw [Finset.sum_image (fun S₁ hS₁ S₂ hS₂ heq => by
        have := congrArg (insert i) heq
        rwa [Finset.insert_erase (Finset.mem_filter.mp hS₁).2.1,
          Finset.insert_erase (Finset.mem_filter.mp hS₂).2.1] at this)]
      refine Finset.sum_congr rfl fun S hS => ?_
      rcases (Finset.mem_filter.mp hS).2 with ⟨hiS, hnot⟩
      rw [hlin, fourierCoeff_coordDeriv, if_neg (Finset.notMem_erase i S),
        Finset.insert_erase hiS, hGm_zero S hiS hnot, sub_zero, neg_sq]
    rw [himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  -- Pointwise zero-k_var bound:
  -- (coordDeriv i f x - G_m x)^2 ≤ 2 m ∑_{ℓ : i ∈ C ℓ} ∂_i h_ℓ(x) * ∑_{s=m}^{2m} 4^s C(N_{-ℓ}(x^{i+}), s)
  have hpt : ∀ x : Cube n,
      (coordDeriv i f x - G_m x) ^ 2 ≤
      2 * (m : ℝ) * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N => i ∈ C ℓ),
        clauseDeriv (C ℓ) k0 i x *
          ∑ s ∈ Finset.Icc m (2 * m), (4 : ℝ) ^ s *
            (Nat.choose (activeCountExcept C k0 ℓ (Function.update x i true)) s : ℝ) := by
    intro x
    set km := activeCount C k0 (Function.update x i false)
    set kp := activeCount C k0 (Function.update x i true)
    have hsub_act :
        Finset.univ.filter (fun ℓ : Fin N => clauseGate (C ℓ) k0 (Function.update x i false) = true) ⊆
        Finset.univ.filter (fun ℓ : Fin N => clauseGate (C ℓ) k0 (Function.update x i true) = true) := by
      intro ℓ hℓ; rw [Finset.mem_filter] at hℓ ⊢
      exact ⟨Finset.mem_univ _, clauseGate_mono_update (C ℓ) k0 i x hℓ.2⟩
    have hkm_le_kp : km ≤ kp := Finset.card_le_card hsub_act
    have hdiff_eq : ((kp - km : ℕ) : ℝ) =
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N => i ∈ C ℓ), clauseDeriv (C ℓ) k0 i x := by
      have hcard_diff :
          kp - km =
          ((Finset.univ.filter (fun ℓ : Fin N => clauseGate (C ℓ) k0 (Function.update x i true) = true)) \
           (Finset.univ.filter (fun ℓ : Fin N => clauseGate (C ℓ) k0 (Function.update x i false) = true))).card :=
        (Finset.card_sdiff_of_subset hsub_act).symm
      rw [hcard_diff]
      have hflt :
          (Finset.univ.filter (fun ℓ : Fin N => clauseGate (C ℓ) k0 (Function.update x i true) = true)) \
          (Finset.univ.filter (fun ℓ : Fin N => clauseGate (C ℓ) k0 (Function.update x i false) = true)) =
          (Finset.univ.filter (fun ℓ : Fin N => i ∈ C ℓ)).filter (fun ℓ =>
            clauseGate (C ℓ) k0 (Function.update x i false) = false ∧
            clauseGate (C ℓ) k0 (Function.update x i true) = true) := by
        ext ℓ; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨ht, hf⟩
          have hf' : clauseGate (C ℓ) k0 (Function.update x i false) = false := Bool.eq_false_iff.mpr hf
          have hiC : i ∈ C ℓ := by
            by_contra hnot
            have heq : clauseGate (C ℓ) k0 (Function.update x i false) =
                clauseGate (C ℓ) k0 (Function.update x i true) := by
              have hwt : clauseWeight (C ℓ) (Function.update x i false) =
                  clauseWeight (C ℓ) (Function.update x i true) := by
                unfold clauseWeight; congr 1
                refine Finset.filter_congr fun j hj => by
                  have hji : j ≠ i := fun h => hnot (h ▸ hj)
                  simp [Function.update, hji]
              unfold clauseGate; rw [hwt]
            rw [heq, ht] at hf'; cases hf'
          exact ⟨hiC, hf', ht⟩
        · rintro ⟨_, hf', ht⟩; exact ⟨ht, by simp [hf']⟩
      rw [hflt]
      simp_rw [clauseDeriv_eq_ite]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    -- Show |coordDeriv i f x - G_m x| ≤ (kp - km) * C(kp - 2, m - 1) when kp ≥ m + 1, else 0!
    have hD_eq : coordDeriv i f x = (if km = 0 then (1 : ℝ) else 0) - (if kp = 0 then (1 : ℝ) else 0) := by
      simp only [coordDeriv, f, pmOfBool, orClauses, decide_eq_true_eq]
      have h0M : km = 0 ↔ ¬∃ ℓ : Fin N, clauseGate (C ℓ) k0 (Function.update x i false) = true := by
        dsimp only [km, activeCount]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp
      have h0P : kp = 0 ↔ ¬∃ ℓ : Fin N, clauseGate (C ℓ) k0 (Function.update x i true) = true := by
        dsimp only [kp, activeCount]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp
      by_cases hM : ∃ ℓ : Fin N, clauseGate (C ℓ) k0 (Function.update x i false) = true
      · have hP : ∃ ℓ : Fin N, clauseGate (C ℓ) k0 (Function.update x i true) = true := by
          rcases hM with ⟨ℓ, hℓ⟩; exact ⟨ℓ, clauseGate_mono_update (C ℓ) k0 i x hℓ⟩
        rw [if_pos hP, if_pos hM, if_neg (by rw [h0M]; push Not; exact hM),
          if_neg (by rw [h0P]; push Not; exact hP)]; ring
      · by_cases hP : ∃ ℓ : Fin N, clauseGate (C ℓ) k0 (Function.update x i true) = true
        · rw [if_pos hP, if_neg hM, if_pos (h0M.mpr hM),
            if_neg (by rw [h0P]; push Not; exact hP)]; ring
        · rw [if_neg hP, if_neg hM, if_pos (h0M.mpr hM),
            if_pos (h0P.mpr hP)]; ring
    by_cases hbig : m + 1 ≤ kp
    · have hres_abs : |coordDeriv i f x - G_m x| ≤ ((kp - km : ℕ) : ℝ) * (Nat.choose (kp - 2) (m - 1) : ℝ) := by
        have hch_diff : ∀ a b : ℕ, a ≤ b →
            (Nat.choose b m : ℝ) - (Nat.choose a m : ℝ) ≤
            ((b - a : ℕ) : ℝ) * (Nat.choose (b - 1) (m - 1) : ℝ) := by
          intro a b hab
          induction b with
          | zero =>
            have ha0 : a = 0 := by omega
            subst ha0; simp
          | succ b ih =>
            by_cases hEq : a = b + 1
            · subst hEq; simp
            · have hab' : a ≤ b := by omega
              have hih := ih hab'
              have hpasc : (Nat.choose (b + 1) m : ℝ) - (Nat.choose b m : ℝ) = (Nat.choose b (m - 1) : ℝ) := by
                have h1 := Nat.choose_succ_succ b (m - 1)
                have hm_eq : (m - 1) + 1 = m := Nat.sub_add_cancel hm
                dsimp only [Nat.succ_eq_add_one] at h1
                rw [hm_eq] at h1
                have hR : (Nat.choose (b + 1) m : ℝ) = (Nat.choose b (m - 1) : ℝ) + (Nat.choose b m : ℝ) := by
                  exact_mod_cast h1
                linarith
              have hmono : (Nat.choose (b - 1) (m - 1) : ℝ) ≤ (Nat.choose b (m - 1) : ℝ) := by
                exact_mod_cast Nat.choose_le_choose (m - 1) (Nat.sub_le b 1)
              have hsub_eq : ((b + 1 - a : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) + 1 := by
                have : b + 1 - a = (b - a) + 1 := by omega
                exact_mod_cast this
              rw [Nat.add_sub_cancel, hsub_eq]
              have hnn : (0 : ℝ) ≤ ((b - a : ℕ) : ℝ) := Nat.cast_nonneg _
              nlinarith
        rw [hD_eq]
        change |(if km = 0 then (1 : ℝ) else 0) - (if kp = 0 then (1 : ℝ) else 0) -
          (bonferroniPoly m km - bonferroniPoly m kp)| ≤ _
        have hBP : bonferroniPoly m kp = (-1 : ℝ) ^ m * (Nat.choose (kp - 1) m : ℝ) := by
          conv_lhs => rw [show kp = (kp - 1) + 1 by omega, bonferroniPoly_succ]
        rw [if_neg (by omega : kp ≠ 0), hBP]
        by_cases hM0 : km = 0
        · rw [if_pos hM0, hM0, bonferroniPoly_zero]
          have heq : (1 - 0 - (1 - (-1 : ℝ) ^ m * (Nat.choose (kp - 1) m : ℝ))) =
              (-1 : ℝ) ^ m * (Nat.choose (kp - 1) m : ℝ) := by ring
          rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg _), Nat.sub_zero]
          have h1 := hch_diff 0 (kp - 1) (Nat.zero_le _)
          rw [Nat.choose_eq_zero_of_lt (by omega : 0 < m), Nat.cast_zero, sub_zero, Nat.sub_zero,
            show kp - 1 - 1 = kp - 2 by omega] at h1
          have hle : ((kp - 1 : ℕ) : ℝ) ≤ (kp : ℝ) := by exact_mod_cast Nat.sub_le kp 1
          exact h1.trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
        · rw [if_neg hM0]
          have hBM : bonferroniPoly m km = (-1 : ℝ) ^ m * (Nat.choose (km - 1) m : ℝ) := by
            conv_lhs => rw [show km = (km - 1) + 1 by omega, bonferroniPoly_succ]
          rw [hBM]
          have heq : 0 - 0 - ((-1 : ℝ) ^ m * (Nat.choose (km - 1) m : ℝ) -
              (-1 : ℝ) ^ m * (Nat.choose (kp - 1) m : ℝ)) =
              (-1 : ℝ) ^ m * ((Nat.choose (kp - 1) m : ℝ) - (Nat.choose (km - 1) m : ℝ)) := by ring
          rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have hle : (Nat.choose (km - 1) m : ℝ) ≤ (Nat.choose (kp - 1) m : ℝ) := by
            exact_mod_cast Nat.choose_le_choose m (by omega : km - 1 ≤ kp - 1)
          rw [abs_of_nonneg (by linarith)]
          have h1 := hch_diff (km - 1) (kp - 1) (by omega)
          rw [show kp - 1 - (km - 1) = kp - km by omega, show kp - 1 - 1 = kp - 2 by omega] at h1
          exact h1
      have hsq_step : (coordDeriv i f x - G_m x) ^ 2 ≤
          ((kp - km : ℕ) : ℝ) * (kp : ℝ) * (Nat.choose (kp - 2) (m - 1) : ℝ) ^ 2 := by
        have h1 : (coordDeriv i f x - G_m x) ^ 2 ≤
            (((kp - km : ℕ) : ℝ) * (Nat.choose (kp - 2) (m - 1) : ℝ)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hres_abs 2
        have h2 : ((kp - km : ℕ) : ℝ) ≤ (kp : ℝ) := by exact_mod_cast Nat.sub_le kp km
        have hnn : (0 : ℝ) ≤ ((kp - km : ℕ) : ℝ) := Nat.cast_nonneg _
        have h3 : ((kp - km : ℕ) : ℝ) ^ 2 ≤ ((kp - km : ℕ) : ℝ) * (kp : ℝ) := by nlinarith
        rw [mul_pow] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
      have hN_ineq : (kp : ℝ) * (Nat.choose (kp - 2) (m - 1) : ℝ) ^ 2 ≤
          2 * (m : ℝ) * (Nat.choose (kp - 1) m : ℝ) ^ 2 := by
        have hnat : (kp - 1) * Nat.choose (kp - 2) (m - 1) = m * Nat.choose (kp - 1) m := by
          have h1 := nat_add_one_mul_choose (kp - 2) (m - 1)
          rw [show kp - 2 + 1 = kp - 1 by omega, show m - 1 + 1 = m by omega] at h1; exact h1
        have hR : ((kp - 1 : ℕ) : ℝ) * (Nat.choose (kp - 2) (m - 1) : ℝ) =
            (m : ℝ) * (Nat.choose (kp - 1) m : ℝ) := by exact_mod_cast hnat
        have hkp1_pos : (0 : ℝ) < ((kp - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < kp - 1)
        have hkp_le : (kp : ℝ) * (m : ℝ) ≤ 2 * ((kp - 1 : ℕ) : ℝ) ^ 2 := by
          have h1 : (kp : ℝ) = ((kp - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : kp = (kp - 1) + 1)
          have h2 : (m : ℝ) ≤ ((kp - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ kp - 1)
          have h3 : (1 : ℝ) ≤ ((kp - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ kp - 1)
          nlinarith
        have hmul : (kp : ℝ) * (((kp - 1 : ℕ) : ℝ) * (Nat.choose (kp - 2) (m - 1) : ℝ)) ^ 2 =
            (kp : ℝ) * ((m : ℝ) * (Nat.choose (kp - 1) m : ℝ)) ^ 2 := by rw [hR]
        have hstep : (kp : ℝ) * (Nat.choose (kp - 2) (m - 1) : ℝ) ^ 2 * ((kp - 1 : ℕ) : ℝ) ^ 2 ≤
            2 * (m : ℝ) * (Nat.choose (kp - 1) m : ℝ) ^ 2 * ((kp - 1 : ℕ) : ℝ) ^ 2 := by
          have hL : (kp : ℝ) * (Nat.choose (kp - 2) (m - 1) : ℝ) ^ 2 * ((kp - 1 : ℕ) : ℝ) ^ 2 =
              ((kp : ℝ) * (m : ℝ)) * ((m : ℝ) * (Nat.choose (kp - 1) m : ℝ) ^ 2) := by
            nlinarith [hmul]
          rw [hL]
          have hnn : (0 : ℝ) ≤ (m : ℝ) * (Nat.choose (kp - 1) m : ℝ) ^ 2 := by positivity
          calc ((kp : ℝ) * (m : ℝ)) * ((m : ℝ) * (Nat.choose (kp - 1) m : ℝ) ^ 2)
              ≤ (2 * ((kp - 1 : ℕ) : ℝ) ^ 2) * ((m : ℝ) * (Nat.choose (kp - 1) m : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right hkp_le hnn
            _ = 2 * (m : ℝ) * (Nat.choose (kp - 1) m : ℝ) ^ 2 * ((kp - 1 : ℕ) : ℝ) ^ 2 := by ring
        exact le_of_mul_le_mul_right hstep (pow_pos hkp1_pos 2)
      -- When clauseDeriv (C ℓ) k0 i x = 1, activeCountExcept C k0 ℓ (update x i true) = kp - 1!
      calc (coordDeriv i f x - G_m x) ^ 2
          ≤ ((kp - km : ℕ) : ℝ) * (2 * (m : ℝ) * (Nat.choose (kp - 1) m : ℝ) ^ 2) := by
            have := mul_le_mul_of_nonneg_left hN_ineq (Nat.cast_nonneg (α := ℝ) (kp - km))
            linarith
        _ = 2 * (m : ℝ) * ((∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N => i ∈ C ℓ), clauseDeriv (C ℓ) k0 i x) *
              (Nat.choose (kp - 1) m : ℝ) ^ 2) := by rw [hdiff_eq]; ring
        _ = 2 * (m : ℝ) * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N => i ∈ C ℓ),
              clauseDeriv (C ℓ) k0 i x * (Nat.choose (kp - 1) m : ℝ) ^ 2 := by rw [Finset.sum_mul]
        _ ≤ 2 * (m : ℝ) * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N => i ∈ C ℓ),
              clauseDeriv (C ℓ) k0 i x *
                ∑ s ∈ Finset.Icc m (2 * m), (4 : ℝ) ^ s *
                  (Nat.choose (activeCountExcept C k0 ℓ (Function.update x i true)) s : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => ?_) (by positivity)
            by_cases hd0 : clauseDeriv (C ℓ) k0 i x = 0
            · rw [hd0, zero_mul, zero_mul]
            · have ht : clauseGate (C ℓ) k0 (Function.update x i true) = true := by
                rw [clauseDeriv_eq_ite] at hd0
                split_ifs at hd0 with h
                · exact h.2
                · exact absurd rfl hd0
              have hexc : activeCountExcept C k0 ℓ (Function.update x i true) = kp - 1 := by
                dsimp only [activeCountExcept, kp, activeCount]
                have hmem : ℓ ∈ Finset.univ.filter (fun b : Fin N => clauseGate (C b) k0 (Function.update x i true) = true) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
                have hflt : (Finset.univ.erase ℓ).filter (fun b : Fin N => clauseGate (C b) k0 (Function.update x i true) = true) =
                    (Finset.univ.filter (fun b : Fin N => clauseGate (C b) k0 (Function.update x i true) = true)).erase ℓ := by
                  ext b; simp [and_comm]
                rw [hflt, Finset.card_erase_of_mem hmem]
              rw [hexc]
              exact mul_le_mul_of_nonneg_left (choose_sq_le_four_pow_sum (kp - 1) m)
                (clauseDeriv_nonneg (C ℓ) k0 i x)
    · -- kp ≤ m: both coordDeriv i f x and G_m x agree identically!
      have hzero : coordDeriv i f x - G_m x = 0 := by
        rw [hD_eq]; dsimp only [G_m]
        have hB_eq : ∀ k : ℕ, k ≤ m → bonferroniPoly m k = if k = 0 then 1 else 0 := by
          intro k hk
          cases k with
          | zero => simp [bonferroniPoly_zero]
          | succ k =>
            rw [if_neg (Nat.succ_ne_zero k), bonferroniPoly_succ,
              Nat.choose_eq_zero_of_lt (by omega : k < m)]; simp
        rw [hB_eq km (by omega), hB_eq kp (by omega)]; ring
      rw [hzero]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun ℓ _ =>
        mul_nonneg (clauseDeriv_nonneg (C ℓ) k0 i x)
          (Finset.sum_nonneg fun _ _ => by positivity))
  calc _ ≤ expectation (fun x => (coordDeriv i f x - G_m x) ^ 2) := hpars_sub
    _ ≤ expectation (fun x => 2 * (m : ℝ) * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N => i ∈ C ℓ),
          clauseDeriv (C ℓ) k0 i x * ∑ s ∈ Finset.Icc m (2 * m), (4 : ℝ) ^ s *
            (Nat.choose (activeCountExcept C k0 ℓ (Function.update x i true)) s : ℝ)) := expectation_mono hpt
    _ = 2 * (m : ℝ) * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N => i ∈ C ℓ),
          ∑ s ∈ Finset.Icc m (2 * m), (4 : ℝ) ^ s * expectation (fun x =>
            clauseDeriv (C ℓ) k0 i x *
              (Nat.choose (activeCountExcept C k0 ℓ (Function.update x i true)) s : ℝ)) := by
        rw [expectation_const_mul, expectation_sum]
        congr 1; refine Finset.sum_congr rfl fun ℓ _ => ?_
        simp_rw [Finset.mul_sum, expectation_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have h1 : ∀ x : Cube n,
            clauseDeriv (C ℓ) k0 i x * ((4 : ℝ) ^ s *
              (Nat.choose (activeCountExcept C k0 ℓ (Function.update x i true)) s : ℝ)) =
            (4 : ℝ) ^ s * (clauseDeriv (C ℓ) k0 i x *
              (Nat.choose (activeCountExcept C k0 ℓ (Function.update x i true)) s : ℝ)) := fun x => by ring
        simp_rw [h1, expectation_const_mul]

/-! ### Part 2: Lemma 2 — Exact Binomial Excess Identity, Hazard Bound, & Finite-`M` Tail-Shift -/

private lemma binomProb_nonneg (M j : ℕ) : 0 ≤ binomProb M j := by
  unfold binomProb; positivity

private lemma binomTailProb_nonneg (M k : ℕ) : 0 ≤ binomTailProb M k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

private lemma binomTailProb_eq_sum (M k : ℕ) :
    binomTailProb M k = ∑ j ∈ Finset.Icc k M, binomProb M j := by
  unfold binomTailProb binomProb; rw [Finset.mul_sum]

private lemma binomTailProb_le_one (M k : ℕ) : binomTailProb M k ≤ 1 := by
  unfold binomTailProb
  have hsum : ∑ j ∈ Finset.Icc k M, (Nat.choose M j : ℝ) ≤ (2 : ℝ) ^ M := by
    have h2 : ∑ j ∈ Finset.range (M + 1), (Nat.choose M j : ℝ) = (2 : ℝ) ^ M := by
      exact_mod_cast Nat.sum_range_choose M
    rw [← h2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
      rw [Finset.mem_range]; have := (Finset.mem_Icc.mp hj).2; omega) fun _ _ _ => Nat.cast_nonneg _
  calc ((2 : ℝ) ^ M)⁻¹ * ∑ j ∈ Finset.Icc k M, (Nat.choose M j : ℝ)
      ≤ ((2 : ℝ) ^ M)⁻¹ * (2 : ℝ) ^ M := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)

private lemma binomTailProb_anti (M : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    binomTailProb M k₂ ≤ binomTailProb M k₁ := by
  unfold binomTailProb
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => by rw [Finset.mem_Icc] at hj ⊢; omega) fun _ _ _ => Nat.cast_nonneg _) (by positivity)

private lemma binomProb_recurrence {M j : ℕ} (hj : j ≤ M) :
    ((M : ℝ) - (j : ℝ)) * binomProb M j = ((j + 1 : ℕ) : ℝ) * binomProb M (j + 1) := by
  unfold binomProb
  have hnat : (M - j) * Nat.choose M j = (j + 1) * Nat.choose M (j + 1) := by
    have := Nat.choose_succ_right_eq M j; linarith
  have hR : ((M : ℝ) - (j : ℝ)) * (Nat.choose M j : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.choose M (j + 1) : ℝ) := by
    have := congrArg (Nat.cast : ℕ → ℝ) hnat
    push_cast [hj] at this ⊢; exact this
  calc ((M : ℝ) - (j : ℝ)) * (((2 : ℝ) ^ M)⁻¹ * (Nat.choose M j : ℝ))
      = ((2 : ℝ) ^ M)⁻¹ * (((M : ℝ) - (j : ℝ)) * (Nat.choose M j : ℝ)) := by ring
    _ = ((2 : ℝ) ^ M)⁻¹ * (((j + 1 : ℕ) : ℝ) * (Nat.choose M (j + 1) : ℝ)) := by rw [hR]
    _ = _ := by ring

/-- **Lemma 2(1) (Exact Binomial Excess Identity):**
For all `M ≥ 1` and `1 ≤ k ≤ M`:
`(M - k + 1) p_M(k - 1) = ∑_{j = k}^M (2 j - M) p_M(j)`. -/
theorem lemma2_excess_identity {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    ((M : ℝ) - (k : ℝ) + 1) * binomProb M (k - 1) =
      ∑ j ∈ Finset.Icc k M, (2 * (j : ℝ) - (M : ℝ)) * binomProb M j := by
  have hterm : ∀ j ∈ Finset.Icc k M,
      (2 * (j : ℝ) - (M : ℝ)) * binomProb M j =
      (j : ℝ) * binomProb M j - ((j + 1 : ℕ) : ℝ) * binomProb M (j + 1) := by
    intro j hj
    rw [← binomProb_recurrence (Finset.mem_Icc.mp hj).2]; ring
  rw [Finset.sum_congr rfl hterm]
  let g : ℕ → ℝ := fun j => (j : ℝ) * binomProb M j
  have htele : ∀ a b : ℕ, a ≤ b → ∑ j ∈ Finset.Icc a b, (g j - g (j + 1)) = g a - g (b + 1) := by
    intro a b; induction b with
    | zero =>
      intro h
      have ha : a = 0 := by omega
      subst ha; simp
    | succ b ih =>
      intro h; by_cases hab : a = b + 1
      · subst hab; simp
      · have hI : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), ih (by omega)]; ring
  rw [htele k M hkM]
  have hzero : g (M + 1) = 0 := by
    dsimp only [g, binomProb]; rw [Nat.choose_eq_zero_of_lt (by omega : M < M + 1)]; simp
  rw [hzero, sub_zero]
  dsimp only [g]
  have hrec := binomProb_recurrence (M := M) (j := k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at hrec
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    have := congrArg (Nat.cast : ℕ → ℝ) (show (k - 1) + 1 = k by omega)
    push_cast at this; linarith
  rw [hk_cast] at hrec
  linarith

/-- Mean absolute deviation bound on `Bin(M, 1/2)`:
`∑_{j = ⌈M/2⌉}^M (2 j - M) p_M(j) ≤ (1/2) √M` (proved cleanly via Cauchy–Schwarz!). -/
private lemma binom_half_excess_le_sqrt (M : ℕ) :
    ∑ j ∈ Finset.Icc ((M + 1) / 2) M, (2 * (j : ℝ) - (M : ℝ)) * binomProb M j ≤
      (1 / 2 : ℝ) * Real.sqrt (M : ℝ) := by
  -- Note: ∑_{j = 0}^M |2j - M| p_M(j) = 2 * ∑_{j = ⌈M/2⌉}^M (2j - M) p_M(j),
  -- and by Cauchy–Schwarz, (∑ |2j - M| p_M(j))^2 ≤ (∑ p_M(j)) * (∑ (2j - M)^2 p_M(j)) = 1 * M!
  have hsymm :
      ∑ j ∈ Finset.range (M + 1), |(2 * (j : ℝ) - (M : ℝ))| * binomProb M j =
      2 * ∑ j ∈ Finset.Icc ((M + 1) / 2) M, (2 * (j : ℝ) - (M : ℝ)) * binomProb M j := by
    have hsplit : Finset.range (M + 1) = Finset.range ((M + 1) / 2) ∪ Finset.Icc ((M + 1) / 2) M := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range ((M + 1) / 2)) (Finset.Icc ((M + 1) / 2) M) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hR : ∑ j ∈ Finset.Icc ((M + 1) / 2) M, |2 * (j : ℝ) - (M : ℝ)| * binomProb M j =
        ∑ j ∈ Finset.Icc ((M + 1) / 2) M, (2 * (j : ℝ) - (M : ℝ)) * binomProb M j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hge : (M : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hj).1; omega : M ≤ 2 * j)
      rw [abs_of_nonneg (by linarith)]
    have hL : ∑ j ∈ Finset.range ((M + 1) / 2), |2 * (j : ℝ) - (M : ℝ)| * binomProb M j =
        ∑ j ∈ Finset.Icc ((M + 1) / 2) M, (2 * (j : ℝ) - (M : ℝ)) * binomProb M j := by
      -- Map j ∈ range ((M+1)/2) to M - j ∈ Icc (M/2 + 1) M (and if M is even, M/2 has 2j - M = 0!)
      have hmid_zero :
          ∑ j ∈ Finset.Icc ((M + 1) / 2) M, (2 * (j : ℝ) - (M : ℝ)) * binomProb M j =
          ∑ j ∈ Finset.Icc (M / 2 + 1) M, (2 * (j : ℝ) - (M : ℝ)) * binomProb M j := by
        symm
        refine Finset.sum_subset (fun j hj => by rw [Finset.mem_Icc] at hj ⊢; omega) fun j hj hnot => ?_
        rw [Finset.mem_Icc] at hj hnot
        have h2j : 2 * j = M := by omega
        have hR2 : 2 * (j : ℝ) = (M : ℝ) := by exact_mod_cast h2j
        rw [hR2, sub_self, zero_mul]
      rw [hmid_zero]
      refine Finset.sum_bij (fun j _ => M - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
      · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨M - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj; rw [Finset.mem_range] at hj
        have hjM : j ≤ M := by omega
        have hlt : 2 * (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 * j ≤ M)
        rw [abs_of_nonpos (by linarith)]
        have hcast : ((M - j : ℕ) : ℝ) = (M : ℝ) - (j : ℝ) := Nat.cast_sub hjM
        have hprob : binomProb M (M - j) = binomProb M j := by
          unfold binomProb; rw [Nat.choose_symm hjM]
        rw [hcast, hprob]; ring
    rw [hL, hR]; ring
  -- Second moment ∑_{j=0}^M (2j - M)^2 p_M(j) = M (via Cube M expectation of (∑ ±1)^2)
  have hvar : ∑ j ∈ Finset.range (M + 1), (2 * (j : ℝ) - (M : ℝ)) ^ 2 * binomProb M j = (M : ℝ) := by
    have hcube : expectation (n := M) (fun x => (∑ i : Fin M, if x i then (1 : ℝ) else -1) ^ 2) = (M : ℝ) := by
      have hsq : ∀ x : Cube M, (∑ i : Fin M, if x i then (1 : ℝ) else -1) ^ 2 =
          ∑ i : Fin M, ∑ j : Fin M, chi {i} x * chi {j} x := by
        intro x
        have h1 : ∀ i : Fin M, (if x i then (1 : ℝ) else -1) = -chi {i} x := fun i => by
          unfold chi; simp; cases x i <;> norm_num
        simp_rw [h1, Finset.sum_neg_distrib, neg_sq, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      simp_rw [hsq, expectation_sum]
      have hinner : ∀ i : Fin M, ∑ j : Fin M, expectation (fun x => chi {i} x * chi {j} x) = 1 := fun i => by
        simp_rw [chi_orthogonality]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne; rw [if_neg]; intro h; exact hne (Finset.singleton_injective h).symm
        · simp
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    conv_rhs => rw [← hcube]
    unfold expectation binomProb
    have hpull :
        ∑ j ∈ Finset.range (M + 1), (2 * (j : ℝ) - (M : ℝ)) ^ 2 * (((2 : ℝ) ^ M)⁻¹ * (Nat.choose M j : ℝ)) =
        ((2 : ℝ) ^ M)⁻¹ * ∑ j ∈ Finset.range (M + 1), (2 * (j : ℝ) - (M : ℝ)) ^ 2 * (Nat.choose M j : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull]
    congr 1
    -- Biject Cube M with Finset (Fin M) and group by cardinality j
    let eqv : Cube M ≃ Finset (Fin M) :=
      { toFun := fun x => Finset.univ.filter (fun i => x i = true)
        invFun := fun S i => decide (i ∈ S)
        left_inv := fun x => by funext i; simp
        right_inv := fun S => by ext i; simp }
    have hsum_x : ∀ x : Cube M,
        (∑ i : Fin M, if x i then (1 : ℝ) else -1) = 2 * ((eqv x).card : ℝ) - (M : ℝ) := by
      intro x
      have h1 : ∀ i : Fin M, (if x i then (1 : ℝ) else -1) = 2 * (if x i = true then (1 : ℝ) else 0) - 1 :=
        fun i => by cases x i <;> norm_num
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; rfl
    rw [Fintype.sum_equiv eqv _ (fun S => (2 * (S.card : ℝ) - (M : ℝ)) ^ 2) (fun x => by rw [hsum_x])]
    have hbi : (Finset.univ : Finset (Finset (Fin M))) =
        (Finset.range (M + 1)).biUnion (fun j => (Finset.univ : Finset (Fin M)).powersetCard j) := by
      ext S; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard, Finset.subset_univ, true_and, true_iff]
      exact ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S), rfl⟩
    rw [hbi, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hconst : ∀ S ∈ (Finset.univ : Finset (Fin M)).powersetCard j,
          (2 * (S.card : ℝ) - (M : ℝ)) ^ 2 = (2 * (j : ℝ) - (M : ℝ)) ^ 2 := fun S hS => by
        rw [(Finset.mem_powersetCard.mp hS).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    · intro j₁ _ j₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro S h1 h2
      rw [Finset.mem_powersetCard] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  have hsum1 : ∑ j ∈ Finset.range (M + 1), binomProb M j = 1 := by
    unfold binomProb; rw [← Finset.mul_sum]
    have h2 : ∑ j ∈ Finset.range (M + 1), (Nat.choose M j : ℝ) = (2 : ℝ) ^ M := by
      exact_mod_cast Nat.sum_range_choose M
    rw [h2]; exact inv_mul_cancel₀ (by positivity)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (M + 1))
    (fun j => Real.sqrt (binomProb M j))
    (fun j => Real.sqrt (binomProb M j) * |2 * (j : ℝ) - (M : ℝ)|)
  have hL : ∑ j ∈ Finset.range (M + 1),
      Real.sqrt (binomProb M j) * (Real.sqrt (binomProb M j) * |2 * (j : ℝ) - (M : ℝ)|) =
      ∑ j ∈ Finset.range (M + 1), |2 * (j : ℝ) - (M : ℝ)| * binomProb M j :=
    Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, Real.mul_self_sqrt (binomProb_nonneg M j), mul_comm]
  have hR1 : ∑ j ∈ Finset.range (M + 1), (Real.sqrt (binomProb M j)) ^ 2 = 1 := by
    rw [← hsum1]; exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (binomProb_nonneg M j)
  have hR2 : ∑ j ∈ Finset.range (M + 1), (Real.sqrt (binomProb M j) * |2 * (j : ℝ) - (M : ℝ)|) ^ 2 = (M : ℝ) := by
    calc ∑ j ∈ Finset.range (M + 1), (Real.sqrt (binomProb M j) * |2 * (j : ℝ) - (M : ℝ)|) ^ 2
        = ∑ j ∈ Finset.range (M + 1), (2 * (j : ℝ) - (M : ℝ)) ^ 2 * binomProb M j :=
          Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (binomProb_nonneg M j), sq_abs, mul_comm]
      _ = (M : ℝ) := hvar
  rw [hL, hR1, hR2, one_mul, hsymm] at hcs
  have hnn : 0 ≤ ∑ j ∈ Finset.Icc ((M + 1) / 2) M, (2 * (j : ℝ) - (M : ℝ)) * binomProb M j :=
    Finset.sum_nonneg fun j hj => mul_nonneg (by
      have : M ≤ 2 * j := by have := (Finset.mem_Icc.mp hj).1; omega
      have hR : (M : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast this
      linarith) (binomProb_nonneg M j)
  have hsq : (2 * ∑ j ∈ Finset.Icc ((M + 1) / 2) M, (2 * (j : ℝ) - (M : ℝ)) * binomProb M j) ^ 2 ≤
      (Real.sqrt (M : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; exact hcs
  nlinarith [Real.sqrt_nonneg (M : ℝ)]

/-- Tail probability at `k = ⌈M/2⌉` is `≥ 1/2`. -/
private lemma binomTailProb_half_ge (M : ℕ) : (1 / 2 : ℝ) ≤ binomTailProb M ((M + 1) / 2) := by
  by_cases hM0 : M = 0
  · subst hM0; simp [binomTailProb]; norm_num
  · unfold binomTailProb
    have hsymm :
        ∑ j ∈ Finset.Icc ((M + 1) / 2) M, (Nat.choose M j : ℝ) =
        ∑ j ∈ Finset.Icc 0 (M / 2), (Nat.choose M j : ℝ) := by
      refine Finset.sum_bij (fun j _ => M - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro a ha; rw [Finset.mem_Icc] at ha
        exact ⟨M - a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact_mod_cast (Nat.choose_symm hj.2).symm
    have hcov : Finset.range (M + 1) ⊆ Finset.Icc 0 (M / 2) ∪ Finset.Icc ((M + 1) / 2) M := by
      intro j hj; rw [Finset.mem_range] at hj
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]; omega
    have h2 : ∑ j ∈ Finset.range (M + 1), (Nat.choose M j : ℝ) = (2 : ℝ) ^ M := by
      exact_mod_cast Nat.sum_range_choose M
    have hunion_le :
        ∑ j ∈ Finset.Icc 0 (M / 2) ∪ Finset.Icc ((M + 1) / 2) M, (Nat.choose M j : ℝ) ≤
        ∑ j ∈ Finset.Icc 0 (M / 2), (Nat.choose M j : ℝ) +
        ∑ j ∈ Finset.Icc ((M + 1) / 2) M, (Nat.choose M j : ℝ) := by
      have hiu := Finset.sum_union_inter (s₁ := Finset.Icc 0 (M / 2))
        (s₂ := Finset.Icc ((M + 1) / 2) M) (f := fun j => (Nat.choose M j : ℝ))
      have hnn : 0 ≤ ∑ j ∈ Finset.Icc 0 (M / 2) ∩ Finset.Icc ((M + 1) / 2) M, (Nat.choose M j : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      linarith
    have hle := (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => Nat.cast_nonneg _).trans hunion_le
    rw [h2, ← hsymm] at hle
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    rw [inv_mul_eq_div, div_le_div_iff₀ (by norm_num) h2pos]; linarith

/-- Monotonicity of conditional overshoot `E(k)` in `k` (via Chebyshev sum inequality). -/
private lemma binom_overshoot_anti {M : ℕ} :
    ∀ k : ℕ, k + 1 ≤ M →
      (∑ j ∈ Finset.Icc (k + 1) M, (2 * (j : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) * binomProb M j) *
        binomTailProb M k ≤
      (∑ j ∈ Finset.Icc k M, (2 * (j : ℝ) - 2 * (k : ℝ)) * binomProb M j) *
        binomTailProb M (k + 1) := by
  intro k hk
  rw [binomTailProb_eq_sum, binomTailProb_eq_sum]
  -- Reindex both sides by d = j - (k + 1) and d' = j - k
  have h1 : ∀ a : ℕ, a ≤ M →
      ∑ j ∈ Finset.Icc a M, (2 * (j : ℝ) - 2 * (a : ℝ)) * binomProb M j =
      2 * ∑ d ∈ Finset.range (M - a + 1), (d : ℝ) * binomProb M (a + d) := by
    intro a ha
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => j - a) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro d hd; rw [Finset.mem_range] at hd
      exact ⟨a + d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj
      have hja : a + (j - a) = j := by omega
      have hcast : ((j - a : ℕ) : ℝ) = (j : ℝ) - (a : ℝ) := Nat.cast_sub hj.1
      rw [hja, hcast]; ring
  have h2 : ∀ a : ℕ, a ≤ M →
      ∑ j ∈ Finset.Icc a M, binomProb M j = ∑ d ∈ Finset.range (M - a + 1), binomProb M (a + d) := by
    intro a ha
    refine Finset.sum_bij (fun j _ => j - a) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro d hd; rw [Finset.mem_range] at hd
      exact ⟨a + d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [show a + (j - a) = j by omega]
  rw [h1 (k + 1) hk, h1 k (by omega), h2 k (by omega), h2 (k + 1) hk]
  set L := M - (k + 1) + 1
  have hL_succ : M - k + 1 = L + 1 := by omega
  rw [hL_succ]
  -- Drop common factor 2 and split range (L + 1) = range L ∪ {L}
  suffices hcore :
      (∑ d ∈ Finset.range L, (d : ℝ) * binomProb M (k + 1 + d)) *
        (∑ e ∈ Finset.range (L + 1), binomProb M (k + e)) ≤
      (∑ e ∈ Finset.range (L + 1), (e : ℝ) * binomProb M (k + e)) *
        (∑ d ∈ Finset.range L, binomProb M (k + 1 + d)) by linarith
  -- Split off e = L on both sides (since d < L for all d ∈ range L!)
  rw [Finset.sum_range_succ (fun e => binomProb M (k + e)),
      Finset.sum_range_succ (fun e => (e : ℝ) * binomProb M (k + e)), mul_add, add_mul]
  have htop :
      (∑ d ∈ Finset.range L, (d : ℝ) * binomProb M (k + 1 + d)) * binomProb M (k + L) ≤
      ((L : ℝ) * binomProb M (k + L)) * (∑ d ∈ Finset.range L, binomProb M (k + 1 + d)) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hdL : (d : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Finset.mem_range.mp hd).le
    have hnn : 0 ≤ binomProb M (k + 1 + d) * binomProb M (k + L) :=
      mul_nonneg (binomProb_nonneg _ _) (binomProb_nonneg _ _)
    nlinarith
  -- Chebyshev inequality on range L × range L:
  -- 2 * (RHS - LHS) = ∑_{d, e < L} (e - d) * (p(k+1+d) p(k+e) - p(k+1+e) p(k+d)) ≥ 0!
  have hmain :
      (∑ d ∈ Finset.range L, (d : ℝ) * binomProb M (k + 1 + d)) *
        (∑ e ∈ Finset.range L, binomProb M (k + e)) ≤
      (∑ e ∈ Finset.range L, (e : ℝ) * binomProb M (k + e)) *
        (∑ d ∈ Finset.range L, binomProb M (k + 1 + d)) := by
    have hpair : ∀ d ∈ Finset.range L, ∀ e ∈ Finset.range L,
        0 ≤ ((e : ℝ) - (d : ℝ)) *
          (binomProb M (k + 1 + d) * binomProb M (k + e) -
           binomProb M (k + 1 + e) * binomProb M (k + d)) := by
      intro d hd e he
      rw [Finset.mem_range] at hd he
      have hrec_d := binomProb_recurrence (M := M) (j := k + d) (by omega)
      have hrec_e := binomProb_recurrence (M := M) (j := k + e) (by omega)
      rw [show k + d + 1 = k + 1 + d by omega] at hrec_d
      rw [show k + e + 1 = k + 1 + e by omega] at hrec_e
      have hpos : (0 : ℝ) < ((k + d + 1 : ℕ) : ℝ) * ((k + e + 1 : ℕ) : ℝ) := by positivity
      -- Multiply by (k+d+1)(k+e+1) > 0:
      have hmul_eq :
          ((k + d + 1 : ℕ) : ℝ) * ((k + e + 1 : ℕ) : ℝ) *
            (binomProb M (k + 1 + d) * binomProb M (k + e) -
             binomProb M (k + 1 + e) * binomProb M (k + d)) =
          ((e : ℝ) - (d : ℝ)) * ((M : ℝ) + 1) * (binomProb M (k + d) * binomProb M (k + e)) := by
        push_cast at hrec_d hrec_e ⊢
        have hsub1 : ((k : ℝ) + (d : ℝ) + 1) * ((k : ℝ) + (e : ℝ) + 1) *
            (binomProb M (k + 1 + d) * binomProb M (k + e)) =
            ((M : ℝ) - ((k : ℝ) + (d : ℝ))) * ((k : ℝ) + (e : ℝ) + 1) *
              (binomProb M (k + d) * binomProb M (k + e)) := by
          calc _ = (((k : ℝ) + 1 + (d : ℝ)) * binomProb M (k + 1 + d)) *
                    (((k : ℝ) + (e : ℝ) + 1) * binomProb M (k + e)) := by ring
            _ = (((M : ℝ) - ((k : ℝ) + (d : ℝ))) * binomProb M (k + d)) *
                    (((k : ℝ) + (e : ℝ) + 1) * binomProb M (k + e)) := by rw [← hrec_d]
            _ = _ := by ring
        have hsub2 : ((k : ℝ) + (d : ℝ) + 1) * ((k : ℝ) + (e : ℝ) + 1) *
            (binomProb M (k + 1 + e) * binomProb M (k + d)) =
            ((M : ℝ) - ((k : ℝ) + (e : ℝ))) * ((k : ℝ) + (d : ℝ) + 1) *
              (binomProb M (k + d) * binomProb M (k + e)) := by
          calc _ = (((k : ℝ) + 1 + (e : ℝ)) * binomProb M (k + 1 + e)) *
                    (((k : ℝ) + (d : ℝ) + 1) * binomProb M (k + d)) := by ring
            _ = (((M : ℝ) - ((k : ℝ) + (e : ℝ))) * binomProb M (k + e)) *
                    (((k : ℝ) + (d : ℝ) + 1) * binomProb M (k + d)) := by rw [← hrec_e]
            _ = _ := by ring
        calc _ = ((k : ℝ) + (d : ℝ) + 1) * ((k : ℝ) + (e : ℝ) + 1) *
                  (binomProb M (k + 1 + d) * binomProb M (k + e)) -
                 ((k : ℝ) + (d : ℝ) + 1) * ((k : ℝ) + (e : ℝ) + 1) *
                  (binomProb M (k + 1 + e) * binomProb M (k + d)) := by ring
          _ = ((M : ℝ) - ((k : ℝ) + (d : ℝ))) * ((k : ℝ) + (e : ℝ) + 1) *
                (binomProb M (k + d) * binomProb M (k + e)) -
              ((M : ℝ) - ((k : ℝ) + (e : ℝ))) * ((k : ℝ) + (d : ℝ) + 1) *
                (binomProb M (k + d) * binomProb M (k + e)) := by rw [hsub1, hsub2]
          _ = _ := by ring
      have hprod_nn :
          0 ≤ ((k + d + 1 : ℕ) : ℝ) * ((k + e + 1 : ℕ) : ℝ) *
            (((e : ℝ) - (d : ℝ)) *
              (binomProb M (k + 1 + d) * binomProb M (k + e) -
               binomProb M (k + 1 + e) * binomProb M (k + d))) := by
        have h1 :
            ((k + d + 1 : ℕ) : ℝ) * ((k + e + 1 : ℕ) : ℝ) *
              (((e : ℝ) - (d : ℝ)) *
                (binomProb M (k + 1 + d) * binomProb M (k + e) -
                 binomProb M (k + 1 + e) * binomProb M (k + d))) =
            ((e : ℝ) - (d : ℝ)) ^ 2 * ((M : ℝ) + 1) *
              (binomProb M (k + d) * binomProb M (k + e)) := by
          calc _ = ((e : ℝ) - (d : ℝ)) * (((k + d + 1 : ℕ) : ℝ) * ((k + e + 1 : ℕ) : ℝ) *
                (binomProb M (k + 1 + d) * binomProb M (k + e) -
                 binomProb M (k + 1 + e) * binomProb M (k + d))) := by ring
            _ = _ := by rw [hmul_eq]; ring
        rw [h1]
        exact mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity))
          (mul_nonneg (binomProb_nonneg _ _) (binomProb_nonneg _ _))
      exact nonneg_of_mul_nonneg_right hprod_nn hpos
    have hsum_nn : 0 ≤ ∑ d ∈ Finset.range L, ∑ e ∈ Finset.range L,
        ((e : ℝ) - (d : ℝ)) *
          (binomProb M (k + 1 + d) * binomProb M (k + e) -
           binomProb M (k + 1 + e) * binomProb M (k + d)) :=
      Finset.sum_nonneg fun d hd => Finset.sum_nonneg fun e he => hpair d hd e he
    have hsum_id :
        ∑ d ∈ Finset.range L, ∑ e ∈ Finset.range L,
          ((e : ℝ) - (d : ℝ)) *
            (binomProb M (k + 1 + d) * binomProb M (k + e) -
             binomProb M (k + 1 + e) * binomProb M (k + d)) =
        2 * ((∑ e ∈ Finset.range L, (e : ℝ) * binomProb M (k + e)) *
              (∑ d ∈ Finset.range L, binomProb M (k + 1 + d)) -
             (∑ d ∈ Finset.range L, (d : ℝ) * binomProb M (k + 1 + d)) *
              (∑ e ∈ Finset.range L, binomProb M (k + e))) := by
      have hexp : ∀ d e : ℕ,
          ((e : ℝ) - (d : ℝ)) *
            (binomProb M (k + 1 + d) * binomProb M (k + e) -
             binomProb M (k + 1 + e) * binomProb M (k + d)) =
          (binomProb M (k + 1 + d) * ((e : ℝ) * binomProb M (k + e)) +
           ((d : ℝ) * binomProb M (k + d)) * binomProb M (k + 1 + e)) -
          (((d : ℝ) * binomProb M (k + 1 + d)) * binomProb M (k + e) +
           binomProb M (k + d) * ((e : ℝ) * binomProb M (k + 1 + e))) := fun d e => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hA : ∑ d ∈ Finset.range L, ∑ e ∈ Finset.range L,
          binomProb M (k + 1 + d) * ((e : ℝ) * binomProb M (k + e)) =
          (∑ d ∈ Finset.range L, binomProb M (k + 1 + d)) *
            (∑ e ∈ Finset.range L, (e : ℝ) * binomProb M (k + e)) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hB : ∑ d ∈ Finset.range L, ∑ e ∈ Finset.range L,
          ((d : ℝ) * binomProb M (k + d)) * binomProb M (k + 1 + e) =
          (∑ d ∈ Finset.range L, (d : ℝ) * binomProb M (k + d)) *
            (∑ e ∈ Finset.range L, binomProb M (k + 1 + e)) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hC : ∑ d ∈ Finset.range L, ∑ e ∈ Finset.range L,
          ((d : ℝ) * binomProb M (k + 1 + d)) * binomProb M (k + e) =
          (∑ d ∈ Finset.range L, (d : ℝ) * binomProb M (k + 1 + d)) *
            (∑ e ∈ Finset.range L, binomProb M (k + e)) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hD : ∑ d ∈ Finset.range L, ∑ e ∈ Finset.range L,
          binomProb M (k + d) * ((e : ℝ) * binomProb M (k + 1 + e)) =
          (∑ d ∈ Finset.range L, binomProb M (k + d)) *
            (∑ e ∈ Finset.range L, (e : ℝ) * binomProb M (k + 1 + e)) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [hA, hB, hC, hD]; ring
    linarith
  linarith

/-- **Lemma 2(2) (Sharp Hazard Bound):**
For all `M_r ≥ 1` and `⌈M_r / 2⌉ ≤ k ≤ ⌊3 M_r / 4⌋` (with `a = 2k - M_r`):
`p_{M_r}(k - 1) / T_{M_r}(k) ≤ (a + √M_r) / (M_r - k + 1) ≤ 4 (a + √M_r) / M_r`. -/
theorem lemma2_hazard_bound {M_r k : ℕ} (hM : 1 ≤ M_r) (hk_lo : (M_r + 1) / 2 ≤ k) (hk_hi : 4 * k ≤ 3 * M_r) :
    binomProb M_r (k - 1) / binomTailProb M_r k ≤
      4 * ((2 * (k : ℝ) - (M_r : ℝ)) + Real.sqrt (M_r : ℝ)) / (M_r : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have hkM : k ≤ M_r := by omega
  have hT_pos : 0 < binomTailProb M_r k := by
    rw [binomTailProb_eq_sum]
    have hpos : 0 < binomProb M_r k := by
      unfold binomProb; exact mul_pos (by positivity) (by exact_mod_cast Nat.choose_pos hkM)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun j => binomProb M_r j)
      (fun _ _ => binomProb_nonneg _ _) (Finset.mem_Icc.mpr ⟨le_rfl, hkM⟩))
  -- By iterated binom_overshoot_anti, E(k) ≤ E(⌈M_r/2⌉) ≤ √M_r
  have hE_le :
      (∑ j ∈ Finset.Icc k M_r, (2 * (j : ℝ) - 2 * (k : ℝ)) * binomProb M_r j) / binomTailProb M_r k ≤
      Real.sqrt (M_r : ℝ) := by
    have hmono : ∀ a b : ℕ, (M_r + 1) / 2 ≤ a → a ≤ b → b ≤ M_r →
        (∑ j ∈ Finset.Icc b M_r, (2 * (j : ℝ) - 2 * (b : ℝ)) * binomProb M_r j) / binomTailProb M_r b ≤
        (∑ j ∈ Finset.Icc a M_r, (2 * (j : ℝ) - 2 * (a : ℝ)) * binomProb M_r j) / binomTailProb M_r a := by
      intro a b ha hab hbM
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; exact le_rfl
      | succ b ih =>
        by_cases hEq : a = b + 1
        · subst hEq; exact le_rfl
        · have hab' : a ≤ b := by omega
          have hTb_pos : 0 < binomTailProb M_r b := by
            rw [binomTailProb_eq_sum]
            exact lt_of_lt_of_le (mul_pos (by positivity) (by exact_mod_cast Nat.choose_pos (by omega : b ≤ M_r)))
              (Finset.single_le_sum (fun _ _ => binomProb_nonneg _ _) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
          have hTb1_pos : 0 < binomTailProb M_r (b + 1) := by
            rw [binomTailProb_eq_sum]
            exact lt_of_lt_of_le (mul_pos (by positivity) (by exact_mod_cast Nat.choose_pos hbM))
              (Finset.single_le_sum (fun _ _ => binomProb_nonneg _ _) (Finset.mem_Icc.mpr ⟨le_rfl, hbM⟩))
          have hstep :
              (∑ j ∈ Finset.Icc (b + 1) M_r, (2 * (j : ℝ) - 2 * ((b + 1 : ℕ) : ℝ)) * binomProb M_r j) /
                binomTailProb M_r (b + 1) ≤
              (∑ j ∈ Finset.Icc b M_r, (2 * (j : ℝ) - 2 * (b : ℝ)) * binomProb M_r j) /
                binomTailProb M_r b := by
            rw [div_le_div_iff₀ hTb1_pos hTb_pos]; exact binom_overshoot_anti b hbM
          exact hstep.trans (ih hab' (by omega))
    have h1 := hmono ((M_r + 1) / 2) k le_rfl hk_lo hkM
    have hT0 : (1 / 2 : ℝ) ≤ binomTailProb M_r ((M_r + 1) / 2) := binomTailProb_half_ge M_r
    have hnum_le :
        ∑ j ∈ Finset.Icc ((M_r + 1) / 2) M_r,
          (2 * (j : ℝ) - 2 * (((M_r + 1) / 2 : ℕ) : ℝ)) * binomProb M_r j ≤
        (1 / 2 : ℝ) * Real.sqrt (M_r : ℝ) := by
      refine (Finset.sum_le_sum fun j _ => ?_).trans (binom_half_excess_le_sqrt M_r)
      have hge : (M_r : ℝ) ≤ 2 * (((M_r + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : M_r ≤ 2 * ((M_r + 1) / 2))
      exact mul_le_mul_of_nonneg_right (by linarith) (binomProb_nonneg M_r j)
    have hbase :
        (∑ j ∈ Finset.Icc ((M_r + 1) / 2) M_r,
          (2 * (j : ℝ) - 2 * (((M_r + 1) / 2 : ℕ) : ℝ)) * binomProb M_r j) /
          binomTailProb M_r ((M_r + 1) / 2) ≤ Real.sqrt (M_r : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.sqrt_nonneg (M_r : ℝ)]
    exact h1.trans hbase
  -- Combine with Lemma 2(1): (M_r - k + 1) p(k-1) / T(k) = (2k - M_r) + E(k) ≤ (2k - M_r) + √M_r
  have hex := lemma2_excess_identity hk1 hkM
  have hsplit_ex :
      ∑ j ∈ Finset.Icc k M_r, (2 * (j : ℝ) - (M_r : ℝ)) * binomProb M_r j =
      (2 * (k : ℝ) - (M_r : ℝ)) * binomTailProb M_r k +
      ∑ j ∈ Finset.Icc k M_r, (2 * (j : ℝ) - 2 * (k : ℝ)) * binomProb M_r j := by
    rw [binomTailProb_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hnum : ((M_r : ℝ) - (k : ℝ) + 1) * (binomProb M_r (k - 1) / binomTailProb M_r k) ≤
      (2 * (k : ℝ) - (M_r : ℝ)) + Real.sqrt (M_r : ℝ) := by
    have h1 : ((M_r : ℝ) - (k : ℝ) + 1) * (binomProb M_r (k - 1) / binomTailProb M_r k) =
        (2 * (k : ℝ) - (M_r : ℝ)) +
        (∑ j ∈ Finset.Icc k M_r, (2 * (j : ℝ) - 2 * (k : ℝ)) * binomProb M_r j) / binomTailProb M_r k := by
      rw [← mul_div_assoc, hex, hsplit_ex, add_div, mul_div_cancel_right₀ _ hT_pos.ne']
    linarith
  have hden_ge : (M_r : ℝ) / 4 ≤ (M_r : ℝ) - (k : ℝ) + 1 := by
    have : 4 * (k : ℝ) ≤ 3 * (M_r : ℝ) := by exact_mod_cast hk_hi
    linarith
  have hM_pos : (0 : ℝ) < (M_r : ℝ) := by exact_mod_cast hM
  have hR_nn : 0 ≤ binomProb M_r (k - 1) / binomTailProb M_r k :=
    div_nonneg (binomProb_nonneg _ _) hT_pos.le
  rw [le_div_iff₀ hM_pos]
  nlinarith

/-- Log-concavity: hazard ratio `R(k) = p(k - 1) / T(k)` is increasing in `k ∈ [1, M_r]`. -/
private lemma binom_hazard_mono {M_r : ℕ} {k₁ k₂ : ℕ} (hk1 : 1 ≤ k₁) (hle : k₁ ≤ k₂) (hk2 : k₂ ≤ M_r) :
    binomProb M_r (k₁ - 1) / binomTailProb M_r k₁ ≤
      binomProb M_r (k₂ - 1) / binomTailProb M_r k₂ := by
  have hstep : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ M_r →
      binomProb M_r (k - 1) / binomTailProb M_r k ≤
      binomProb M_r k / binomTailProb M_r (k + 1) := by
    intro k hk hkm
    have hT1_pos : 0 < binomTailProb M_r k := by
      rw [binomTailProb_eq_sum]
      exact lt_of_lt_of_le (mul_pos (by positivity) (by exact_mod_cast Nat.choose_pos (by omega : k ≤ M_r)))
        (Finset.single_le_sum (fun _ _ => binomProb_nonneg _ _) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
    have hT2_pos : 0 < binomTailProb M_r (k + 1) := by
      rw [binomTailProb_eq_sum]
      exact lt_of_lt_of_le (mul_pos (by positivity) (by exact_mod_cast Nat.choose_pos hkm))
        (Finset.single_le_sum (fun _ _ => binomProb_nonneg _ _) (Finset.mem_Icc.mpr ⟨le_rfl, hkm⟩))
    rw [div_le_div_iff₀ hT1_pos hT2_pos, binomTailProb_eq_sum, binomTailProb_eq_sum,
      Finset.mul_sum, Finset.mul_sum]
    have hreidx : ∑ j ∈ Finset.Icc (k + 1) M_r, binomProb M_r (k - 1) * binomProb M_r j =
        ∑ d ∈ Finset.range (M_r - k), binomProb M_r (k - 1) * binomProb M_r (k + 1 + d) := by
      refine Finset.sum_bij (fun j _ => j - (k + 1)) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro d hd; rw [Finset.mem_range] at hd
        exact ⟨k + 1 + d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [show k + 1 + (j - (k + 1)) = j by omega]
    have hsub : ∑ d ∈ Finset.range (M_r - k), binomProb M_r k * binomProb M_r (k + d) ≤
        ∑ j ∈ Finset.Icc k M_r, binomProb M_r k * binomProb M_r j := by
      have heq : ∑ d ∈ Finset.range (M_r - k), binomProb M_r k * binomProb M_r (k + d) =
          ∑ j ∈ Finset.Ico k M_r, binomProb M_r k * binomProb M_r j := by
        refine Finset.sum_bij (fun d _ => k + d) ?_ ?_ ?_ ?_
        · intro d hd; rw [Finset.mem_range] at hd; rw [Finset.mem_Ico]; omega
        · intro _ _ _ _ h; omega
        · intro j hj; rw [Finset.mem_Ico] at hj
          exact ⟨j - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by rw [Finset.mem_Ico] at hj; rw [Finset.mem_Icc]; omega)
        fun _ _ _ => mul_nonneg (binomProb_nonneg _ _) (binomProb_nonneg _ _)
    rw [hreidx]
    refine (Finset.sum_le_sum fun d hd => ?_).trans hsub
    rw [Finset.mem_range] at hd
    have hr1 := binomProb_recurrence (M := M_r) (j := k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hr1
    have hr2 := binomProb_recurrence (M := M_r) (j := k + d) (by omega)
    rw [show k + d + 1 = k + 1 + d by omega] at hr2
    have hpos : (0 : ℝ) < ((M_r : ℝ) - ((k - 1 : ℕ) : ℝ)) * ((k + d + 1 : ℕ) : ℝ) := by
      have h1 : (k - 1 : ℝ) < (M_r : ℝ) := by exact_mod_cast (by omega : k - 1 < M_r)
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        have := congrArg (Nat.cast : ℕ → ℝ) (show (k - 1) + 1 = k by omega)
        push_cast at this; linarith
      rw [hcast]; exact mul_pos (by linarith) (by positivity)
    have hmul :
        ((M_r : ℝ) - ((k - 1 : ℕ) : ℝ)) * ((k + d + 1 : ℕ) : ℝ) *
          (binomProb M_r (k - 1) * binomProb M_r (k + 1 + d)) ≤
        ((M_r : ℝ) - ((k - 1 : ℕ) : ℝ)) * ((k + d + 1 : ℕ) : ℝ) *
          (binomProb M_r k * binomProb M_r (k + d)) := by
      have hL : ((M_r : ℝ) - ((k - 1 : ℕ) : ℝ)) * ((k + d + 1 : ℕ) : ℝ) *
          (binomProb M_r (k - 1) * binomProb M_r (k + 1 + d)) =
          (k : ℝ) * ((M_r : ℝ) - ((k + d : ℕ) : ℝ)) * (binomProb M_r k * binomProb M_r (k + d)) := by
        calc _ = (((M_r : ℝ) - ((k - 1 : ℕ) : ℝ)) * binomProb M_r (k - 1)) *
                  (((k + 1 + d : ℕ) : ℝ) * binomProb M_r (k + 1 + d)) := by
                    rw [show k + 1 + d = k + d + 1 by omega]; ring
          _ = ((k : ℝ) * binomProb M_r k) *
                (((M_r : ℝ) - ((k + d : ℕ) : ℝ)) * binomProb M_r (k + d)) := by rw [hr1, ← hr2]
          _ = _ := by ring
      rw [hL]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (binomProb_nonneg _ _) (binomProb_nonneg _ _))
      have hcast1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        have := congrArg (Nat.cast : ℕ → ℝ) (show (k - 1) + 1 = k by omega)
        push_cast at this; linarith
      rw [hcast1]; push_cast; nlinarith
    exact le_of_mul_le_mul_left hmul hpos
  induction k₂ with
  | zero => omega
  | succ k₂ ih =>
    by_cases hEq : k₁ = k₂ + 1
    · subst hEq; exact le_rfl
    · have h1 := ih (by omega) (by omega)
      have h2 := hstep k₂ (by omega) hk2
      rw [Nat.add_sub_cancel]
      exact h1.trans h2

/-- **Lemma 2(3) (Finite-`M` Tail-Shift with `C₁ = 4`):**
For all `M ≥ 2`, `t ≤ M / 4` with `t % 2 = M % 2` (`k0 = (M + t) / 2`), `r0 ≤ M / 2`
(`M_r = M - r0`), and any `w_R ≤ r0` (with signed sum `y = 2 * w_R - r0`):
`binomTailProb M_r (k0 - w_R) ≤ 2 * binomTailProb M k0 * exp(4 * (t + √M) / M * max (2 w_R - r0) 0)`. -/
theorem lemma2_tail_shift {M t r0 w_R : ℕ} (hM : 2 ≤ M)
    (ht_le : 4 * t ≤ M) (ht_par : t % 2 = M % 2) (hr0 : 2 * r0 ≤ M) (hwR : w_R ≤ r0) :
    let k0 := (M + t) / 2
    let M_r := M - r0
    let y : ℝ := 2 * (w_R : ℝ) - (r0 : ℝ)
    binomTailProb M_r (k0 - w_R) ≤
      2 * binomTailProb M k0 * Real.exp (4 * ((t : ℝ) + Real.sqrt (M : ℝ)) / (M : ℝ) * max y 0) := by
  intro k0 M_r y
  have h2k0 : 2 * k0 = M + t := by omega
  have hMr_ge : M ≤ 2 * M_r := by omega
  have hMr1 : 1 ≤ M_r := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMr_pos : (0 : ℝ) < (M_r : ℝ) := by exact_mod_cast hMr1
  -- Case t = 0: 2 * binomTailProb M k0 ≥ 1, trivial!
  by_cases ht0 : t = 0
  · have hk0_half : k0 = (M + 1) / 2 := by omega
    have hq_ge : (1 / 2 : ℝ) ≤ binomTailProb M k0 := by rw [hk0_half]; exact binomTailProb_half_ge M
    have hexp_ge1 : 1 ≤ Real.exp (4 * ((t : ℝ) + Real.sqrt (M : ℝ)) / (M : ℝ) * max y 0) :=
      Real.one_le_exp (mul_nonneg (by positivity) (le_max_right _ _))
    have h1 : 1 ≤ 2 * binomTailProb M k0 * Real.exp (4 * ((t : ℝ) + Real.sqrt (M : ℝ)) / (M : ℝ) * max y 0) := by
      nlinarith
    exact (binomTailProb_le_one M_r (k0 - w_R)).trans h1
  · -- Case t ≥ 1: set k_star = (M_r + t) / 2, prove T_{M_r}(k_star) ≤ 2 q via Vandermonde!
    let k_star : ℕ := (M_r + t) / 2
    have hTstar_le : binomTailProb M_r k_star ≤ 2 * binomTailProb M k0 := by
      -- Independent sum S_M = S_{M_r} + S_{r0}:
      -- If a ≥ k_star and b ≥ (r0 + 1) / 2, then a + b ≥ k0!
      have hadd_ge : ∀ a b : ℕ, k_star ≤ a → (r0 + 1) / 2 ≤ b → k0 ≤ a + b := by
        intro a b ha hb; omega
      have hconv :
          binomTailProb M_r k_star * binomTailProb r0 ((r0 + 1) / 2) ≤ binomTailProb M k0 := by
        unfold binomTailProb
        have hpow : (2 : ℝ) ^ M = (2 : ℝ) ^ M_r * (2 : ℝ) ^ r0 := by rw [← pow_add]; congr 1; omega
        rw [hpow, mul_inv]
        have hprod :
            (((2 : ℝ) ^ M_r)⁻¹ * ∑ a ∈ Finset.Icc k_star M_r, (Nat.choose M_r a : ℝ)) *
            (((2 : ℝ) ^ r0)⁻¹ * ∑ b ∈ Finset.Icc ((r0 + 1) / 2) r0, (Nat.choose r0 b : ℝ)) =
            (((2 : ℝ) ^ M_r)⁻¹ * ((2 : ℝ) ^ r0)⁻¹) *
            ∑ j ∈ Finset.Icc k0 M,
              ∑ p ∈ (Finset.antidiagonal j).filter (fun p => k_star ≤ p.1 ∧ p.1 ≤ M_r ∧ (r0 + 1) / 2 ≤ p.2 ∧ p.2 ≤ r0),
                (Nat.choose M_r p.1 : ℝ) * (Nat.choose r0 p.2 : ℝ) := by
          have hsum_eq :
              (∑ a ∈ Finset.Icc k_star M_r, (Nat.choose M_r a : ℝ)) *
              (∑ b ∈ Finset.Icc ((r0 + 1) / 2) r0, (Nat.choose r0 b : ℝ)) =
              ∑ j ∈ Finset.Icc k0 M,
                ∑ p ∈ (Finset.antidiagonal j).filter (fun p => k_star ≤ p.1 ∧ p.1 ≤ M_r ∧ (r0 + 1) / 2 ≤ p.2 ∧ p.2 ≤ r0),
                  (Nat.choose M_r p.1 : ℝ) * (Nat.choose r0 p.2 : ℝ) := by
            rw [Finset.sum_mul_sum, ← Finset.sum_product']
            have hbi :
                (Finset.Icc k_star M_r) ×ˢ (Finset.Icc ((r0 + 1) / 2) r0) =
                (Finset.Icc k0 M).biUnion (fun j =>
                  (Finset.antidiagonal j).filter (fun p => k_star ≤ p.1 ∧ p.1 ≤ M_r ∧ (r0 + 1) / 2 ≤ p.2 ∧ p.2 ≤ r0)) := by
              ext ⟨a, b⟩
              simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_filter,
                Finset.mem_antidiagonal]
              constructor
              · rintro ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
                exact ⟨a + b, ⟨hadd_ge a b ha1 hb1, by omega⟩, rfl, ha1, ha2, hb1, hb2⟩
              · rintro ⟨j, _, _, ha1, ha2, hb1, hb2⟩; exact ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
            rw [hbi, Finset.sum_biUnion]
            intro j₁ _ j₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
            rw [Finset.mem_filter, Finset.mem_antidiagonal] at h1 h2
            exact hne (h1.1.symm.trans h2.1)
          calc (((2 : ℝ) ^ M_r)⁻¹ * ∑ a ∈ Finset.Icc k_star M_r, (Nat.choose M_r a : ℝ)) *
                (((2 : ℝ) ^ r0)⁻¹ * ∑ b ∈ Finset.Icc ((r0 + 1) / 2) r0, (Nat.choose r0 b : ℝ))
              = (((2 : ℝ) ^ M_r)⁻¹ * ((2 : ℝ) ^ r0)⁻¹) *
                ((∑ a ∈ Finset.Icc k_star M_r, (Nat.choose M_r a : ℝ)) *
                 (∑ b ∈ Finset.Icc ((r0 + 1) / 2) r0, (Nat.choose r0 b : ℝ))) := by ring
            _ = _ := by rw [hsum_eq]
        rw [hprod]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
        have hv : (Nat.choose M j : ℝ) = ∑ p ∈ Finset.antidiagonal j,
            (Nat.choose M_r p.1 : ℝ) * (Nat.choose r0 p.2 : ℝ) := by
          have := Nat.add_choose_eq M_r r0 j
          rw [show M_r + r0 = M by omega] at this
          exact_mod_cast this
        rw [hv]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      have hhalf : (1 / 2 : ℝ) ≤ binomTailProb r0 ((r0 + 1) / 2) := binomTailProb_half_ge r0
      nlinarith [binomTailProb_nonneg M_r k_star]
    -- Case k_star ≤ k0 - w_R (which includes all y ≤ 0!):
    by_cases hle_k : k_star ≤ k0 - w_R
    · have hexp_ge1 : 1 ≤ Real.exp (4 * ((t : ℝ) + Real.sqrt (M : ℝ)) / (M : ℝ) * max y 0) :=
        Real.one_le_exp (mul_nonneg (by positivity) (le_max_right _ _))
      calc binomTailProb M_r (k0 - w_R)
          ≤ binomTailProb M_r k_star := binomTailProb_anti M_r hle_k
        _ ≤ 2 * binomTailProb M k0 := hTstar_le
        _ ≤ 2 * binomTailProb M k0 * Real.exp (4 * ((t : ℝ) + Real.sqrt (M : ℝ)) / (M : ℝ) * max y 0) := by
            nlinarith [binomTailProb_nonneg M k0]
    · -- Case k0 - w_R < k_star: telescoping product T(k1) / T(k_star) = ∏_{k = k1 + 1}^{k_star} (1 + R(k))!
      push Not at hle_k
      set k1 := k0 - w_R
      have hkstar_lo : (M_r + 1) / 2 ≤ k_star := by omega
      have hkstar_hi : 4 * k_star ≤ 3 * M_r := by omega
      have hkstar_le : k_star ≤ M_r := by omega
      have hstep_T : ∀ a : ℕ, a < k_star →
          binomTailProb M_r a ≤
            Real.exp (binomProb M_r (k_star - 1) / binomTailProb M_r k_star) *
              binomTailProb M_r (a + 1) := by
        intro a ha
        have hTa1_pos : 0 < binomTailProb M_r (a + 1) := by
          rw [binomTailProb_eq_sum]
          exact lt_of_lt_of_le (mul_pos (by positivity) (by exact_mod_cast Nat.choose_pos (by omega : a + 1 ≤ M_r)))
            (Finset.single_le_sum (fun _ _ => binomProb_nonneg _ _) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
        have hsplit : binomTailProb M_r a = binomProb M_r a + binomTailProb M_r (a + 1) := by
          rw [binomTailProb_eq_sum, binomTailProb_eq_sum]
          have hI : Finset.Icc a M_r = insert a (Finset.Icc (a + 1) M_r) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp)]
        have hR_le : binomProb M_r a / binomTailProb M_r (a + 1) ≤
            binomProb M_r (k_star - 1) / binomTailProb M_r k_star := by
          have := binom_hazard_mono (M_r := M_r) (k₁ := a + 1) (k₂ := k_star) (by omega) (by omega) hkstar_le
          rwa [Nat.add_sub_cancel] at this
        have h1R : 1 + binomProb M_r a / binomTailProb M_r (a + 1) ≤
            Real.exp (binomProb M_r (k_star - 1) / binomTailProb M_r k_star) := by
          linarith [Real.add_one_le_exp (binomProb M_r (k_star - 1) / binomTailProb M_r k_star)]
        have hmul := mul_le_mul_of_nonneg_right h1R hTa1_pos.le
        rw [add_mul, one_mul, div_mul_cancel₀ _ hTa1_pos.ne'] at hmul
        linarith
      -- Iterate from k1 to k_star
      have hiter : ∀ d : ℕ, d ≤ k_star →
          binomTailProb M_r (k_star - d) ≤
            Real.exp ((d : ℝ) * (binomProb M_r (k_star - 1) / binomTailProb M_r k_star)) *
              binomTailProb M_r k_star := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have hih := ih (by omega)
          have hst := hstep_T (k_star - (d + 1)) (by omega)
          rw [show k_star - (d + 1) + 1 = k_star - d by omega] at hst
          calc binomTailProb M_r (k_star - (d + 1))
              ≤ Real.exp (binomProb M_r (k_star - 1) / binomTailProb M_r k_star) *
                  binomTailProb M_r (k_star - d) := hst
            _ ≤ Real.exp (binomProb M_r (k_star - 1) / binomTailProb M_r k_star) *
                  (Real.exp ((d : ℝ) * (binomProb M_r (k_star - 1) / binomTailProb M_r k_star)) *
                    binomTailProb M_r k_star) := mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
            _ = Real.exp (((d + 1 : ℕ) : ℝ) * (binomProb M_r (k_star - 1) / binomTailProb M_r k_star)) *
                  binomTailProb M_r k_star := by
                rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
      have htele := hiter (k_star - k1) (by omega)
      rw [show k_star - (k_star - k1) = k1 by omega] at htele
      have hhaz := lemma2_hazard_bound hMr1 hkstar_lo hkstar_hi
      -- Bound (k_star - k1) * R(k_star) ≤ 4 * (t + √M) / M * max y 0
      have hd_le_half_y : ((k_star - k1 : ℕ) : ℝ) ≤ y / 2 := by
        have hnat : 2 * (k_star - k1) + r0 ≤ 2 * w_R := by omega
        have hR : 2 * ((k_star - k1 : ℕ) : ℝ) + (r0 : ℝ) ≤ 2 * (w_R : ℝ) := by exact_mod_cast hnat
        dsimp only [y]; linarith
      have hy_pos : 0 ≤ y := by linarith [Nat.cast_nonneg (α := ℝ) (k_star - k1)]
      have hexp_bound :
          ((k_star - k1 : ℕ) : ℝ) * (binomProb M_r (k_star - 1) / binomTailProb M_r k_star) ≤
          4 * ((t : ℝ) + Real.sqrt (M : ℝ)) / (M : ℝ) * max y 0 := by
        rw [max_eq_left hy_pos]
        have ha_le : 2 * (k_star : ℝ) - (M_r : ℝ) ≤ (t : ℝ) := by
          have : 2 * k_star ≤ M_r + t := by omega
          have hR : 2 * (k_star : ℝ) ≤ (M_r : ℝ) + (t : ℝ) := by exact_mod_cast this
          linarith
        have hsq_le : Real.sqrt (M_r : ℝ) ≤ Real.sqrt (M : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast (by omega : M_r ≤ M))
        have hMr_ge_R : (M : ℝ) / 2 ≤ (M_r : ℝ) := by
          have : (M : ℝ) ≤ 2 * (M_r : ℝ) := by exact_mod_cast hMr_ge
          linarith
        have hR_le : binomProb M_r (k_star - 1) / binomTailProb M_r k_star ≤
            8 * ((t : ℝ) + Real.sqrt (M : ℝ)) / (M : ℝ) := by
          calc _ ≤ 4 * ((2 * (k_star : ℝ) - (M_r : ℝ)) + Real.sqrt (M_r : ℝ)) / (M_r : ℝ) := hhaz
            _ ≤ 4 * ((t : ℝ) + Real.sqrt (M : ℝ)) / (M_r : ℝ) :=
                div_le_div_of_nonneg_right (by linarith) hMr_pos.le
            _ ≤ 4 * ((t : ℝ) + Real.sqrt (M : ℝ)) / ((M : ℝ) / 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hMr_ge_R
            _ = 8 * ((t : ℝ) + Real.sqrt (M : ℝ)) / (M : ℝ) := by field_simp [hM_pos.ne']; ring
        have hR_nn : 0 ≤ binomProb M_r (k_star - 1) / binomTailProb M_r k_star := by
          have hT_pos : 0 < binomTailProb M_r k_star := by
            rw [binomTailProb_eq_sum]
            exact lt_of_lt_of_le (mul_pos (by positivity) (by exact_mod_cast Nat.choose_pos hkstar_le))
              (Finset.single_le_sum (fun _ _ => binomProb_nonneg _ _) (Finset.mem_Icc.mpr ⟨le_rfl, hkstar_le⟩))
          exact div_nonneg (binomProb_nonneg _ _) hT_pos.le
        calc ((k_star - k1 : ℕ) : ℝ) * (binomProb M_r (k_star - 1) / binomTailProb M_r k_star)
            ≤ (y / 2) * (8 * ((t : ℝ) + Real.sqrt (M : ℝ)) / (M : ℝ)) :=
              mul_le_mul hd_le_half_y hR_le hR_nn (by linarith)
          _ = 4 * ((t : ℝ) + Real.sqrt (M : ℝ)) / (M : ℝ) * y := by ring
      calc binomTailProb M_r k1
          ≤ Real.exp (((k_star - k1 : ℕ) : ℝ) * (binomProb M_r (k_star - 1) / binomTailProb M_r k_star)) *
              binomTailProb M_r k_star := htele
        _ ≤ Real.exp (4 * ((t : ℝ) + Real.sqrt (M : ℝ)) / (M : ℝ) * max y 0) *
              (2 * binomTailProb M k0) :=
            mul_le_mul (Real.exp_le_exp.mpr hexp_bound) hTstar_le (binomTailProb_nonneg _ _) (Real.exp_pos _).le
        _ = 2 * binomTailProb M k0 * Real.exp (4 * ((t : ℝ) + Real.sqrt (M : ℝ)) / (M : ℝ) * max y 0) := by ring

/-! ### Part 3: Lemma 3 — 3-Line Weighted Slice MGF Dominance & Hoeffding's Lemma -/

/-- **Hoeffding's Lemma for `±1` Bernoulli with mean `μ ∈ [-1, 1]`:**
`((1 + μ)/2) e^α + ((1 - μ)/2) e^{-α} ≤ exp(μ α + α^2 / 2)` for all `α : ℝ`. -/
theorem hoeffding_bernoulli_mgf {μ : ℝ} (hμ_lo : -1 ≤ μ) (hμ_hi : μ ≤ 1) (α : ℝ) :
    ((1 + μ) / 2) * Real.exp α + ((1 - μ) / 2) * Real.exp (-α) ≤
      Real.exp (μ * α + α ^ 2 / 2) := by
  -- Reduce to α ≥ 0 by symmetry (μ, α) ↔ (-μ, -α)
  suffices hpos : ∀ (m a : ℝ), -1 ≤ m → m ≤ 1 → 0 ≤ a →
      ((1 + m) / 2) * Real.exp a + ((1 - m) / 2) * Real.exp (-a) ≤
        Real.exp (m * a + a ^ 2 / 2) by
    rcases le_total 0 α with h | h
    · exact hpos μ α hμ_lo hμ_hi h
    · have := hpos (-μ) (-α) (by linarith) (by linarith) (by linarith)
      have hL : ((1 + -μ) / 2) * Real.exp (-α) + ((1 - -μ) / 2) * Real.exp (- -α) =
          ((1 + μ) / 2) * Real.exp α + ((1 - μ) / 2) * Real.exp (-α) := by
        rw [neg_neg]; ring
      have hR : -μ * -α + (-α) ^ 2 / 2 = μ * α + α ^ 2 / 2 := by ring
      rwa [hL, hR] at this
  intro m a hm_lo hm_hi ha
  set p : ℝ := (1 + m) / 2
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith
  have hp1 : p ≤ 1 := by dsimp only [p]; linarith
  have h1mp : (1 - m) / 2 = 1 - p := by dsimp only [p]; ring
  rw [h1mp]
  let g : ℝ → ℝ := fun x => p * Real.exp x + (1 - p) * Real.exp (-x)
  have hg_pos : ∀ x : ℝ, 0 < g x := fun x => by
    dsimp only [g]
    have h1 : 0 < Real.exp x := Real.exp_pos x
    have h2 : 0 < Real.exp (-x) := Real.exp_pos (-x)
    by_cases hp : p = 0
    · rw [hp]; linarith
    · have : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
      nlinarith
  let ψ : ℝ → ℝ := fun x => m * x + x ^ 2 / 2 - Real.log (g x)
  let ψ' : ℝ → ℝ := fun x => m + x - (p * Real.exp x - (1 - p) * Real.exp (-x)) / g x
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (p * Real.exp x - (1 - p) * Real.exp (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun t => p * Real.exp t) (p * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    have h2 : HasDerivAt (fun t => (1 - p) * Real.exp (-t)) (-(1 - p) * Real.exp (-x)) x := by
      have hneg : HasDerivAt (fun t => -t) (-1) x := (hasDerivAt_id x).neg
      have hexp := (Real.hasDerivAt_exp (-x)).comp x hneg
      have h3 := hexp.const_mul (1 - p)
      have heq : (1 - p) * (Real.exp (-x) * -1) = -(1 - p) * Real.exp (-x) := by ring
      rwa [heq] at h3
    have hadd := h1.add h2
    have heq : p * Real.exp x + -(1 - p) * Real.exp (-x) = p * Real.exp x - (1 - p) * Real.exp (-x) := by ring
    rwa [heq] at hadd
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (ψ' x) x := by
    intro x
    have h1 : HasDerivAt (fun t => m * t + t ^ 2 / 2) (m + x) x := by
      have ha' : HasDerivAt (fun t => m * t) m x := by simpa using (hasDerivAt_id x).const_mul m
      have hb' : HasDerivAt (fun t => t ^ 2 / 2) x x := by
        have h3 := (hasDerivAt_pow 2 x).div_const 2
        have heq : (2 : ℝ) * x ^ (2 - 1) / 2 = x := by ring
        simpa [heq] using h3
      exact ha'.add hb'
    have h2 : HasDerivAt (fun t => Real.log (g t)) ((p * Real.exp x - (1 - p) * Real.exp (-x)) / g x) x :=
      (hg_deriv x).log (hg_pos x).ne'
    exact h1.sub h2
  have hψ'_deriv : ∀ x : ℝ, HasDerivAt ψ' (1 - 4 * p * (1 - p) / (g x) ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun t => m + t) 1 x := by simpa using (hasDerivAt_id x).const_add m
    have hnum_deriv : HasDerivAt (fun t => p * Real.exp t - (1 - p) * Real.exp (-t)) (g x) x := by
      have ha' : HasDerivAt (fun t => p * Real.exp t) (p * Real.exp x) x :=
        (Real.hasDerivAt_exp x).const_mul p
      have hb' : HasDerivAt (fun t => (1 - p) * Real.exp (-t)) (-(1 - p) * Real.exp (-x)) x := by
        have hneg : HasDerivAt (fun t => -t) (-1) x := (hasDerivAt_id x).neg
        have h3 := ((Real.hasDerivAt_exp (-x)).comp x hneg).const_mul (1 - p)
        have heq : (1 - p) * (Real.exp (-x) * -1) = -(1 - p) * Real.exp (-x) := by ring
        rwa [heq] at h3
      have hsub := ha'.sub hb'
      have heq : p * Real.exp x - -(1 - p) * Real.exp (-x) = g x := by dsimp only [g]; ring
      rwa [heq] at hsub
    have hq := hnum_deriv.div (hg_deriv x) (hg_pos x).ne'
    have hquot_eq :
        (g x * g x - (p * Real.exp x - (1 - p) * Real.exp (-x)) *
          (p * Real.exp x - (1 - p) * Real.exp (-x))) / (g x) ^ 2 =
        4 * p * (1 - p) / (g x) ^ 2 := by
      congr 1; dsimp only [g]
      have hexp : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [hexp]
    rw [hquot_eq] at hq
    exact h1.sub hq
  have hψ'_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ ψ' x := by
    have hmono : MonotoneOn ψ' (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (fun x _ => (hψ'_deriv x).continuousAt.continuousWithinAt)
      · exact (fun x _ => (hψ'_deriv x).differentiableAt.differentiableWithinAt)
      · intro x _
        rw [(hψ'_deriv x).deriv]
        have hexp : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hge : 4 * p * (1 - p) ≤ (g x) ^ 2 := by
          dsimp only [g]
          have hsq : 0 ≤ (p * Real.exp x - (1 - p) * Real.exp (-x)) ^ 2 := sq_nonneg _
          nlinarith [hexp]
        have hdiv : 4 * p * (1 - p) / (g x) ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos (hg_pos x))).mpr hge
        linarith
    intro x hx
    have h0 : ψ' 0 = 0 := by
      dsimp only [ψ', g]; simp only [Real.exp_zero, neg_zero, mul_one, add_sub_cancel, div_one]
      dsimp only [p]; ring
    rw [← h0]
    exact hmono (Set.mem_Ici.mpr le_rfl) hx hx
  have hψ_mono : MonotoneOn ψ (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (hψ_deriv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hψ_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hψ_deriv x).deriv]
      exact hψ'_nn x (interior_subset hx)
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ, g]; simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero, Real.exp_zero, neg_zero, mul_one, add_sub_cancel, Real.log_one, sub_self]
  have hψa : 0 ≤ ψ a := by rw [← hψ0]; exact hψ_mono (Set.mem_Ici.mpr le_rfl) ha ha
  have hlog : Real.log (g a) ≤ m * a + a ^ 2 / 2 := by dsimp only [ψ] at hψa; linarith
  exact (Real.log_le_iff_le_exp (hg_pos a)).mp hlog

/-- Corollary: `cosh α = (e^α + e^{-α})/2 ≤ exp(α^2 / 2)` for all `α : ℝ`. -/
private lemma cosh_le_exp_half_sq (α : ℝ) :
    (Real.exp α + Real.exp (-α)) / 2 ≤ Real.exp (α ^ 2 / 2) := by
  have h := hoeffding_bernoulli_mgf (μ := 0) (by norm_num) (by norm_num) α
  simp only [add_zero, sub_zero, zero_mul, zero_add] at h
  linarith

/-- **Lemma 3 (3-Line Weighted Slice MGF Dominance):**
For `m ≥ 1`, `0 ≤ k ≤ m`, `μ = (2k - m) / m`, and any nonnegative weights `α : Fin m → ℝ`:
the uniform average over `k`-subsets `S ∈ (univ : Finset (Fin m)).powersetCard k` of
`exp(∑ j, α j * (if j ∈ S then 1 else -1))` is at most
`exp(μ * ∑ j, α j + (1/2) * ∑ j, (α j)^2)`. -/
theorem lemma3_slice_mgf_dominance {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m)
    (α : Fin m → ℝ) (hα : ∀ j, 0 ≤ α j) :
    let μ : ℝ := (2 * (k : ℝ) - (m : ℝ)) / (m : ℝ)
    ((Nat.choose m k : ℝ))⁻¹ *
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        Real.exp (∑ j : Fin m, α j * (if j ∈ S then (1 : ℝ) else -1)) ≤
      Real.exp (μ * (∑ j : Fin m, α j) + (1 / 2 : ℝ) * ∑ j : Fin m, (α j) ^ 2) := by
  intro μ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hch_pos : (0 : ℝ) < (Nat.choose m k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  set p : ℝ := (k : ℝ) / (m : ℝ)
  have hp_eq : (1 + μ) / 2 = p := by dsimp only [μ, p]; field_simp [hm_pos.ne']; ring
  have h1mp_eq : (1 - μ) / 2 = 1 - p := by dsimp only [μ, p]; field_simp [hm_pos.ne']; ring
  -- Factor out exp(-∑ α_j) and expand in t_j := exp(2 α_j) - 1 ≥ 0!
  let t : Fin m → ℝ := fun j => Real.exp (2 * α j) - 1
  have ht_nn : ∀ j : Fin m, 0 ≤ t j := fun j => by
    dsimp only [t]; linarith [Real.one_le_exp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hα j))]
  have hslice_exp :
      ((Nat.choose m k : ℝ))⁻¹ *
        ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
          Real.exp (∑ j : Fin m, α j * (if j ∈ S then (1 : ℝ) else -1)) ≤
      ∏ j : Fin m, (p * Real.exp (α j) + (1 - p) * Real.exp (-α j)) := by
    have hfactor : ∀ S : Finset (Fin m),
        Real.exp (∑ j : Fin m, α j * (if j ∈ S then (1 : ℝ) else -1)) =
        Real.exp (-∑ j : Fin m, α j) * ∏ j ∈ S, (1 + t j) := by
      intro S
      rw [Real.exp_sum, Real.exp_neg, Real.exp_sum, ← Finset.prod_inv_distrib]
      have h1 : ∀ j : Fin m,
          Real.exp (α j * (if j ∈ S then (1 : ℝ) else -1)) =
          (Real.exp (α j))⁻¹ * (if j ∈ S then 1 + t j else 1) := by
        intro j; by_cases hj : j ∈ S
        · rw [if_pos hj, if_pos hj]; dsimp only [t]
          rw [mul_one, add_sub_cancel, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
        · rw [if_neg hj, if_neg hj, mul_one, mul_neg_one, Real.exp_neg]
      simp_rw [h1, Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m => j ∈ S)]
      have hflt : Finset.univ.filter (fun j : Fin m => j ∈ S) = S := by ext j; simp
      have hrest : ∏ j ∈ Finset.univ.filter (fun j : Fin m => j ∉ S), (if j ∈ S then 1 + t j else 1) = 1 :=
        Finset.prod_eq_one fun j hj => by rw [if_neg (Finset.mem_filter.mp hj).2]
      rw [hflt, hrest, mul_one]
      exact Finset.prod_congr rfl fun j hj => if_pos hj
    have hR_factor :
        ∏ j : Fin m, (p * Real.exp (α j) + (1 - p) * Real.exp (-α j)) =
        Real.exp (-∑ j : Fin m, α j) * ∏ j : Fin m, (1 + p * t j) := by
      rw [Real.exp_neg, Real.exp_sum, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [t]; rw [← Real.exp_neg]
      have h2a : Real.exp (-α j) * Real.exp (2 * α j) = Real.exp (α j) := by
        rw [← Real.exp_add]; congr 1; ring
      calc p * Real.exp (α j) + (1 - p) * Real.exp (-α j)
          = p * (Real.exp (-α j) * Real.exp (2 * α j)) + (1 - p) * Real.exp (-α j) := by rw [h2a]
        _ = Real.exp (-α j) * (1 + p * (Real.exp (2 * α j) - 1)) := by ring
    -- Expand ∑_{|S|=k} ∏_{j ∈ S} (1 + t j) = ∑_{|A| ≤ k} C(m - |A|, k - |A|) ∏_{j ∈ A} t j!
    have hexpL :
        ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ∏ j ∈ S, (1 + t j) =
        ∑ A : Finset (Fin m),
          (if A.card ≤ k then (Nat.choose (m - A.card) (k - A.card) : ℝ) else 0) *
            ∏ j ∈ A, t j := by
      have h1 : ∀ S : Finset (Fin m), ∏ j ∈ S, (1 + t j) =
          ∑ A ∈ S.powerset, ∏ j ∈ A, t j := fun S => by
        have hcomm : ∏ j ∈ S, (1 + t j) = ∏ j ∈ S, (t j + 1) :=
          Finset.prod_congr rfl fun j _ => add_comm _ _
        rw [hcomm, Finset.prod_add]
        refine Finset.sum_congr rfl fun A _ => by rw [Finset.prod_const_one, mul_one]
      simp_rw [h1]
      have h2 :
          ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ∑ A ∈ S.powerset, ∏ j ∈ A, t j =
          ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ∑ A : Finset (Fin m),
            if A ⊆ S then ∏ j ∈ A, t j else 0 :=
        Finset.sum_congr rfl fun S _ => by
          rw [← Finset.sum_filter]; congr 1; ext A; simp [Finset.mem_powerset]
      rw [h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      by_cases hAk : A.card ≤ k
      · rw [if_pos hAk]
        have hcard : (((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun S => A ⊆ S)).card =
            Nat.choose (m - A.card) (k - A.card) := by
          have hbij :
              (((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun S => A ⊆ S)).card =
              ((Finset.univ \ A).powersetCard (k - A.card)).card := by
            refine Finset.card_bij (fun S _ => S \ A) ?_ ?_ ?_
            · intro S hS
              rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
              rw [Finset.mem_powersetCard]
              exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) subset_rfl,
                by rw [Finset.card_sdiff_of_subset hS.2, hS.1.2]⟩
            · intro S₁ hS₁ S₂ hS₂ heq
              have h1 := (Finset.mem_filter.mp hS₁).2
              have h2 := (Finset.mem_filter.mp hS₂).2
              rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
            · intro B hB
              rw [Finset.mem_powersetCard] at hB
              have hdisj : Disjoint B A := Disjoint.mono_left hB.1 Finset.sdiff_disjoint
              refine ⟨B ∪ A, ?_, ?_⟩
              · rw [Finset.mem_filter, Finset.mem_powersetCard]
                exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisj, hB.2]; omega⟩,
                  Finset.subset_union_right⟩
              · rw [Finset.union_sdiff_cancel_right hdisj]
          rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin]
        exact_mod_cast hcard
      · rw [if_neg hAk]
        have hempty : ((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun S => A ⊆ S) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro S hS hAS
          have := (Finset.mem_powersetCard.mp hS).2
          have := Finset.card_le_card hAS; omega
        rw [hempty, Finset.card_empty, Nat.cast_zero]
    have hexpR :
        ∏ j : Fin m, (1 + p * t j) = ∑ A : Finset (Fin m), p ^ A.card * ∏ j ∈ A, t j := by
      have hcomm : ∏ j : Fin m, (1 + p * t j) = ∏ j : Fin m, (p * t j + 1) :=
        Finset.prod_congr rfl fun j _ => add_comm _ _
      rw [hcomm, Fintype.prod_add (f := fun j : Fin m => p * t j) (g := fun _ : Fin m => (1 : ℝ))]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
    -- Key coefficient comparison: C(m - a, k - a) / C(m, k) ≤ (k / m)^a for all a ≤ k!
    have hcoeff : ∀ a : ℕ, a ≤ k →
        (Nat.choose (m - a) (k - a) : ℝ) / (Nat.choose m k : ℝ) ≤ p ^ a := by
      intro a ha
      induction a with
      | zero => simp [div_self hch_pos.ne']
      | succ a ih =>
        have hih := ih (by omega)
        have hnat : (m - a) * Nat.choose (m - (a + 1)) (k - (a + 1)) =
            (k - a) * Nat.choose (m - a) (k - a) := by
          have h1 := nat_add_one_mul_choose (m - (a + 1)) (k - (a + 1))
          rw [show m - (a + 1) + 1 = m - a by omega, show k - (a + 1) + 1 = k - a by omega] at h1
          exact h1
        have hR : ((m : ℝ) - (a : ℝ)) * (Nat.choose (m - (a + 1)) (k - (a + 1)) : ℝ) =
            ((k : ℝ) - (a : ℝ)) * (Nat.choose (m - a) (k - a) : ℝ) := by
          have := congrArg (Nat.cast : ℕ → ℝ) hnat
          push_cast [show a ≤ m by omega, show a ≤ k by omega] at this; exact this
        have hma_pos : (0 : ℝ) < (m : ℝ) - (a : ℝ) := by
          have : (a : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : a < m)
          linarith
        have hfrac_le : ((k : ℝ) - (a : ℝ)) / ((m : ℝ) - (a : ℝ)) ≤ p := by
          dsimp only [p]; rw [div_le_div_iff₀ hma_pos hm_pos]
          have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
          have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hstep : (Nat.choose (m - (a + 1)) (k - (a + 1)) : ℝ) / (Nat.choose m k : ℝ) =
            (((k : ℝ) - (a : ℝ)) / ((m : ℝ) - (a : ℝ))) *
              ((Nat.choose (m - a) (k - a) : ℝ) / (Nat.choose m k : ℝ)) := by
          field_simp [hma_pos.ne', hch_pos.ne']; linarith [hR]
        rw [hstep, pow_succ']
        exact mul_le_mul hfrac_le hih (div_nonneg (Nat.cast_nonneg _) hch_pos.le) (by positivity)
    simp_rw [hfactor, ← Finset.mul_sum, hexpL, hR_factor, hexpR]
    rw [← mul_assoc, mul_comm ((Nat.choose m k : ℝ)⁻¹), mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A _ => ?_) (Real.exp_pos _).le
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ => ht_nn j)
    by_cases hAk : A.card ≤ k
    · rw [if_pos hAk, inv_mul_eq_div]; exact hcoeff A.card hAk
    · rw [if_neg hAk, mul_zero]; positivity
  -- Apply Hoeffding's lemma to each factor j : Fin m
  have hμ_lo : -1 ≤ μ := by
    dsimp only [μ]; rw [le_div_iff₀ hm_pos]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hμ_hi : μ ≤ 1 := by
    dsimp only [μ]; rw [div_le_iff₀ hm_pos]
    have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
    linarith
  have hprod_le :
      ∏ j : Fin m, (p * Real.exp (α j) + (1 - p) * Real.exp (-α j)) ≤
      ∏ j : Fin m, Real.exp (μ * α j + (α j) ^ 2 / 2) := by
    refine Finset.prod_le_prod (fun j _ => by
      have hp0 : 0 ≤ p := by positivity
      have hp1 : p ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hk)
      nlinarith [Real.exp_pos (α j), Real.exp_pos (-α j)]) fun j _ => ?_
    rw [← h1mp_eq, ← hp_eq]
    exact hoeffding_bernoulli_mgf hμ_lo hμ_hi (α j)
  calc _ ≤ ∏ j : Fin m, Real.exp (μ * α j + (α j) ^ 2 / 2) := hslice_exp.trans hprod_le
    _ = Real.exp (∑ j : Fin m, (μ * α j + (α j) ^ 2 / 2)) := (Real.exp_sum _ _).symm
    _ = Real.exp (μ * (∑ j : Fin m, α j) + (1 / 2 : ℝ) * ∑ j : Fin m, (α j) ^ 2) := by
        congr 1; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]; ring

/-! ### Part 4: Lemma 4 — Simultaneous Overlap Conditioning & Factorial Moment Bounds -/

/-- Conditioning identity on `Cube n`: fixing coordinates in `U` to `z` and resampling `Uᶜ` to `y`
preserves the uniform expectation over `Cube n`. -/
private lemma expectation_cond_eq {n : ℕ} (U : Finset (Fin n)) (f : Cube n → ℝ) :
    expectation f =
      expectation (fun z : Cube n =>
        expectation (fun y : Cube n => f (fun j => if j ∈ U then z j else y j))) := by
  rw [expectation_split_subset U f]
  rw [expectation_split_subset U (fun z : Cube n =>
    expectation (fun y : Cube n => f (fun j => if j ∈ U then z j else y j)))]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  have hinner_const : ∀ v : {i : Fin n // i ∉ U} → Bool,
      expectation (fun y : Cube n =>
        f (fun j => if j ∈ U then (if hj : j ∈ U then u ⟨j, hj⟩ else v ⟨j, hj⟩) else y j)) =
      ((2 : ℝ) ^ Uᶜ.card)⁻¹ *
        ∑ w : {i : Fin n // i ∉ U} → Bool,
          f (fun j => if hj : j ∈ U then u ⟨j, hj⟩ else w ⟨j, hj⟩) := by
    intro v
    rw [expectation_split_subset U]
    have hconst_u : ∀ u' : {i : Fin n // i ∈ U} → Bool,
        ∑ w : {i : Fin n // i ∉ U} → Bool,
          f (fun j => if j ∈ U then (if hj : j ∈ U then u ⟨j, hj⟩ else v ⟨j, hj⟩)
            else (if hj : j ∈ U then u' ⟨j, hj⟩ else w ⟨j, hj⟩)) =
        ∑ w : {i : Fin n // i ∉ U} → Bool,
          f (fun j => if hj : j ∈ U then u ⟨j, hj⟩ else w ⟨j, hj⟩) := by
      intro u'
      refine Finset.sum_congr rfl fun w _ => congrArg f ?_
      funext j; by_cases hj : j ∈ U <;> simp [hj]
    simp_rw [hconst_u]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      nsmul_eq_mul]
    have h2pos : (2 : ℝ) ^ U.card ≠ 0 := by positivity
    push_cast
    field_simp [h2pos]
  simp_rw [hinner_const]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun i : Fin n => i ∉ U)).card = Uᶜ.card := by
    congr 1; ext i; simp
  have hsubcard : Fintype.card {i : Fin n // i ∉ U} = Uᶜ.card := by
    rw [Fintype.card_subtype, hcard]
  rw [hsubcard]
  have h2pos : (2 : ℝ) ^ Uᶜ.card ≠ 0 := by positivity
  push_cast
  field_simp [h2pos]

/-- Exact independence of products over pairwise disjoint blocks `F r` disjoint from a revealed set `U`. -/
private lemma expectation_indep_prod_on_compl {n : ℕ} {α : Type*} [DecidableEq α]
    (U : Finset (Fin n)) (J : Finset α) (F : α → Finset (Fin n)) (g : α → Cube n → ℝ)
    (hdisjU : ∀ r ∈ J, Disjoint U (F r))
    (hdisjF : ∀ r₁ ∈ J, ∀ r₂ ∈ J, r₁ ≠ r₂ → Disjoint (F r₁) (F r₂))
    (hdep : ∀ r ∈ J, ∀ x y : Cube n, (∀ j ∈ U ∪ F r, x j = y j) → g r x = g r y)
    (z : Cube n) :
    expectation (fun y : Cube n => ∏ r ∈ J, g r (fun j => if j ∈ U then z j else y j)) =
      ∏ r ∈ J, expectation (fun y : Cube n => g r (fun j => if j ∈ U then z j else y j)) := by
  induction J using Finset.induction_on with
  | empty => simp [expectation_const]
  | insert a J' ha ih =>
    simp_rw [Finset.prod_insert ha]
    have hdisjU_a : Disjoint U (F a) := hdisjU a (Finset.mem_insert_self a J')
    have hdep_a := hdep a (Finset.mem_insert_self a J')
    have hdisjU' : ∀ r ∈ J', Disjoint U (F r) := fun r hr => hdisjU r (Finset.mem_insert_of_mem hr)
    have hdisjF' : ∀ r₁ ∈ J', ∀ r₂ ∈ J', r₁ ≠ r₂ → Disjoint (F r₁) (F r₂) :=
      fun r₁ hr₁ r₂ hr₂ hne => hdisjF r₁ (Finset.mem_insert_of_mem hr₁) r₂ (Finset.mem_insert_of_mem hr₂) hne
    have hdep' : ∀ r ∈ J', ∀ x y : Cube n, (∀ j ∈ U ∪ F r, x j = y j) → g r x = g r y :=
      fun r hr => hdep r (Finset.mem_insert_of_mem hr)
    set Ha : Cube n → ℝ := fun y => g a (fun j => if j ∈ U then z j else y j)
    set P : Cube n → ℝ := fun y => ∏ r ∈ J', g r (fun j => if j ∈ U then z j else y j)
    -- Split over F a: Ha depends only on F a, while P depends only on (F a)ᶜ!
    have hHa_indep : ∀ (u : {i : Fin n // i ∈ F a} → Bool) (v₁ v₂ : {i : Fin n // i ∉ F a} → Bool),
        Ha (fun i => if hi : i ∈ F a then u ⟨i, hi⟩ else v₁ ⟨i, hi⟩) =
        Ha (fun i => if hi : i ∈ F a then u ⟨i, hi⟩ else v₂ ⟨i, hi⟩) := by
      intro u v₁ v₂
      refine hdep_a _ _ fun j hj => ?_
      by_cases hjU : j ∈ U
      · simp [hjU]
      · have hjF : j ∈ F a := by
          rcases Finset.mem_union.mp hj with h1 | h2
          · exact absurd h1 hjU
          · exact h2
        simp [hjU, hjF]
    have hP_indep : ∀ (u₁ u₂ : {i : Fin n // i ∈ F a} → Bool) (v : {i : Fin n // i ∉ F a} → Bool),
        P (fun i => if hi : i ∈ F a then u₁ ⟨i, hi⟩ else v ⟨i, hi⟩) =
        P (fun i => if hi : i ∈ F a then u₂ ⟨i, hi⟩ else v ⟨i, hi⟩) := by
      intro u₁ u₂ v
      refine Finset.prod_congr rfl fun r hr => hdep' r hr _ _ fun j hj => ?_
      by_cases hjU : j ∈ U
      · simp [hjU]
      · have hjFr : j ∈ F r := by
          rcases Finset.mem_union.mp hj with h1 | h2
          · exact absurd h1 hjU
          · exact h2
        have hne : a ≠ r := fun h => ha (h ▸ hr)
        have hjFa : j ∉ F a := Finset.disjoint_right.mp
          (hdisjF a (Finset.mem_insert_self a J') r (Finset.mem_insert_of_mem hr) hne) hjFr
        simp [hjU, hjFa]
    have hsplit_prod : expectation (fun y => Ha y * P y) = expectation Ha * expectation P := by
      rw [expectation_split_subset (F a) (fun y => Ha y * P y),
          expectation_split_subset (F a) Ha, expectation_split_subset (F a) P]
      let u0 : {i : Fin n // i ∈ F a} → Bool := fun _ => false
      let v0 : {i : Fin n // i ∉ F a} → Bool := fun _ => false
      have h1 : ∀ u : {i : Fin n // i ∈ F a} → Bool,
          ∑ v : {i : Fin n // i ∉ F a} → Bool,
            Ha (fun i => if hi : i ∈ F a then u ⟨i, hi⟩ else v ⟨i, hi⟩) *
            P (fun i => if hi : i ∈ F a then u ⟨i, hi⟩ else v ⟨i, hi⟩) =
          Ha (fun i => if hi : i ∈ F a then u ⟨i, hi⟩ else v0 ⟨i, hi⟩) *
            ∑ v : {i : Fin n // i ∉ F a} → Bool,
              P (fun i => if hi : i ∈ F a then u0 ⟨i, hi⟩ else v ⟨i, hi⟩) := fun u => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by rw [hHa_indep u v v0, hP_indep u u0 v]
      have h2 : ∀ u : {i : Fin n // i ∈ F a} → Bool,
          ((2 : ℝ) ^ (F a)ᶜ.card)⁻¹ *
            ∑ v : {i : Fin n // i ∉ F a} → Bool,
              Ha (fun i => if hi : i ∈ F a then u ⟨i, hi⟩ else v ⟨i, hi⟩) =
          Ha (fun i => if hi : i ∈ F a then u ⟨i, hi⟩ else v0 ⟨i, hi⟩) := fun u => by
        have hconst : ∀ v : {i : Fin n // i ∉ F a} → Bool,
            Ha (fun i => if hi : i ∈ F a then u ⟨i, hi⟩ else v ⟨i, hi⟩) =
            Ha (fun i => if hi : i ∈ F a then u ⟨i, hi⟩ else v0 ⟨i, hi⟩) := fun v => hHa_indep u v v0
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          nsmul_eq_mul]
        have hsub : Fintype.card {i : Fin n // i ∉ F a} = (F a)ᶜ.card := by
          rw [Fintype.card_subtype]; congr 1; ext i; simp
        rw [hsub]; push_cast
        have h2p : (2 : ℝ) ^ (F a)ᶜ.card ≠ 0 := by positivity
        field_simp [h2p]
      have h3 :
          ((2 : ℝ) ^ (F a).card)⁻¹ *
            ∑ u : {i : Fin n // i ∈ F a} → Bool,
              ((2 : ℝ) ^ (F a)ᶜ.card)⁻¹ *
                ∑ v : {i : Fin n // i ∉ F a} → Bool,
                  P (fun i => if hi : i ∈ F a then u ⟨i, hi⟩ else v ⟨i, hi⟩) =
          ((2 : ℝ) ^ (F a)ᶜ.card)⁻¹ *
            ∑ v : {i : Fin n // i ∉ F a} → Bool,
              P (fun i => if hi : i ∈ F a then u0 ⟨i, hi⟩ else v ⟨i, hi⟩) := by
        have hconst : ∀ u : {i : Fin n // i ∈ F a} → Bool,
            ∑ v : {i : Fin n // i ∉ F a} → Bool,
              P (fun i => if hi : i ∈ F a then u ⟨i, hi⟩ else v ⟨i, hi⟩) =
            ∑ v : {i : Fin n // i ∉ F a} → Bool,
              P (fun i => if hi : i ∈ F a then u0 ⟨i, hi⟩ else v ⟨i, hi⟩) := fun u =>
          Finset.sum_congr rfl fun v _ => hP_indep u u0 v
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_coe, nsmul_eq_mul]
        push_cast
        have h2p : (2 : ℝ) ^ (F a).card ≠ 0 := by positivity
        field_simp [h2p]
      simp_rw [h1, h2]
      rw [h3]
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      have hpull :
          ∑ u : {i : Fin n // i ∈ F a} → Bool,
            ((2 : ℝ) ^ (F a)ᶜ.card)⁻¹ * Ha (fun i => if hi : i ∈ F a then u ⟨i, hi⟩ else v0 ⟨i, hi⟩) =
          ((2 : ℝ) ^ (F a)ᶜ.card)⁻¹ *
            ∑ u : {i : Fin n // i ∈ F a} → Bool,
              Ha (fun i => if hi : i ∈ F a then u ⟨i, hi⟩ else v0 ⟨i, hi⟩) := (Finset.mul_sum _ _ _).symm
      rw [hpull]; ring
    rw [hsplit_prod, ih hdisjU' hdisjF' hdep']

/-- Independent sub-Gaussian MGF bound on any coordinate subset `V ⊆ Fin n`. -/
private lemma expectation_indep_exp_le {n : ℕ} (V : Finset (Fin n)) (w : Fin n → ℝ) :
    expectation (fun x : Cube n => Real.exp (∑ j ∈ V, w j * (if x j then (1 : ℝ) else -1))) ≤
      Real.exp ((1 / 2 : ℝ) * ∑ j ∈ V, (w j) ^ 2) := by
  have hprod : ∀ x : Cube n,
      Real.exp (∑ j ∈ V, w j * (if x j then (1 : ℝ) else -1)) =
      ∏ j ∈ V, Real.exp (w j * (if x j then (1 : ℝ) else -1)) := fun x => Real.exp_sum _ _
  simp_rw [hprod]
  have hind := expectation_indep_prod_on_compl (U := (∅ : Finset (Fin n))) (J := V)
    (F := fun j => {j}) (g := fun j x => Real.exp (w j * (if x j then (1 : ℝ) else -1)))
    (fun j _ => Finset.disjoint_empty_left _)
    (fun j₁ _ j₂ _ hne => Finset.disjoint_singleton.mpr hne)
    (fun j _ x y hxy => by
      have hj : x j = y j := hxy j (by simp)
      rw [hj])
    (fun _ => false)
  simp only [Finset.notMem_empty, ↓reduceIte] at hind
  rw [hind]
  have hsingle : ∀ j ∈ V,
      expectation (fun y : Cube n => Real.exp (w j * (if y j then (1 : ℝ) else -1))) =
      (Real.exp (w j) + Real.exp (-w j)) / 2 := by
    intro j _
    rw [expectation_split_subset ({j} : Finset (Fin n))]
    have hconst : ∀ u : {i : Fin n // i ∈ ({j} : Finset (Fin n))} → Bool,
        ((2 : ℝ) ^ ({j} : Finset (Fin n))ᶜ.card)⁻¹ *
          ∑ v : {i : Fin n // i ∉ ({j} : Finset (Fin n))} → Bool,
            Real.exp (w j * (if (if hi : j ∈ ({j} : Finset (Fin n)) then u ⟨j, hi⟩ else v ⟨j, hi⟩)
              then (1 : ℝ) else -1)) =
        Real.exp (w j * (if u ⟨j, Finset.mem_singleton_self j⟩ then (1 : ℝ) else -1)) := fun u => by
      simp only [Finset.mem_singleton_self, ↓reduceDIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
      have hsub : Fintype.card {i : Fin n // i ∉ ({j} : Finset (Fin n))} = ({j} : Finset (Fin n))ᶜ.card := by
        rw [Fintype.card_subtype]; congr 1; ext i; simp
      rw [hsub]; push_cast
      have h2p : (2 : ℝ) ^ ({j} : Finset (Fin n))ᶜ.card ≠ 0 := by positivity
      field_simp [h2p]
    simp_rw [hconst]
    let eqv : ({i : Fin n // i ∈ ({j} : Finset (Fin n))} → Bool) ≃ Bool :=
      { toFun := fun u => u ⟨j, Finset.mem_singleton_self j⟩
        invFun := fun b _ => b
        left_inv := fun u => by
          funext ⟨i, hi⟩
          have : i = j := Finset.mem_singleton.mp hi
          subst this; rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv eqv
      (fun u => Real.exp (w j * (if u ⟨j, Finset.mem_singleton_self j⟩ then (1 : ℝ) else -1)))
      (fun b => Real.exp (w j * (if b then (1 : ℝ) else -1))) (fun _ => rfl)]
    rw [Fintype.sum_bool, Finset.card_singleton, pow_one]
    simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_neg_one]; ring
  rw [Finset.prod_congr rfl hsingle]
  calc ∏ j ∈ V, (Real.exp (w j) + Real.exp (-w j)) / 2
      ≤ ∏ j ∈ V, Real.exp ((w j) ^ 2 / 2) :=
        Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => cosh_le_exp_half_sq (w j))
    _ = Real.exp (∑ j ∈ V, (w j) ^ 2 / 2) := (Real.exp_sum _ _).symm
    _ = Real.exp ((1 / 2 : ℝ) * ∑ j ∈ V, (w j) ^ 2) := by
        congr 1; rw [← Finset.sum_div]; ring

/-- Distribution of `clauseWeight F y` on `Cube n` is exact `Bin(|F|, 1/2)`. -/
private lemma expectation_clauseWeight_eq {n : ℕ} (F : Finset (Fin n)) (a : ℕ) :
    expectation (fun y : Cube n => if clauseWeight F y = a then (1 : ℝ) else 0) =
      binomProb F.card a := by
  rw [expectation_split_subset F]
  have hconst : ∀ u : {i : Fin n // i ∈ F} → Bool,
      ((2 : ℝ) ^ Fᶜ.card)⁻¹ *
        ∑ v : {i : Fin n // i ∉ F} → Bool,
          (if clauseWeight F (fun i => if hi : i ∈ F then u ⟨i, hi⟩ else v ⟨i, hi⟩) = a
            then (1 : ℝ) else 0) =
      (if (Finset.univ.filter (fun i : {i : Fin n // i ∈ F} => u i = true)).card = a
        then (1 : ℝ) else 0) := by
    intro u
    have hw : ∀ v : {i : Fin n // i ∉ F} → Bool,
        clauseWeight F (fun i => if hi : i ∈ F then u ⟨i, hi⟩ else v ⟨i, hi⟩) =
        (Finset.univ.filter (fun i : {i : Fin n // i ∈ F} => u i = true)).card := by
      intro v; unfold clauseWeight
      refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ _, ?_⟩; simpa [hi.1] using hi.2
      · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
      · intro ⟨i, hiF⟩ hu; rw [Finset.mem_filter] at hu
        exact ⟨i, Finset.mem_filter.mpr ⟨hiF, by simpa [hiF] using hu.2⟩, rfl⟩
    simp_rw [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    have hsub : Fintype.card {i : Fin n // i ∉ F} = Fᶜ.card := by
      rw [Fintype.card_subtype]; congr 1; ext i; simp
    rw [hsub]; push_cast
    have h2p : (2 : ℝ) ^ Fᶜ.card ≠ 0 := by positivity
    field_simp [h2p]
  simp_rw [hconst]
  unfold binomProb; congr 1
  let eqv : ({i : Fin n // i ∈ F} → Bool) ≃ Finset {i : Fin n // i ∈ F} :=
    { toFun := fun u => Finset.univ.filter (fun i => u i = true)
      invFun := fun S i => decide (i ∈ S)
      left_inv := fun u => by funext i; simp
      right_inv := fun S => by ext i; simp }
  rw [Fintype.sum_equiv eqv
    (fun u => if (Finset.univ.filter (fun i => u i = true)).card = a then (1 : ℝ) else 0)
    (fun S => if S.card = a then (1 : ℝ) else 0) (fun _ => rfl)]
  rw [Finset.sum_boole]
  have hflt : (Finset.univ.filter (fun S : Finset {i : Fin n // i ∈ F} => S.card = a)) =
      (Finset.univ : Finset {i : Fin n // i ∈ F}).powersetCard a := by
    ext S; simp [Finset.mem_powersetCard]
  rw [hflt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]

/-- Exact conditional clause-activation probability given revealed coordinates `U`. -/
private lemma expectation_clauseGate_cond {n : ℕ} (B U : Finset (Fin n)) (k0 : ℕ) (z : Cube n) :
    expectation (fun y : Cube n =>
      indOfBool (clauseGate B k0) (fun j => if j ∈ U then z j else y j)) =
      binomTailProb (B \ U).card (k0 - clauseWeight (B ∩ U) z) := by
  have hsplit_w : ∀ y : Cube n,
      clauseWeight B (fun j => if j ∈ U then z j else y j) =
      clauseWeight (B ∩ U) z + clauseWeight (B \ U) y := by
    intro y; unfold clauseWeight
    have hpart : B.filter (fun j => (if j ∈ U then z j else y j) = true) =
        (B ∩ U).filter (fun j => z j = true) ∪ (B \ U).filter (fun j => y j = true) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hjU : j ∈ U <;> simp [hjU]
    have hdisj : Disjoint ((B ∩ U).filter (fun j => z j = true)) ((B \ U).filter (fun j => y j = true)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      rw [Finset.mem_filter, Finset.mem_inter] at h1
      rw [Finset.mem_filter, Finset.mem_sdiff] at h2
      exact h2.1.2 h1.1.2
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hind : ∀ y : Cube n,
      indOfBool (clauseGate B k0) (fun j => if j ∈ U then z j else y j) =
      ∑ a ∈ Finset.Icc (k0 - clauseWeight (B ∩ U) z) (B \ U).card,
        if clauseWeight (B \ U) y = a then (1 : ℝ) else 0 := by
    intro y
    unfold indOfBool clauseGate
    rw [hsplit_w y]
    have hle : clauseWeight (B \ U) y ≤ (B \ U).card := Finset.card_filter_le _ _
    by_cases hact : k0 ≤ clauseWeight (B ∩ U) z + clauseWeight (B \ U) y
    · simp only [decide_eq_true_eq, hact, ↓reduceIte]
      symm; rw [Finset.sum_eq_single (clauseWeight (B \ U) y)]
      · simp
      · intro a _ hne; exact if_neg (Ne.symm hne)
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hle⟩) hnot
    · simp only [decide_eq_true_eq, hact, ↓reduceIte]
      symm; refine Finset.sum_eq_zero fun a ha => ?_
      rw [Finset.mem_Icc] at ha
      exact if_neg (by omega)
  simp_rw [hind, expectation_sum, expectation_clauseWeight_eq, binomTailProb_eq_sum]

/-- Exact characterization of `clauseDeriv (C ℓ) k0 i`: `1` iff `clauseWeight (C ℓ \ {i}) x = k0 - 1`. -/
private lemma clauseDeriv_eq_ind_slice {n : ℕ} {B : Finset (Fin n)} {k0 : ℕ} {i : Fin n}
    (hi : i ∈ B) (hk1 : 1 ≤ k0) (x : Cube n) :
    clauseDeriv B k0 i x = if clauseWeight (B.erase i) x = k0 - 1 then (1 : ℝ) else 0 := by
  unfold clauseDeriv indOfBool clauseGate
  have hwt : clauseWeight B (Function.update x i true) = clauseWeight (B.erase i) x + 1 := by
    unfold clauseWeight
    have h1 : B.filter (fun j => Function.update x i true j = true) =
        insert i ((B.erase i).filter (fun j => x j = true)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      by_cases hji : j = i
      · subst hji; simp [hi]
      · simp [hji, Function.update_of_ne]
    rw [h1, Finset.card_insert_of_notMem (by simp)]
  have hwf : clauseWeight B (Function.update x i false) = clauseWeight (B.erase i) x := by
    unfold clauseWeight
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_erase]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Function.update_of_ne]
  rw [hwt, hwf]
  by_cases h : clauseWeight (B.erase i) x = k0 - 1
  · rw [if_pos h]
    have h1 : k0 ≤ clauseWeight (B.erase i) x + 1 := by omega
    have h2 : ¬ k0 ≤ clauseWeight (B.erase i) x := by omega
    simp [h1, h2]
  · rw [if_neg h]
    by_cases h1 : k0 ≤ clauseWeight (B.erase i) x
    · have h2 : k0 ≤ clauseWeight (B.erase i) x + 1 := by omega
      simp [h1, h2]
    · have h2 : ¬ k0 ≤ clauseWeight (B.erase i) x + 1 := by omega
      simp [h1, h2]

/-- Exact formula for coordinate flip-influence of a clause gate:
`I_i^{flip}(h_ℓ) = E[∂_i h_ℓ] = binomProb (M - 1) (k0 - 1)`. -/
private lemma coordFlipInfl_clauseGate_eq {n M k0 : ℕ} {B : Finset (Fin n)} {i : Fin n}
    (hB : B.card = M) (hi : i ∈ B) (hk1 : 1 ≤ k0) :
    coordFlipInfl (clauseGate B k0) i = binomProb (M - 1) (k0 - 1) := by
  have heq : coordFlipInfl (clauseGate B k0) i = expectation (clauseDeriv B k0 i) := by
    unfold coordFlipInfl expectation
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    unfold clauseDeriv indOfBool
    have h1 : Function.update x i (x i) = x := Function.update_eq_self i x
    have h2 : Function.update x i (!x i) = flipCoord x i := rfl
    have hmono : clauseGate B k0 (Function.update x i false) = true →
        clauseGate B k0 (Function.update x i true) = true := by
      unfold clauseGate; simp only [decide_eq_true_eq]
      intro hle
      exact hle.trans (Finset.card_le_card fun j hj => by
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨hj.1, ?_⟩
        by_cases hji : j = i
        · subst hji; simp at hj
        · simpa [Function.update_of_ne hji] using hj.2)
    cases hxi : x i
    · have hfx : Function.update x i false = x := by rw [← hxi, h1]
      have htx : Function.update x i true = flipCoord x i := by
        have : (!x i) = true := by rw [hxi]; rfl
        rw [← this, h2]
      rw [hfx, htx] at hmono ⊢
      cases hx : clauseGate B k0 x <;> cases hfx' : clauseGate B k0 (flipCoord x i) <;>
        simp_all
    · have htx : Function.update x i true = x := by rw [← hxi, h1]
      have hfx : Function.update x i false = flipCoord x i := by
        have : (!x i) = false := by rw [hxi]; rfl
        rw [← this, h2]
      rw [hfx, htx] at hmono ⊢
      cases hx : clauseGate B k0 x <;> cases hfx' : clauseGate B k0 (flipCoord x i) <;>
        simp_all
  rw [heq]
  have hfun : clauseDeriv B k0 i = fun x => if clauseWeight (B.erase i) x = k0 - 1 then (1 : ℝ) else 0 :=
    funext (clauseDeriv_eq_ind_slice hi hk1)
  rw [hfun, expectation_clauseWeight_eq, Finset.card_erase_of_mem hi, hB]

/-- Slice MGF dominance transferred to `clauseDeriv (C ℓ) k0 i x` on `Cube n`. -/
private lemma expectation_clauseDeriv_mul_exp_le {n M t : ℕ} {B : Finset (Fin n)} {i : Fin n}
    (hB : B.card = M) (hi : i ∈ B) (hM : 2 ≤ M) (ht_le : 4 * t ≤ M) (ht_par : t % 2 = M % 2)
    (α : Fin n → ℝ) (hα : ∀ j ∈ B.erase i, 0 ≤ α j) :
    let k0 := (M + t) / 2
    expectation (fun x : Cube n =>
      clauseDeriv B k0 i x * Real.exp (∑ j ∈ B.erase i, α j * (if x j then (1 : ℝ) else -1))) ≤
      coordFlipInfl (clauseGate B k0) i *
        Real.exp (((t : ℝ) / (M : ℝ)) * (∑ j ∈ B.erase i, α j) +
          (1 / 2 : ℝ) * ∑ j ∈ B.erase i, (α j) ^ 2) := by
  intro k0
  have h2k0 : 2 * k0 = M + t := by omega
  have hk1 : 1 ≤ k0 := by omega
  have hkM : k0 ≤ M := by omega
  set S := B.erase i
  have hScard : S.card = M - 1 := by rw [Finset.card_erase_of_mem hi, hB]
  rw [coordFlipInfl_clauseGate_eq hB hi hk1]
  have hfun : (fun x : Cube n => clauseDeriv B k0 i x *
      Real.exp (∑ j ∈ B.erase i, α j * (if x j then (1 : ℝ) else -1))) =
      fun x : Cube n => (if clauseWeight S x = k0 - 1 then (1 : ℝ) else 0) *
        Real.exp (∑ j ∈ S, α j * (if x j then (1 : ℝ) else -1)) :=
    funext fun x => by rw [clauseDeriv_eq_ind_slice hi hk1]
  rw [hfun, expectation_split_subset S]
  have hconst : ∀ u : {j : Fin n // j ∈ S} → Bool,
      ((2 : ℝ) ^ Sᶜ.card)⁻¹ *
        ∑ v : {j : Fin n // j ∉ S} → Bool,
          (if clauseWeight S (fun j => if hj : j ∈ S then u ⟨j, hj⟩ else v ⟨j, hj⟩) = k0 - 1
            then (1 : ℝ) else 0) *
            Real.exp (∑ j ∈ S, α j *
              (if (if hj : j ∈ S then u ⟨j, hj⟩ else v ⟨j, hj⟩) then (1 : ℝ) else -1)) =
      (if (Finset.univ.filter (fun j : {j : Fin n // j ∈ S} => u j = true)).card = k0 - 1
        then (1 : ℝ) else 0) *
        Real.exp (∑ j : {j : Fin n // j ∈ S}, α j.1 * (if u j then (1 : ℝ) else -1)) := by
    intro u
    have hw : ∀ v : {j : Fin n // j ∉ S} → Bool,
        clauseWeight S (fun j => if hj : j ∈ S then u ⟨j, hj⟩ else v ⟨j, hj⟩) =
        (Finset.univ.filter (fun j : {j : Fin n // j ∈ S} => u j = true)).card := by
      intro v; unfold clauseWeight
      refine Finset.card_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).1⟩) ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, by simpa [hj.1] using hj.2⟩
      · intro j₁ _ j₂ _ h; exact congrArg Subtype.val h
      · intro ⟨j, hjS⟩ hu; rw [Finset.mem_filter] at hu
        exact ⟨j, Finset.mem_filter.mpr ⟨hjS, by simpa [hjS] using hu.2⟩, rfl⟩
    have hsum : ∀ v : {j : Fin n // j ∉ S} → Bool,
        ∑ j ∈ S, α j * (if (if hj : j ∈ S then u ⟨j, hj⟩ else v ⟨j, hj⟩) then (1 : ℝ) else -1) =
        ∑ j : {j : Fin n // j ∈ S}, α j.1 * (if u j then (1 : ℝ) else -1) := fun v => by
      rw [← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun ⟨j, hjS⟩ _ => by simp [hjS]
    simp_rw [hw, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul]
    have hsub : Fintype.card {j : Fin n // j ∉ S} = Sᶜ.card := by
      rw [Fintype.card_subtype]; congr 1; ext j; simp
    rw [hsub]; push_cast
    have h2p : (2 : ℝ) ^ Sᶜ.card ≠ 0 := by positivity
    field_simp [h2p]
  simp_rw [hconst]
  -- Transfer via S.equivFin : {j // j ∈ S} ≃ Fin (M - 1)
  let eqF : {j : Fin n // j ∈ S} ≃ Fin (M - 1) :=
    S.equivFin.trans (Fin.castOrderIso hScard).toEquiv
  let eqSet : ({j : Fin n // j ∈ S} → Bool) ≃ Finset (Fin (M - 1)) :=
    { toFun := fun u => Finset.univ.filter (fun r => u (eqF.symm r) = true)
      invFun := fun A j => decide (eqF j ∈ A)
      left_inv := fun u => by funext j; simp
      right_inv := fun A => by ext r; simp }
  let β : Fin (M - 1) → ℝ := fun r => α (eqF.symm r).1
  have hβ_nn : ∀ r : Fin (M - 1), 0 ≤ β r := fun r => hα _ (eqF.symm r).2
  have hrew :
      ∑ u : {j : Fin n // j ∈ S} → Bool,
        (if (Finset.univ.filter (fun j : {j : Fin n // j ∈ S} => u j = true)).card = k0 - 1
          then (1 : ℝ) else 0) *
          Real.exp (∑ j : {j : Fin n // j ∈ S}, α j.1 * (if u j then (1 : ℝ) else -1)) =
      ∑ A ∈ (Finset.univ : Finset (Fin (M - 1))).powersetCard (k0 - 1),
        Real.exp (∑ r : Fin (M - 1), β r * (if r ∈ A then (1 : ℝ) else -1)) := by
    rw [Fintype.sum_equiv eqSet _ (fun A =>
      (if A.card = k0 - 1 then (1 : ℝ) else 0) *
        Real.exp (∑ r : Fin (M - 1), β r * (if r ∈ A then (1 : ℝ) else -1))) (fun u => by
      have hcard : (Finset.univ.filter (fun j : {j : Fin n // j ∈ S} => u j = true)).card =
          (eqSet u).card := by
        refine Finset.card_bij (fun j _ => eqF j) ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_filter] at hj
          simp only [eqSet, Equiv.coe_fn_mk, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by simpa using hj.2⟩
        · intro j₁ _ j₂ _ h; exact eqF.injective h
        · intro r hr; simp only [eqSet, Equiv.coe_fn_mk, Finset.mem_filter] at hr
          exact ⟨eqF.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2⟩, eqF.apply_symm_apply r⟩
      have hsum : ∑ j : {j : Fin n // j ∈ S}, α j.1 * (if u j then (1 : ℝ) else -1) =
          ∑ r : Fin (M - 1), β r * (if r ∈ eqSet u then (1 : ℝ) else -1) := by
        refine Fintype.sum_equiv eqF _ _ fun j => ?_
        dsimp only [β, eqSet]; simp
      rw [hcard, hsum])]
    have hflt : ((Finset.univ : Finset (Finset (Fin (M - 1)))).filter (fun A => A.card = k0 - 1)) =
        (Finset.univ : Finset (Fin (M - 1))).powersetCard (k0 - 1) := by
      ext A; simp [Finset.mem_powersetCard]
    rw [← hflt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => by split_ifs <;> ring
  rw [hrew, hScard]
  have hsumβ : ∑ r : Fin (M - 1), β r = ∑ j ∈ S, α j := by
    rw [← Finset.sum_attach S]
    exact (Fintype.sum_equiv eqF (fun j : {j : Fin n // j ∈ S} => α j.1) β
      (fun j => by dsimp only [β]; simp)).symm
  have hsumβ2 : ∑ r : Fin (M - 1), (β r) ^ 2 = ∑ j ∈ S, (α j) ^ 2 := by
    rw [← Finset.sum_attach S]
    exact (Fintype.sum_equiv eqF (fun j : {j : Fin n // j ∈ S} => (α j.1) ^ 2) (fun r => (β r) ^ 2)
      (fun j => by dsimp only [β]; simp)).symm
  have hL3 := lemma3_slice_mgf_dominance (m := M - 1) (k := k0 - 1) (by omega) (by omega) β hβ_nn
  dsimp only at hL3
  rw [hsumβ, hsumβ2] at hL3
  have hch_pos : (0 : ℝ) < (Nat.choose (M - 1) (k0 - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k0 - 1 ≤ M - 1)
  have hμ_le : (2 * ((k0 - 1 : ℕ) : ℝ) - ((M - 1 : ℕ) : ℝ)) / ((M - 1 : ℕ) : ℝ) ≤ (t : ℝ) / (M : ℝ) := by
    have hm1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 1)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    rw [div_le_div_iff₀ hm1_pos hM_pos]
    have h1 : ((k0 - 1 : ℕ) : ℝ) = (k0 : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hk1
    have h2 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ M)
    have h3 : 2 * (k0 : ℝ) = (M : ℝ) + (t : ℝ) := by exact_mod_cast h2k0
    have h4 : (t : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : t ≤ M)
    rw [h1, h2]; nlinarith
  have hα_sum_nn : 0 ≤ ∑ j ∈ S, α j := Finset.sum_nonneg hα
  have hexp_le :
      Real.exp ((2 * ((k0 - 1 : ℕ) : ℝ) - ((M - 1 : ℕ) : ℝ)) / ((M - 1 : ℕ) : ℝ) * (∑ j ∈ S, α j) +
        (1 / 2 : ℝ) * ∑ j ∈ S, (α j) ^ 2) ≤
      Real.exp (((t : ℝ) / (M : ℝ)) * (∑ j ∈ S, α j) + (1 / 2 : ℝ) * ∑ j ∈ S, (α j) ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  unfold binomProb
  have hrewL :
      ((2 : ℝ) ^ (M - 1))⁻¹ *
        ∑ A ∈ (Finset.univ : Finset (Fin (M - 1))).powersetCard (k0 - 1),
          Real.exp (∑ r : Fin (M - 1), β r * (if r ∈ A then (1 : ℝ) else -1)) =
      (((2 : ℝ) ^ (M - 1))⁻¹ * (Nat.choose (M - 1) (k0 - 1) : ℝ)) *
        (((Nat.choose (M - 1) (k0 - 1) : ℝ))⁻¹ *
          ∑ A ∈ (Finset.univ : Finset (Fin (M - 1))).powersetCard (k0 - 1),
            Real.exp (∑ r : Fin (M - 1), β r * (if r ∈ A then (1 : ℝ) else -1))) := by
    field_simp [hch_pos.ne']
  rw [hrewL]
  exact mul_le_mul_of_nonneg_left (hL3.trans hexp_le) (by positivity)

/-- Combinatorial identity: `C(#{b ∈ J_all : h b x = true}, s) = ∑_{|J|=s, J ⊆ J_all} ∏_{b ∈ J} 1_{h b x = true}`. -/
private lemma choose_active_eq_sum_prod {n N : ℕ} (J_all : Finset (Fin N))
    (h : Fin N → Cube n → Bool) (s : ℕ) (x : Cube n) :
    (Nat.choose (J_all.filter (fun b => h b x = true)).card s : ℝ) =
      ∑ J ∈ J_all.powersetCard s, ∏ b ∈ J, indOfBool (h b) x := by
  have hterm : ∀ J ∈ J_all.powersetCard s,
      ∏ b ∈ J, indOfBool (h b) x =
      if J ⊆ J_all.filter (fun b => h b x = true) then (1 : ℝ) else 0 := by
    intro J hJ
    have hJsub : J ⊆ J_all := (Finset.mem_powersetCard.mp hJ).1
    by_cases hsub : J ⊆ J_all.filter (fun b => h b x = true)
    · rw [if_pos hsub]
      exact Finset.prod_eq_one fun b hb => by
        unfold indOfBool; rw [if_pos (Finset.mem_filter.mp (hsub hb)).2]
    · rw [if_neg hsub]
      obtain ⟨b, hbJ, hbnot⟩ := Finset.not_subset.mp hsub
      have hbx : h b x ≠ true := fun htrue =>
        hbnot (Finset.mem_filter.mpr ⟨hJsub hbJ, htrue⟩)
      exact Finset.prod_eq_zero hbJ (by unfold indOfBool; rw [if_neg hbx])
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hflt : (J_all.powersetCard s).filter (fun J => J ⊆ J_all.filter (fun b => h b x = true)) =
      (J_all.filter (fun b => h b x = true)).powersetCard s := by
    ext J; simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨_, hcard⟩, hsub⟩; exact ⟨hsub, hcard⟩
    · rintro ⟨hsub, hcard⟩; exact ⟨⟨hsub.trans (Finset.filter_subset _ _), hcard⟩, hsub⟩
  rw [hflt, Finset.card_powersetCard]

/-- Elementary inequality: `C(N, s) ≤ N^s / s!` in `ℝ`. -/
private lemma choose_le_pow_div_factorial (N s : ℕ) :
    (Nat.choose N s : ℝ) ≤ (N : ℝ) ^ s / (Nat.factorial s : ℝ) := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial s : ℝ) := by exact_mod_cast Nat.factorial_pos s
  rw [le_div_iff₀ hfac_pos]
  have hnat : Nat.choose N s * Nat.factorial s ≤ N ^ s := by
    have := Nat.descFactorial_eq_factorial_mul_choose N s
    have hle := Nat.descFactorial_le_pow N s
    linarith
  exact_mod_cast hnat

/-- Elementary inequality: `exp(u * max y 0) ≤ 1 + exp(u * y)` for all `u ≥ 0, y : ℝ`. -/
private lemma exp_mul_max_zero_le {u : ℝ} (_hu : 0 ≤ u) (y : ℝ) :
    Real.exp (u * max y 0) ≤ 1 + Real.exp (u * y) := by
  rcases le_total 0 y with hy | hy
  · rw [max_eq_left hy]; linarith
  · rw [max_eq_right hy, mul_zero, Real.exp_zero]; linarith [Real.exp_pos (u * y)]

/-- Quadratic overlap sum bound: for `A ⊆ J` (`|J| = s`), `U_pair = ⋃_{a ∈ J, c ∈ J \ {a}} (C a ∩ C c)`,
`∑_{j ∈ V} (#{b ∈ A : j ∈ C b})^2 ≤ 2 * s * (s - 1) * d_int` whenever `V ⊆ U_pair`. -/
private lemma overlap_multiplicity_sq_le {n N s d_int : ℕ}
    (C : Fin N → Finset (Fin n))
    (h_int : ∀ a b : Fin N, a ≠ b → (C a ∩ C b).card ≤ d_int)
    (J A : Finset (Fin N)) (hJs : J.card = s) (hAJ : A ⊆ J)
    (V : Finset (Fin n))
    (hV_sub : V ⊆ J.biUnion (fun a => (J.erase a).biUnion (fun c => C a ∩ C c))) :
    ∑ j ∈ V, ((A.filter (fun b => j ∈ C b)).card : ℝ) ^ 2 ≤
      2 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * (d_int : ℝ) := by
  have hsq_exp :
      ∑ j ∈ V, ((A.filter (fun b => j ∈ C b)).card : ℝ) ^ 2 =
      ∑ a ∈ A, ∑ c ∈ A, ((V ∩ (C a ∩ C c)).card : ℝ) := by
    have h1 : ∀ j ∈ V, ((A.filter (fun b => j ∈ C b)).card : ℝ) ^ 2 =
        ∑ a ∈ A, ∑ c ∈ A, if j ∈ C a ∧ j ∈ C c then (1 : ℝ) else 0 := fun j _ => by
      have hc : ((A.filter (fun b => j ∈ C b)).card : ℝ) = ∑ a ∈ A, if j ∈ C a then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole]
      rw [hc, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by split_ifs <;> simp_all
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_boole]
    congr 2; ext j; simp [Finset.mem_inter]
  rw [hsq_exp]
  have hterm : ∀ a ∈ A,
      ∑ c ∈ A, ((V ∩ (C a ∩ C c)).card : ℝ) ≤ 2 * ((s - 1 : ℕ) : ℝ) * (d_int : ℝ) := by
    intro a ha
    rw [← Finset.add_sum_erase _ _ ha, Finset.inter_self]
    -- Diagonal term: V ∩ C a ⊆ ⋃_{b ∈ J.erase a} (C a ∩ C b)
    have hdiag_sub : V ∩ C a ⊆ (J.erase a).biUnion (fun b => C a ∩ C b) := by
      intro j hj
      rw [Finset.mem_inter] at hj
      have hjU := hV_sub hj.1
      rw [Finset.mem_biUnion] at hjU
      rcases hjU with ⟨u, huJ, hjU2⟩
      rw [Finset.mem_biUnion] at hjU2
      rcases hjU2 with ⟨v, hvJ, hjuv⟩
      rw [Finset.mem_erase] at hvJ
      rw [Finset.mem_inter] at hjuv
      rw [Finset.mem_biUnion]
      by_cases hau : a = u
      · subst hau
        exact ⟨v, Finset.mem_erase.mpr ⟨hvJ.1, hvJ.2⟩, Finset.mem_inter.mpr ⟨hj.2, hjuv.2⟩⟩
      · exact ⟨u, Finset.mem_erase.mpr ⟨Ne.symm hau, huJ⟩, Finset.mem_inter.mpr ⟨hj.2, hjuv.1⟩⟩
    have hdiag_card : (V ∩ C a).card ≤ (s - 1) * d_int := by
      calc (V ∩ C a).card
          ≤ ((J.erase a).biUnion (fun b => C a ∩ C b)).card := Finset.card_le_card hdiag_sub
        _ ≤ ∑ b ∈ J.erase a, (C a ∩ C b).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ J.erase a, d_int := Finset.sum_le_sum fun b hb =>
            h_int a b (Ne.symm (Finset.mem_erase.mp hb).1)
        _ = (J.erase a).card * d_int := by simp
        _ = (s - 1) * d_int := by rw [Finset.card_erase_of_mem (hAJ ha), hJs]
    have hoff_card : ∑ c ∈ A.erase a, ((V ∩ (C a ∩ C c)).card : ℝ) ≤ ((s - 1 : ℕ) : ℝ) * (d_int : ℝ) := by
      calc ∑ c ∈ A.erase a, ((V ∩ (C a ∩ C c)).card : ℝ)
          ≤ ∑ _c ∈ A.erase a, (d_int : ℝ) := Finset.sum_le_sum fun c hc => by
            have hne : a ≠ c := Ne.symm (Finset.mem_erase.mp hc).1
            exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans (h_int a c hne)
        _ = ((A.erase a).card : ℝ) * (d_int : ℝ) := by simp
        _ ≤ ((s - 1 : ℕ) : ℝ) * (d_int : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            have hle : (A.erase a).card ≤ (J.erase a).card :=
              Finset.card_le_card (Finset.erase_subset_erase a hAJ)
            rw [Finset.card_erase_of_mem (hAJ ha), hJs] at hle
            exact_mod_cast hle
    have hdiag_R : ((V ∩ C a).card : ℝ) ≤ ((s - 1 : ℕ) : ℝ) * (d_int : ℝ) := by exact_mod_cast hdiag_card
    linarith
  calc ∑ a ∈ A, ∑ c ∈ A, ((V ∩ (C a ∩ C c)).card : ℝ)
      ≤ ∑ _a ∈ A, (2 * ((s - 1 : ℕ) : ℝ) * (d_int : ℝ)) := Finset.sum_le_sum hterm
    _ = (A.card : ℝ) * (2 * ((s - 1 : ℕ) : ℝ) * (d_int : ℝ)) := by simp
    _ ≤ (s : ℝ) * (2 * ((s - 1 : ℕ) : ℝ) * (d_int : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : A.card ≤ s := (Finset.card_le_card hAJ).trans hJs.le
        exact_mod_cast this
    _ = 2 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * (d_int : ℝ) := by ring

/-- **Lemma 4(1) (Unweighted Factorial Moment Bound via Simultaneous Overlap Revelation):**
For all `M ≥ 2`, `4 * t ≤ M` (`t % 2 = M % 2`), uniform clause size `M`, pairwise overlap `≤ d_int`,
and every `s ≥ 1` with `2 * s * d_int ≤ M`:
`E[C(N(x), s)] ≤ ((4 λ)^s / s!) * exp(16 * s * (s - 1) * Θ * ρ)`. -/
theorem lemma4_unweighted_moment {n N M t d_int s : ℕ}
    (C : Fin N → Finset (Fin n))
    (hM : 2 ≤ M) (ht_le : 4 * t ≤ M) (ht_par : t % 2 = M % 2)
    (h_card : ∀ ℓ : Fin N, (C ℓ).card = M)
    (h_int : ∀ a b : Fin N, a ≠ b → (C a ∩ C b).card ≤ d_int)
    (hs1 : 1 ≤ s) (hsd : 2 * s * d_int ≤ M) :
    let k0 := (M + t) / 2
    let q : ℝ := binomTailProb M k0
    let lam : ℝ := (N : ℝ) * q
    let Θ : ℝ := ((t : ℝ) + Real.sqrt (M : ℝ)) ^ 2 / (M : ℝ)
    let ρ : ℝ := (d_int : ℝ) / (M : ℝ)
    expectation (fun x => (Nat.choose (activeCount C k0 x) s : ℝ)) ≤
      ((4 * lam) ^ s / (Nat.factorial s : ℝ)) *
        Real.exp (16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * Θ * ρ) := by
  intro k0 q lam Θ ρ
  set u : ℝ := 4 * ((t : ℝ) + Real.sqrt (M : ℝ)) / (M : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hu_nn : 0 ≤ u := by positivity
  have hq_nn : 0 ≤ q := binomTailProb_nonneg M k0
  have hu2_d : (1 / 2 : ℝ) * (u ^ 2 * (2 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * (d_int : ℝ))) =
      16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * Θ * ρ := by
    dsimp only [u, Θ, ρ]; field_simp [hM_pos.ne']; ring
  -- Expand C(N(x), s) = ∑_{|J|=s} ∏_{b ∈ J} 1_{h_b(x) = 1}
  have hexp : ∀ x : Cube n,
      (Nat.choose (activeCount C k0 x) s : ℝ) =
      ∑ J ∈ (Finset.univ : Finset (Fin N)).powersetCard s, ∏ b ∈ J, indOfBool (clauseGate (C b) k0) x :=
    fun x => choose_active_eq_sum_prod Finset.univ (fun b => clauseGate (C b) k0) s x
  simp_rw [hexp, expectation_sum]
  -- Bound each s-tuple J independently by revealing Ω_J := ⋃_{a ≠ c ∈ J} (C a ∩ C c)
  have hper_J : ∀ J ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
      expectation (fun x => ∏ b ∈ J, indOfBool (clauseGate (C b) k0) x) ≤
        (4 * q) ^ s * Real.exp (16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * Θ * ρ) := by
    intro J hJ
    have hJs : J.card = s := (Finset.mem_powersetCard.mp hJ).2
    let Ω : Finset (Fin n) := J.biUnion (fun a => (J.erase a).biUnion (fun c => C a ∩ C c))
    rw [expectation_cond_eq Ω]
    -- Conditioned on z on Ω, clauses b ∈ J are mutually independent on fresh blocks C b \ Ω!
    have hind_z : ∀ z : Cube n,
        expectation (fun y : Cube n =>
          ∏ b ∈ J, indOfBool (clauseGate (C b) k0) (fun j => if j ∈ Ω then z j else y j)) =
        ∏ b ∈ J, binomTailProb (C b \ Ω).card (k0 - clauseWeight (C b ∩ Ω) z) := by
      intro z
      rw [expectation_indep_prod_on_compl Ω J (fun b => C b \ Ω)
        (fun b x => indOfBool (clauseGate (C b) k0) x)]
      · refine Finset.prod_congr rfl fun b _ => expectation_clauseGate_cond (C b) Ω k0 z
      · intro b _; exact Finset.disjoint_sdiff
      · intro a ha c hc hne
        rw [Finset.disjoint_left]; intro j hja hjc
        rw [Finset.mem_sdiff] at hja hjc
        apply hja.2
        exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_biUnion.mpr
          ⟨c, Finset.mem_erase.mpr ⟨hne.symm, hc⟩, Finset.mem_inter.mpr ⟨hja.1, hjc.1⟩⟩⟩
      · intro b _ x y hxy
        have hcw : clauseWeight (C b) x = clauseWeight (C b) y := by
          unfold clauseWeight; congr 1; ext j; simp only [Finset.mem_filter]
          have hmem : j ∈ C b → j ∈ Ω ∪ (C b \ Ω) := fun hjB => by
            by_cases h : j ∈ Ω
            · exact Finset.mem_union_left _ h
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hjB, h⟩)
          exact ⟨fun ⟨hjB, hxj⟩ => ⟨hjB, by rwa [← hxy j (hmem hjB)]⟩,
                 fun ⟨hjB, hyj⟩ => ⟨hjB, by rwa [hxy j (hmem hjB)]⟩⟩
        simp [indOfBool, clauseGate, hcw]
    simp_rw [hind_z]
    -- Apply Lemma 2(3) and e^{u y_+} ≤ 1 + e^{u y} to every b ∈ J!
    have hpoint : ∀ z : Cube n,
        ∏ b ∈ J, binomTailProb (C b \ Ω).card (k0 - clauseWeight (C b ∩ Ω) z) ≤
        (2 * q) ^ s * ∑ A ∈ J.powerset, Real.exp (u * ∑ b ∈ A, clauseSignedSum (C b ∩ Ω) z) := by
      intro z
      have hfac : ∀ b ∈ J,
          binomTailProb (C b \ Ω).card (k0 - clauseWeight (C b ∩ Ω) z) ≤
          (2 * q) * (1 + Real.exp (u * clauseSignedSum (C b ∩ Ω) z)) := by
        intro b hb
        have hRb_sub : C b ∩ Ω ⊆ (J.erase b).biUnion (fun c => C b ∩ C c) := by
          intro j hj; rw [Finset.mem_inter] at hj
          rcases Finset.mem_biUnion.mp hj.2 with ⟨a, haJ, hja⟩
          rcases Finset.mem_biUnion.mp hja with ⟨c, hcJ, hjac⟩
          rw [Finset.mem_erase] at hcJ; rw [Finset.mem_inter] at hjac
          rw [Finset.mem_biUnion]
          by_cases hba : b = a
          · subst hba; exact ⟨c, Finset.mem_erase.mpr ⟨hcJ.1, hcJ.2⟩, Finset.mem_inter.mpr ⟨hj.1, hjac.2⟩⟩
          · exact ⟨a, Finset.mem_erase.mpr ⟨Ne.symm hba, haJ⟩, Finset.mem_inter.mpr ⟨hj.1, hjac.1⟩⟩
        have hRb_le : (C b ∩ Ω).card ≤ (s - 1) * d_int := by
          calc (C b ∩ Ω).card
              ≤ ((J.erase b).biUnion (fun c => C b ∩ C c)).card := Finset.card_le_card hRb_sub
            _ ≤ ∑ c ∈ J.erase b, (C b ∩ C c).card := Finset.card_biUnion_le
            _ ≤ ∑ _c ∈ J.erase b, d_int := Finset.sum_le_sum fun c hc =>
                h_int b c (Ne.symm (Finset.mem_erase.mp hc).1)
            _ = (J.erase b).card * d_int := by simp
            _ = (s - 1) * d_int := by rw [Finset.card_erase_of_mem hb, hJs]
        have h2r0 : 2 * (C b ∩ Ω).card ≤ M := by
          have h1 : (C b ∩ Ω).card ≤ s * d_int := hRb_le.trans (Nat.mul_le_mul_right d_int (Nat.sub_le s 1))
          have h2 : 2 * (C b ∩ Ω).card ≤ 2 * (s * d_int) := Nat.mul_le_mul_left 2 h1
          have h3 : 2 * (s * d_int) = 2 * s * d_int := by ring
          omega
        have hFb_card : (C b \ Ω).card = M - (C b ∩ Ω).card := by
          have := Finset.card_sdiff_add_card_inter (C b) Ω
          rw [h_card b] at this; omega
        have hwR : clauseWeight (C b ∩ Ω) z ≤ (C b ∩ Ω).card := Finset.card_filter_le _ _
        have hL2 := lemma2_tail_shift hM ht_le ht_par h2r0 hwR
        dsimp only at hL2
        rw [← hFb_card] at hL2
        have hsum_eq : clauseSignedSum (C b ∩ Ω) z =
            2 * (clauseWeight (C b ∩ Ω) z : ℝ) - ((C b ∩ Ω).card : ℝ) := by
          unfold clauseSignedSum clauseWeight
          have h1 : ∀ j ∈ C b ∩ Ω, (if z j then (1 : ℝ) else -1) =
              2 * (if z j = true then (1 : ℝ) else 0) - 1 := fun j _ => by cases z j <;> norm_num
          rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
            Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [← hsum_eq] at hL2
        exact hL2.trans (mul_le_mul_of_nonneg_left (exp_mul_max_zero_le hu_nn _)
          (mul_nonneg (by norm_num) (binomTailProb_nonneg M k0)))
      have hprod_le :
          ∏ b ∈ J, binomTailProb (C b \ Ω).card (k0 - clauseWeight (C b ∩ Ω) z) ≤
          ∏ b ∈ J, ((2 * q) * (1 + Real.exp (u * clauseSignedSum (C b ∩ Ω) z))) :=
        Finset.prod_le_prod (fun b _ => binomTailProb_nonneg _ _) hfac
      rw [Finset.prod_mul_distrib, Finset.prod_const, hJs] at hprod_le
      have hexp_prod :
          ∏ b ∈ J, (1 + Real.exp (u * clauseSignedSum (C b ∩ Ω) z)) =
          ∑ A ∈ J.powerset, Real.exp (u * ∑ b ∈ A, clauseSignedSum (C b ∩ Ω) z) := by
        have hcomm : ∏ b ∈ J, (1 + Real.exp (u * clauseSignedSum (C b ∩ Ω) z)) =
            ∏ b ∈ J, (Real.exp (u * clauseSignedSum (C b ∩ Ω) z) + 1) :=
          Finset.prod_congr rfl fun _ _ => add_comm _ _
        rw [hcomm, Finset.prod_add]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.prod_const_one, mul_one, ← Real.exp_sum, ← Finset.mul_sum]
      rwa [hexp_prod] at hprod_le
    calc expectation (fun z => ∏ b ∈ J, binomTailProb (C b \ Ω).card (k0 - clauseWeight (C b ∩ Ω) z))
        ≤ expectation (fun z => (2 * q) ^ s *
            ∑ A ∈ J.powerset, Real.exp (u * ∑ b ∈ A, clauseSignedSum (C b ∩ Ω) z)) :=
          expectation_mono hpoint
      _ = (2 * q) ^ s * ∑ A ∈ J.powerset,
            expectation (fun z => Real.exp (u * ∑ b ∈ A, clauseSignedSum (C b ∩ Ω) z)) := by
          rw [expectation_const_mul, expectation_sum]
      _ ≤ (2 * q) ^ s * ∑ _A ∈ J.powerset, Real.exp (16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * Θ * ρ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A hA => ?_) (by positivity)
          have hAJ : A ⊆ J := Finset.mem_powerset.mp hA
          -- Rewrite ∑_{b ∈ A} clauseSignedSum (C b ∩ Ω) z = ∑_{j ∈ Ω} d_j * sgn(z j)
          have hlin : ∀ z : Cube n,
              u * ∑ b ∈ A, clauseSignedSum (C b ∩ Ω) z =
              ∑ j ∈ Ω, (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) * (if z j then (1 : ℝ) else -1) := by
            intro z; unfold clauseSignedSum
            have h1 : ∀ b ∈ A, ∑ j ∈ C b ∩ Ω, (if z j then (1 : ℝ) else -1) =
                ∑ j ∈ Ω, if j ∈ C b then (if z j then (1 : ℝ) else -1) else 0 := fun b _ => by
              have hflt : Ω.filter (fun j => j ∈ C b) = C b ∩ Ω := by ext j; simp [and_comm]
              rw [← Finset.sum_filter, hflt]
            rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
          simp_rw [hlin]
          refine (expectation_indep_exp_le Ω _).trans (Real.exp_le_exp.mpr ?_)
          have hsq : ∑ j ∈ Ω, (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) ^ 2 =
              u ^ 2 * ∑ j ∈ Ω, ((A.filter (fun b => j ∈ C b)).card : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [hsq, ← hu2_d]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (overlap_multiplicity_sq_le C h_int J A hJs hAJ Ω subset_rfl) (sq_nonneg u))
            (by norm_num)
      _ = (4 * q) ^ s * Real.exp (16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * Θ * ρ) := by
          rw [Finset.sum_const, Finset.card_powerset, hJs, nsmul_eq_mul]
          push_cast
          have hpow : (2 * q) ^ s * (2 : ℝ) ^ s = (4 * q) ^ s := by
            rw [← mul_pow]; congr 1; ring
          calc (2 * q) ^ s * ((2 : ℝ) ^ s * Real.exp (16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * Θ * ρ))
              = ((2 * q) ^ s * (2 : ℝ) ^ s) * Real.exp (16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * Θ * ρ) := by ring
            _ = _ := by rw [hpow]
  calc ∑ J ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
        expectation (fun x => ∏ b ∈ J, indOfBool (clauseGate (C b) k0) x)
      ≤ ∑ _J ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
          ((4 * q) ^ s * Real.exp (16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * Θ * ρ)) := Finset.sum_le_sum hper_J
    _ = (Nat.choose N s : ℝ) * ((4 * q) ^ s * Real.exp (16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * Θ * ρ)) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((N : ℝ) ^ s / (Nat.factorial s : ℝ)) *
          ((4 * q) ^ s * Real.exp (16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * Θ * ρ)) :=
        mul_le_mul_of_nonneg_right (choose_le_pow_div_factorial N s) (by positivity)
    _ = ((4 * lam) ^ s / (Nat.factorial s : ℝ)) *
          Real.exp (16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * Θ * ρ) := by
        dsimp only [lam]; rw [mul_pow, mul_pow]; ring

/-- **Lemma 4(2) (Derivative-Weighted Factorial Moment Bound):**
For all `M ≥ 2`, `4 * t ≤ M` (`t % 2 = M % 2`), uniform clause size `M`, pairwise overlap `≤ d_int`,
`ℓ : Fin N`, `i ∈ C ℓ`, and every `s ≥ 1` with `2 * s * d_int ≤ M`:
`E[∂_i h_ℓ(x) * C(N_{-ℓ}(x^{i+}), s)] ≤ I_i^{flip}(h_ℓ) * ((4 e^u λ)^s / s!) * exp((4 s + 24 s^2) Θ ρ)`. -/
theorem lemma4_deriv_moment {n N M t d_int s : ℕ}
    (C : Fin N → Finset (Fin n))
    (hM : 2 ≤ M) (ht_le : 4 * t ≤ M) (ht_par : t % 2 = M % 2)
    (h_card : ∀ ℓ : Fin N, (C ℓ).card = M)
    (h_int : ∀ a b : Fin N, a ≠ b → (C a ∩ C b).card ≤ d_int)
    (hs1 : 1 ≤ s) (hsd : 2 * s * d_int ≤ M)
    (ℓ : Fin N) {i : Fin n} (hi : i ∈ C ℓ) :
    let k0 := (M + t) / 2
    let q : ℝ := binomTailProb M k0
    let lam : ℝ := (N : ℝ) * q
    let u : ℝ := 4 * ((t : ℝ) + Real.sqrt (M : ℝ)) / (M : ℝ)
    let Θ : ℝ := ((t : ℝ) + Real.sqrt (M : ℝ)) ^ 2 / (M : ℝ)
    let ρ : ℝ := (d_int : ℝ) / (M : ℝ)
    expectation (fun x =>
      clauseDeriv (C ℓ) k0 i x *
        (Nat.choose (activeCountExcept C k0 ℓ (Function.update x i true)) s : ℝ)) ≤
      coordFlipInfl (clauseGate (C ℓ) k0) i *
        ((4 * Real.exp u * lam) ^ s / (Nat.factorial s : ℝ)) *
        Real.exp ((4 * (s : ℝ) + 24 * (s : ℝ) ^ 2) * Θ * ρ) := by
  intro k0 q lam u Θ ρ
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hu_nn : 0 ≤ u := by positivity
  have hq_nn : 0 ≤ q := binomTailProb_nonneg M k0
  have h2k0 : 2 * k0 = M + t := by omega
  have hk1 : 1 ≤ k0 := by omega
  have hI_nn : 0 ≤ coordFlipInfl (clauseGate (C ℓ) k0) i := by
    rw [coordFlipInfl_clauseGate_eq (h_card ℓ) hi hk1]; exact binomProb_nonneg _ _
  -- Expand C(N_{-ℓ}(x^{i+}), s) = ∑_{J ⊆ univ.erase ℓ, |J| = s} ∏_{b ∈ J} 1_{h_b(x^{i+}) = 1}
  have hexp : ∀ x : Cube n,
      clauseDeriv (C ℓ) k0 i x *
        (Nat.choose (activeCountExcept C k0 ℓ (Function.update x i true)) s : ℝ) =
      ∑ J ∈ ((Finset.univ : Finset (Fin N)).erase ℓ).powersetCard s,
        clauseDeriv (C ℓ) k0 i x * ∏ b ∈ J, indOfBool (clauseGate (C b) k0) (Function.update x i true) := by
    intro x
    have hact : activeCountExcept C k0 ℓ (Function.update x i true) =
        (((Finset.univ : Finset (Fin N)).erase ℓ).filter
          (fun b => clauseGate (C b) k0 (Function.update x i true) = true)).card := rfl
    rw [hact, choose_active_eq_sum_prod, Finset.mul_sum]
  simp_rw [hexp, expectation_sum]
  -- Bound each s-tuple J ⊆ univ.erase ℓ by revealing U := C ℓ ∪ ⋃_{a ≠ c ∈ J} (C a ∩ C c)!
  have hper_J : ∀ J ∈ ((Finset.univ : Finset (Fin N)).erase ℓ).powersetCard s,
      expectation (fun x =>
        clauseDeriv (C ℓ) k0 i x * ∏ b ∈ J, indOfBool (clauseGate (C b) k0) (Function.update x i true)) ≤
      coordFlipInfl (clauseGate (C ℓ) k0) i * (4 * Real.exp u * q) ^ s *
        Real.exp ((4 * (s : ℝ) + 24 * (s : ℝ) ^ 2) * Θ * ρ) := by
    intro J hJ
    have hJsub : J ⊆ (Finset.univ : Finset (Fin N)).erase ℓ := (Finset.mem_powersetCard.mp hJ).1
    have hJs : J.card = s := (Finset.mem_powersetCard.mp hJ).2
    let Ω_pair : Finset (Fin n) := J.biUnion (fun a => (J.erase a).biUnion (fun c => C a ∩ C c))
    let U : Finset (Fin n) := C ℓ ∪ Ω_pair
    have hiU : i ∈ U := Finset.mem_union_left _ hi
    rw [expectation_cond_eq U]
    -- Since clauseDeriv (C ℓ) k0 i depends only on C ℓ ⊆ U, pull it outside expectation_y!
    have hpull_z : ∀ z : Cube n,
        expectation (fun y : Cube n =>
          clauseDeriv (C ℓ) k0 i (fun j => if j ∈ U then z j else y j) *
            ∏ b ∈ J, indOfBool (clauseGate (C b) k0)
              (Function.update (fun j => if j ∈ U then z j else y j) i true)) =
        clauseDeriv (C ℓ) k0 i z *
          ∏ b ∈ J, binomTailProb (C b \ U).card (k0 - clauseWeight (C b ∩ U) (Function.update z i true)) := by
      intro z
      have hderiv_const : ∀ y : Cube n,
          clauseDeriv (C ℓ) k0 i (fun j => if j ∈ U then z j else y j) = clauseDeriv (C ℓ) k0 i z := by
        intro y
        rw [clauseDeriv_eq_ind_slice hi hk1, clauseDeriv_eq_ind_slice hi hk1]
        have hcw : clauseWeight ((C ℓ).erase i) (fun j => if j ∈ U then z j else y j) =
            clauseWeight ((C ℓ).erase i) z := by
          unfold clauseWeight; congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_erase]
          refine ⟨fun ⟨⟨hne, hjC⟩, h⟩ => ⟨⟨hne, hjC⟩, ?_⟩, fun ⟨⟨hne, hjC⟩, h⟩ => ⟨⟨hne, hjC⟩, ?_⟩⟩
          · have hjU : j ∈ U := Finset.mem_union_left Ω_pair hjC
            simpa [hjU] using h
          · have hjU : j ∈ U := Finset.mem_union_left Ω_pair hjC
            simpa [hjU] using h
        rw [hcw]
      have hupd : ∀ y : Cube n,
          Function.update (fun j => if j ∈ U then z j else y j) i true =
          (fun j => if j ∈ U then Function.update z i true j else y j) := by
        intro y; funext j
        by_cases hji : j = i
        · subst hji; simp [hiU]
        · simp [Function.update_of_ne hji]
      simp_rw [hderiv_const, hupd, expectation_const_mul]
      congr 1
      rw [expectation_indep_prod_on_compl U J (fun b => C b \ U)
        (fun b x => indOfBool (clauseGate (C b) k0) x)]
      · refine Finset.prod_congr rfl fun b _ => expectation_clauseGate_cond (C b) U k0 (Function.update z i true)
      · intro b _; exact Finset.disjoint_sdiff
      · intro a ha c hc hne
        rw [Finset.disjoint_left]; intro j hja hjc
        rw [Finset.mem_sdiff] at hja hjc
        apply hja.2
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_biUnion.mpr
          ⟨c, Finset.mem_erase.mpr ⟨hne.symm, hc⟩, Finset.mem_inter.mpr ⟨hja.1, hjc.1⟩⟩⟩)
      · intro b _ x y hxy
        have hcw : clauseWeight (C b) x = clauseWeight (C b) y := by
          unfold clauseWeight; congr 1; ext j; simp only [Finset.mem_filter]
          have hmem : j ∈ C b → j ∈ U ∪ (C b \ U) := fun hjB => by
            by_cases h : j ∈ U
            · exact Finset.mem_union_left _ h
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hjB, h⟩)
          exact ⟨fun ⟨hjB, hxj⟩ => ⟨hjB, by rwa [← hxy j (hmem hjB)]⟩,
                 fun ⟨hjB, hyj⟩ => ⟨hjB, by rwa [hxy j (hmem hjB)]⟩⟩
        simp [indOfBool, clauseGate, hcw]
    simp_rw [hpull_z]
    -- Apply Lemma 2(3) + e^{u y_+} ≤ 1 + e^{u y} for each b ∈ J
    have hpoint : ∀ z : Cube n,
        clauseDeriv (C ℓ) k0 i z *
          ∏ b ∈ J, binomTailProb (C b \ U).card (k0 - clauseWeight (C b ∩ U) (Function.update z i true)) ≤
        (2 * q) ^ s * ∑ A ∈ J.powerset,
          clauseDeriv (C ℓ) k0 i z *
            Real.exp (u * ∑ b ∈ A, clauseSignedSum (C b ∩ U) (Function.update z i true)) := by
      intro z
      have hd_nn : 0 ≤ clauseDeriv (C ℓ) k0 i z := by
        rw [clauseDeriv_eq_ind_slice hi hk1]; split_ifs <;> norm_num
      have hfac : ∀ b ∈ J,
          binomTailProb (C b \ U).card (k0 - clauseWeight (C b ∩ U) (Function.update z i true)) ≤
          (2 * q) * (1 + Real.exp (u * clauseSignedSum (C b ∩ U) (Function.update z i true))) := by
        intro b hb
        have hb_ne_ℓ : b ≠ ℓ := (Finset.mem_erase.mp (hJsub hb)).1
        have hRb_sub : C b ∩ U ⊆ (C b ∩ C ℓ) ∪ (J.erase b).biUnion (fun c => C b ∩ C c) := by
          intro j hj; rw [Finset.mem_inter] at hj
          rcases Finset.mem_union.mp hj.2 with hjℓ | hjP
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hj.1, hjℓ⟩)
          · apply Finset.mem_union_right
            rcases Finset.mem_biUnion.mp hjP with ⟨a, haJ, hja⟩
            rcases Finset.mem_biUnion.mp hja with ⟨c, hcJ, hjac⟩
            rw [Finset.mem_erase] at hcJ; rw [Finset.mem_inter] at hjac
            rw [Finset.mem_biUnion]
            by_cases hba : b = a
            · subst hba; exact ⟨c, Finset.mem_erase.mpr ⟨hcJ.1, hcJ.2⟩, Finset.mem_inter.mpr ⟨hj.1, hjac.2⟩⟩
            · exact ⟨a, Finset.mem_erase.mpr ⟨Ne.symm hba, haJ⟩, Finset.mem_inter.mpr ⟨hj.1, hjac.1⟩⟩
        have hRb_le : (C b ∩ U).card ≤ s * d_int := by
          calc (C b ∩ U).card
              ≤ ((C b ∩ C ℓ) ∪ (J.erase b).biUnion (fun c => C b ∩ C c)).card := Finset.card_le_card hRb_sub
            _ ≤ (C b ∩ C ℓ).card + ((J.erase b).biUnion (fun c => C b ∩ C c)).card := Finset.card_union_le _ _
            _ ≤ d_int + ∑ c ∈ J.erase b, (C b ∩ C c).card :=
                Nat.add_le_add (h_int b ℓ hb_ne_ℓ) Finset.card_biUnion_le
            _ ≤ d_int + ∑ _c ∈ J.erase b, d_int :=
                Nat.add_le_add_left (Finset.sum_le_sum fun c hc => h_int b c (Ne.symm (Finset.mem_erase.mp hc).1)) _
            _ = d_int + (s - 1) * d_int := by simp [Finset.card_erase_of_mem hb, hJs]
            _ = s * d_int := by
                have : 1 + (s - 1) = s := by omega
                calc d_int + (s - 1) * d_int = (1 + (s - 1)) * d_int := by ring
                  _ = s * d_int := by rw [this]
        have h2r0 : 2 * (C b ∩ U).card ≤ M := by
          have h1 : 2 * (C b ∩ U).card ≤ 2 * (s * d_int) := Nat.mul_le_mul_left 2 hRb_le
          have h2 : 2 * (s * d_int) = 2 * s * d_int := by ring
          omega
        have hFb_card : (C b \ U).card = M - (C b ∩ U).card := by
          have := Finset.card_sdiff_add_card_inter (C b) U
          rw [h_card b] at this; omega
        have hwR : clauseWeight (C b ∩ U) (Function.update z i true) ≤ (C b ∩ U).card :=
          Finset.card_filter_le _ _
        have hL2 := lemma2_tail_shift hM ht_le ht_par h2r0 hwR
        dsimp only at hL2
        rw [← hFb_card] at hL2
        have hsum_eq : clauseSignedSum (C b ∩ U) (Function.update z i true) =
            2 * (clauseWeight (C b ∩ U) (Function.update z i true) : ℝ) - ((C b ∩ U).card : ℝ) := by
          unfold clauseSignedSum clauseWeight
          have h1 : ∀ j ∈ C b ∩ U, (if Function.update z i true j then (1 : ℝ) else -1) =
              2 * (if Function.update z i true j = true then (1 : ℝ) else 0) - 1 :=
            fun j _ => by cases Function.update z i true j <;> norm_num
          rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
            Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [← hsum_eq] at hL2
        exact hL2.trans (mul_le_mul_of_nonneg_left (exp_mul_max_zero_le hu_nn _)
          (mul_nonneg (by norm_num) (binomTailProb_nonneg M k0)))
      have hprod_le :
          ∏ b ∈ J, binomTailProb (C b \ U).card (k0 - clauseWeight (C b ∩ U) (Function.update z i true)) ≤
          (2 * q) ^ s * ∑ A ∈ J.powerset,
            Real.exp (u * ∑ b ∈ A, clauseSignedSum (C b ∩ U) (Function.update z i true)) := by
        have hp := Finset.prod_le_prod (fun b _ => binomTailProb_nonneg _ _) hfac
        rw [Finset.prod_mul_distrib, Finset.prod_const, hJs] at hp
        have hexp_p :
            ∏ b ∈ J, (1 + Real.exp (u * clauseSignedSum (C b ∩ U) (Function.update z i true))) =
            ∑ A ∈ J.powerset, Real.exp (u * ∑ b ∈ A, clauseSignedSum (C b ∩ U) (Function.update z i true)) := by
          have hcomm : ∏ b ∈ J, (1 + Real.exp (u * clauseSignedSum (C b ∩ U) (Function.update z i true))) =
              ∏ b ∈ J, (Real.exp (u * clauseSignedSum (C b ∩ U) (Function.update z i true)) + 1) :=
            Finset.prod_congr rfl fun _ _ => add_comm _ _
          rw [hcomm, Finset.prod_add]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.prod_const_one, mul_one, ← Real.exp_sum, ← Finset.mul_sum]
        rwa [hexp_p] at hp
      calc clauseDeriv (C ℓ) k0 i z *
            ∏ b ∈ J, binomTailProb (C b \ U).card (k0 - clauseWeight (C b ∩ U) (Function.update z i true))
          ≤ clauseDeriv (C ℓ) k0 i z *
              ((2 * q) ^ s * ∑ A ∈ J.powerset,
                Real.exp (u * ∑ b ∈ A, clauseSignedSum (C b ∩ U) (Function.update z i true))) :=
            mul_le_mul_of_nonneg_left hprod_le hd_nn
        _ = (2 * q) ^ s * ∑ A ∈ J.powerset,
              clauseDeriv (C ℓ) k0 i z *
                Real.exp (u * ∑ b ∈ A, clauseSignedSum (C b ∩ U) (Function.update z i true)) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ => by ring
    -- Bound each A ∈ J.powerset by splitting U = {i} ⊔ (C ℓ \ {i}) ⊔ (Ω_pair \ C ℓ)!
    have hper_A : ∀ A ∈ J.powerset,
        expectation (fun z =>
          clauseDeriv (C ℓ) k0 i z *
            Real.exp (u * ∑ b ∈ A, clauseSignedSum (C b ∩ U) (Function.update z i true))) ≤
        coordFlipInfl (clauseGate (C ℓ) k0) i * (Real.exp u) ^ s *
          Real.exp ((4 * (s : ℝ) + 24 * (s : ℝ) ^ 2) * Θ * ρ) := by
      intro A hA
      have hAJ : A ⊆ J := Finset.mem_powerset.mp hA
      let S_ℓ : Finset (Fin n) := (C ℓ).erase i
      let V : Finset (Fin n) := Ω_pair \ C ℓ
      -- Disjoint 3-way partition of U = {i} ⊔ S_ℓ ⊔ V!
      have hU_part : ∀ z : Cube n,
          ∑ b ∈ A, clauseSignedSum (C b ∩ U) (Function.update z i true) =
          (∑ b ∈ A, if i ∈ C b then (1 : ℝ) else 0) +
          (∑ j ∈ S_ℓ, ((A.filter (fun b => j ∈ C b)).card : ℝ) * (if z j then (1 : ℝ) else -1)) +
          (∑ j ∈ V, ((A.filter (fun b => j ∈ C b)).card : ℝ) * (if z j then (1 : ℝ) else -1)) := by
        intro z
        have hper_b : ∀ b ∈ A,
            clauseSignedSum (C b ∩ U) (Function.update z i true) =
            (if i ∈ C b then (1 : ℝ) else 0) +
            (∑ j ∈ S_ℓ, if j ∈ C b then (if z j then (1 : ℝ) else -1) else 0) +
            (∑ j ∈ V, if j ∈ C b then (if z j then (1 : ℝ) else -1) else 0) := by
          intro b _
          unfold clauseSignedSum
          have h1 : ∑ j ∈ C b ∩ U, (if Function.update z i true j then (1 : ℝ) else -1) =
              ∑ j ∈ U, if j ∈ C b then (if Function.update z i true j then (1 : ℝ) else -1) else 0 := by
            have hflt : U.filter (fun j => j ∈ C b) = C b ∩ U := by ext j; simp [and_comm]
            rw [← Finset.sum_filter, hflt]
          rw [h1]
          have hU_eq : U = insert i (S_ℓ ∪ V) := by
            ext j; simp only [U, S_ℓ, V, Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff]
            by_cases hji : j = i
            · subst hji; simp [hi]
            · by_cases hjC : j ∈ C ℓ <;> simp [hji, hjC]
          have hi_not : i ∉ S_ℓ ∪ V := by simp [S_ℓ, V, hi]
          have hdisj_SV : Disjoint S_ℓ V := by
            rw [Finset.disjoint_left]; intro j h1 h2
            rw [Finset.mem_erase] at h1; rw [Finset.mem_sdiff] at h2; exact h2.2 h1.2
          rw [hU_eq, Finset.sum_insert hi_not, Finset.sum_union hdisj_SV]
          have hhead : (if i ∈ C b then (if Function.update z i true i then (1 : ℝ) else -1) else 0) =
              if i ∈ C b then (1 : ℝ) else 0 := by simp
          have hS : ∑ j ∈ S_ℓ, (if j ∈ C b then (if Function.update z i true j then (1 : ℝ) else -1) else 0) =
              ∑ j ∈ S_ℓ, if j ∈ C b then (if z j then (1 : ℝ) else -1) else 0 :=
            Finset.sum_congr rfl fun j hj => by
              have hne : j ≠ i := (Finset.mem_erase.mp hj).1
              simp [Function.update_of_ne hne]
          have hV : ∑ j ∈ V, (if j ∈ C b then (if Function.update z i true j then (1 : ℝ) else -1) else 0) =
              ∑ j ∈ V, if j ∈ C b then (if z j then (1 : ℝ) else -1) else 0 :=
            Finset.sum_congr rfl fun j hj => by
              have hne : j ≠ i := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
              simp [Function.update_of_ne hne]
          rw [hhead, hS, hV, add_assoc]
        rw [Finset.sum_congr rfl hper_b, Finset.sum_add_distrib, Finset.sum_add_distrib]
        congr 1; congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      set det : ℝ := ∑ b ∈ A, if i ∈ C b then (1 : ℝ) else 0
      have hdet_le : det ≤ (s : ℝ) := by
        calc det ≤ ∑ _b ∈ A, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
          _ = (A.card : ℝ) := by simp
          _ ≤ (s : ℝ) := by exact_mod_cast (Finset.card_le_card hAJ).trans hJs.le
      have hfac_z : ∀ z : Cube n,
          clauseDeriv (C ℓ) k0 i z *
            Real.exp (u * ∑ b ∈ A, clauseSignedSum (C b ∩ U) (Function.update z i true)) =
          Real.exp (u * det) *
            ((clauseDeriv (C ℓ) k0 i z *
                Real.exp (∑ j ∈ S_ℓ, (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) *
                  (if z j then (1 : ℝ) else -1))) *
              Real.exp (∑ j ∈ V, (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) *
                (if z j then (1 : ℝ) else -1))) := by
        intro z
        have h1 : u * ∑ j ∈ S_ℓ, ((A.filter (fun b => j ∈ C b)).card : ℝ) * (if z j then (1 : ℝ) else -1) =
            ∑ j ∈ S_ℓ, (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) * (if z j then (1 : ℝ) else -1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        have h2 : u * ∑ j ∈ V, ((A.filter (fun b => j ∈ C b)).card : ℝ) * (if z j then (1 : ℝ) else -1) =
            ∑ j ∈ V, (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) * (if z j then (1 : ℝ) else -1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hU_part z, mul_add, mul_add, Real.exp_add, Real.exp_add, h1, h2]; ring
      simp_rw [hfac_z, expectation_const_mul]
      -- Factor expectation of product over disjoint blocks S_ℓ and V!
      have hind_SV :
          expectation (fun z : Cube n =>
            (clauseDeriv (C ℓ) k0 i z *
              Real.exp (∑ j ∈ S_ℓ, (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) *
                (if z j then (1 : ℝ) else -1))) *
            Real.exp (∑ j ∈ V, (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) *
              (if z j then (1 : ℝ) else -1))) =
          expectation (fun z : Cube n =>
            clauseDeriv (C ℓ) k0 i z *
              Real.exp (∑ j ∈ S_ℓ, (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) *
                (if z j then (1 : ℝ) else -1))) *
          expectation (fun z : Cube n =>
            Real.exp (∑ j ∈ V, (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) *
              (if z j then (1 : ℝ) else -1))) := by
        let G : Bool → Cube n → ℝ := fun b z =>
          if b then
            clauseDeriv (C ℓ) k0 i z *
              Real.exp (∑ j ∈ S_ℓ, (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) *
                (if z j then (1 : ℝ) else -1))
          else
            Real.exp (∑ j ∈ V, (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) *
              (if z j then (1 : ℝ) else -1))
        let FB : Bool → Finset (Fin n) := fun b => if b then S_ℓ else V
        have hprod2 := expectation_indep_prod_on_compl (U := (∅ : Finset (Fin n)))
          (J := (Finset.univ : Finset Bool)) (F := FB) (g := G)
          (fun _ _ => Finset.disjoint_empty_left _)
          (fun b₁ _ b₂ _ hne => by
            cases b₁ <;> cases b₂
            · exact absurd rfl hne
            · dsimp only [FB]; rw [Finset.disjoint_left]; intro j h1 h2
              exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_erase.mp h2).2
            · dsimp only [FB]; rw [Finset.disjoint_left]; intro j h1 h2
              exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_erase.mp h1).2
            · exact absurd rfl hne)
          (fun b _ x y hxy => by
            cases b
            · dsimp only [G, FB] at *; simp only [Bool.false_eq_true, ↓reduceIte]
              congr 1; refine Finset.sum_congr rfl fun j hj => ?_
              have : x j = y j := hxy j (Finset.mem_union_right _ hj)
              rw [this]
            · dsimp only [G, FB] at *; simp only [↓reduceIte]
              have hdw : clauseDeriv (C ℓ) k0 i x = clauseDeriv (C ℓ) k0 i y := by
                rw [clauseDeriv_eq_ind_slice hi hk1, clauseDeriv_eq_ind_slice hi hk1]
                have hcw : clauseWeight ((C ℓ).erase i) x = clauseWeight ((C ℓ).erase i) y := by
                  unfold clauseWeight; congr 1; ext j
                  simp only [Finset.mem_filter]
                  exact ⟨fun ⟨hj, hx⟩ => ⟨hj, by rwa [← hxy j (Finset.mem_union_right _ hj)]⟩,
                         fun ⟨hj, hy⟩ => ⟨hj, by rwa [hxy j (Finset.mem_union_right _ hj)]⟩⟩
                rw [hcw]
              rw [hdw]; congr 2; refine Finset.sum_congr rfl fun j hj => ?_
              rw [hxy j (Finset.mem_union_right _ hj)])
          (fun _ => false)
        simp only [Finset.notMem_empty, ↓reduceIte, Fintype.prod_bool] at hprod2
        exact hprod2
      rw [hind_SV]
      -- Bound Slice MGF on S_ℓ
      have hS_mgf := expectation_clauseDeriv_mul_exp_le (h_card ℓ) hi hM ht_le ht_par
        (fun j => u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) (fun _ _ => by positivity)
      dsimp only at hS_mgf
      have hS_lin : ∑ j ∈ S_ℓ, u * ((A.filter (fun b => j ∈ C b)).card : ℝ) ≤ u * (s : ℝ) * (d_int : ℝ) := by
        rw [← Finset.mul_sum]
        have hsum_c : ∑ j ∈ S_ℓ, ((A.filter (fun b => j ∈ C b)).card : ℝ) ≤ (s : ℝ) * (d_int : ℝ) := by
          have hrew : ∑ j ∈ S_ℓ, ((A.filter (fun b => j ∈ C b)).card : ℝ) =
              ∑ b ∈ A, ((C b ∩ S_ℓ).card : ℝ) := by
            have h1 : ∀ j ∈ S_ℓ, ((A.filter (fun b => j ∈ C b)).card : ℝ) =
                ∑ b ∈ A, if j ∈ C b then (1 : ℝ) else 0 := fun j _ => by rw [Finset.sum_boole]
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_boole]; congr 2; ext j; simp [and_comm]
          rw [hrew]
          calc ∑ b ∈ A, ((C b ∩ S_ℓ).card : ℝ)
              ≤ ∑ _b ∈ A, (d_int : ℝ) := Finset.sum_le_sum fun b hb => by
                have hne : b ≠ ℓ := (Finset.mem_erase.mp (hJsub (hAJ hb))).1
                have hsub : C b ∩ S_ℓ ⊆ C b ∩ C ℓ :=
                  Finset.inter_subset_inter_left (Finset.erase_subset i (C ℓ))
                exact_mod_cast (Finset.card_le_card hsub).trans (h_int b ℓ hne)
            _ = (A.card : ℝ) * (d_int : ℝ) := by simp
            _ ≤ (s : ℝ) * (d_int : ℝ) := mul_le_mul_of_nonneg_right
                (by exact_mod_cast (Finset.card_le_card hAJ).trans hJs.le) (Nat.cast_nonneg _)
        nlinarith [hu_nn]
      have hS_sq : ∑ j ∈ S_ℓ, (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) ^ 2 ≤
          u ^ 2 * (s : ℝ) ^ 2 * (d_int : ℝ) := by
        have h1 : ∑ j ∈ S_ℓ, (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) ^ 2 ≤
            (u * (s : ℝ)) * ∑ j ∈ S_ℓ, (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          have hle_s : ((A.filter (fun b => j ∈ C b)).card : ℝ) ≤ (s : ℝ) := by
            exact_mod_cast ((Finset.card_filter_le _ _).trans (Finset.card_le_card hAJ)).trans hJs.le
          have hnn : 0 ≤ u * ((A.filter (fun b => j ∈ C b)).card : ℝ) := by positivity
          have hmul1 : u * ((A.filter (fun b => j ∈ C b)).card : ℝ) ≤ u * (s : ℝ) :=
            mul_le_mul_of_nonneg_left hle_s hu_nn
          calc (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) ^ 2
              = (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) *
                (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) := sq _
            _ ≤ (u * (s : ℝ)) * (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) :=
                mul_le_mul_of_nonneg_right hmul1 hnn
        nlinarith [mul_nonneg hu_nn (Nat.cast_nonneg (α := ℝ) s)]
      have hS_exp :
          ((t : ℝ) / (M : ℝ)) * (∑ j ∈ S_ℓ, u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) +
            (1 / 2 : ℝ) * ∑ j ∈ S_ℓ, (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) ^ 2 ≤
          (4 * (s : ℝ) + 8 * (s : ℝ) ^ 2) * Θ * ρ := by
        have hterm1 : ((t : ℝ) / (M : ℝ)) * (u * (s : ℝ) * (d_int : ℝ)) ≤ 4 * (s : ℝ) * Θ * ρ := by
          have ht_le_tM : (t : ℝ) ≤ (t : ℝ) + Real.sqrt (M : ℝ) := by linarith [Real.sqrt_nonneg (M : ℝ)]
          have heq : 4 * (s : ℝ) * Θ * ρ =
              (((t : ℝ) + Real.sqrt (M : ℝ)) / (M : ℝ)) * (u * (s : ℝ) * (d_int : ℝ)) := by
            dsimp only [u, Θ, ρ]; field_simp [hM_pos.ne']
          rw [heq]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht_le_tM hM_pos.le) (by positivity)
        have hterm2 : (1 / 2 : ℝ) * (u ^ 2 * (s : ℝ) ^ 2 * (d_int : ℝ)) = 8 * (s : ℝ) ^ 2 * Θ * ρ := by
          dsimp only [u, Θ, ρ]; field_simp [hM_pos.ne']; ring
        have h1 : ((t : ℝ) / (M : ℝ)) * (∑ j ∈ S_ℓ, u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) ≤
            ((t : ℝ) / (M : ℝ)) * (u * (s : ℝ) * (d_int : ℝ)) :=
          mul_le_mul_of_nonneg_left hS_lin (by positivity)
        linarith
      -- Bound Independent MGF on V = Ω_pair \ C ℓ
      have hV_mgf :
          expectation (fun z : Cube n =>
            Real.exp (∑ j ∈ V, (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) *
              (if z j then (1 : ℝ) else -1))) ≤
          Real.exp (16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * Θ * ρ) := by
        refine (expectation_indep_exp_le V _).trans (Real.exp_le_exp.mpr ?_)
        have hsq : ∑ j ∈ V, (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) ^ 2 =
            u ^ 2 * ∑ j ∈ V, ((A.filter (fun b => j ∈ C b)).card : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsq]
        have hOV := overlap_multiplicity_sq_le C h_int J A hJs hAJ V Finset.sdiff_subset
        have heq : (1 / 2 : ℝ) * (u ^ 2 * (2 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * (d_int : ℝ))) =
            16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * Θ * ρ := by
          dsimp only [u, Θ, ρ]; field_simp [hM_pos.ne']; ring
        rw [← heq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hOV (sq_nonneg u)) (by norm_num)
      -- Combine det, S_ℓ, and V!
      have hdet_exp : Real.exp (u * det) ≤ (Real.exp u) ^ s := by
        rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
      have hcomb_exp :
          (4 * (s : ℝ) + 8 * (s : ℝ) ^ 2) * Θ * ρ + 16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * Θ * ρ ≤
          (4 * (s : ℝ) + 24 * (s : ℝ) ^ 2) * Θ * ρ := by
        have hs_le : ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.sub_le s 1
        have hΘρ : 0 ≤ Θ * ρ := by positivity
        have h1 : 16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) ≤ 16 * (s : ℝ) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) s]
        have h2 : 16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * (Θ * ρ) ≤ 16 * (s : ℝ) ^ 2 * (Θ * ρ) :=
          mul_le_mul_of_nonneg_right h1 hΘρ
        linarith
      have hS_nn : 0 ≤ expectation (fun z : Cube n =>
          clauseDeriv (C ℓ) k0 i z *
            Real.exp (∑ j ∈ S_ℓ, (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) *
              (if z j then (1 : ℝ) else -1))) :=
        expectation_nonneg fun z => mul_nonneg (by rw [clauseDeriv_eq_ind_slice hi hk1]; split_ifs <;> norm_num)
          (Real.exp_pos _).le
      have hV_nn : 0 ≤ expectation (fun z : Cube n =>
          Real.exp (∑ j ∈ V, (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) *
            (if z j then (1 : ℝ) else -1))) :=
        expectation_nonneg fun _ => (Real.exp_pos _).le
      have hS_bd : expectation (fun z : Cube n =>
          clauseDeriv (C ℓ) k0 i z *
            Real.exp (∑ j ∈ S_ℓ, (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) *
              (if z j then (1 : ℝ) else -1))) ≤
          coordFlipInfl (clauseGate (C ℓ) k0) i * Real.exp ((4 * (s : ℝ) + 8 * (s : ℝ) ^ 2) * Θ * ρ) :=
        hS_mgf.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hS_exp) hI_nn)
      calc Real.exp (u * det) *
            (expectation (fun z : Cube n =>
              clauseDeriv (C ℓ) k0 i z *
                Real.exp (∑ j ∈ S_ℓ, (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) *
                  (if z j then (1 : ℝ) else -1))) *
             expectation (fun z : Cube n =>
              Real.exp (∑ j ∈ V, (u * ((A.filter (fun b => j ∈ C b)).card : ℝ)) *
                (if z j then (1 : ℝ) else -1))))
          ≤ (Real.exp u) ^ s *
            ((coordFlipInfl (clauseGate (C ℓ) k0) i * Real.exp ((4 * (s : ℝ) + 8 * (s : ℝ) ^ 2) * Θ * ρ)) *
              Real.exp (16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * Θ * ρ)) :=
            mul_le_mul hdet_exp (mul_le_mul hS_bd hV_mgf hV_nn (mul_nonneg hI_nn (Real.exp_pos _).le))
              (mul_nonneg hS_nn hV_nn) (by positivity)
        _ = coordFlipInfl (clauseGate (C ℓ) k0) i * (Real.exp u) ^ s *
              Real.exp ((4 * (s : ℝ) + 8 * (s : ℝ) ^ 2) * Θ * ρ +
                16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * Θ * ρ) := by
            rw [Real.exp_add]; ring
        _ ≤ coordFlipInfl (clauseGate (C ℓ) k0) i * (Real.exp u) ^ s *
              Real.exp ((4 * (s : ℝ) + 24 * (s : ℝ) ^ 2) * Θ * ρ) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcomb_exp) (by positivity)
    calc expectation (fun z =>
          clauseDeriv (C ℓ) k0 i z *
            ∏ b ∈ J, binomTailProb (C b \ U).card (k0 - clauseWeight (C b ∩ U) (Function.update z i true)))
        ≤ expectation (fun z => (2 * q) ^ s * ∑ A ∈ J.powerset,
            clauseDeriv (C ℓ) k0 i z *
              Real.exp (u * ∑ b ∈ A, clauseSignedSum (C b ∩ U) (Function.update z i true))) :=
          expectation_mono hpoint
      _ = (2 * q) ^ s * ∑ A ∈ J.powerset,
            expectation (fun z => clauseDeriv (C ℓ) k0 i z *
              Real.exp (u * ∑ b ∈ A, clauseSignedSum (C b ∩ U) (Function.update z i true))) := by
          rw [expectation_const_mul, expectation_sum]
      _ ≤ (2 * q) ^ s * ∑ _A ∈ J.powerset,
            (coordFlipInfl (clauseGate (C ℓ) k0) i * (Real.exp u) ^ s *
              Real.exp ((4 * (s : ℝ) + 24 * (s : ℝ) ^ 2) * Θ * ρ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_A) (by positivity)
      _ = coordFlipInfl (clauseGate (C ℓ) k0) i * (4 * Real.exp u * q) ^ s *
            Real.exp ((4 * (s : ℝ) + 24 * (s : ℝ) ^ 2) * Θ * ρ) := by
          rw [Finset.sum_const, Finset.card_powerset, hJs, nsmul_eq_mul]
          push_cast
          have hpow : (2 * q) ^ s * (2 : ℝ) ^ s * (Real.exp u) ^ s = (4 * Real.exp u * q) ^ s := by
            rw [← mul_pow, ← mul_pow]; congr 1; ring
          calc (2 * q) ^ s * ((2 : ℝ) ^ s *
                (coordFlipInfl (clauseGate (C ℓ) k0) i * (Real.exp u) ^ s *
                  Real.exp ((4 * (s : ℝ) + 24 * (s : ℝ) ^ 2) * Θ * ρ)))
              = coordFlipInfl (clauseGate (C ℓ) k0) i *
                  ((2 * q) ^ s * (2 : ℝ) ^ s * (Real.exp u) ^ s) *
                  Real.exp ((4 * (s : ℝ) + 24 * (s : ℝ) ^ 2) * Θ * ρ) := by ring
            _ = _ := by rw [hpow]
  have hcard_er : (((Finset.univ : Finset (Fin N)).erase ℓ).powersetCard s).card ≤ Nat.choose N s := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    exact Nat.choose_le_choose s (Nat.sub_le N 1)
  calc ∑ J ∈ ((Finset.univ : Finset (Fin N)).erase ℓ).powersetCard s,
        expectation (fun x =>
          clauseDeriv (C ℓ) k0 i x * ∏ b ∈ J, indOfBool (clauseGate (C b) k0) (Function.update x i true))
      ≤ ∑ _J ∈ ((Finset.univ : Finset (Fin N)).erase ℓ).powersetCard s,
          (coordFlipInfl (clauseGate (C ℓ) k0) i * (4 * Real.exp u * q) ^ s *
            Real.exp ((4 * (s : ℝ) + 24 * (s : ℝ) ^ 2) * Θ * ρ)) := Finset.sum_le_sum hper_J
    _ = ((((Finset.univ : Finset (Fin N)).erase ℓ).powersetCard s).card : ℝ) *
          (coordFlipInfl (clauseGate (C ℓ) k0) i * (4 * Real.exp u * q) ^ s *
            Real.exp ((4 * (s : ℝ) + 24 * (s : ℝ) ^ 2) * Θ * ρ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N : ℝ) ^ s / (Nat.factorial s : ℝ)) *
          (coordFlipInfl (clauseGate (C ℓ) k0) i * (4 * Real.exp u * q) ^ s *
            Real.exp ((4 * (s : ℝ) + 24 * (s : ℝ) ^ 2) * Θ * ρ)) :=
        mul_le_mul_of_nonneg_right
          ((show ((((Finset.univ : Finset (Fin N)).erase ℓ).powersetCard s).card : ℝ) ≤ (Nat.choose N s : ℝ)
            by exact_mod_cast hcard_er).trans (choose_le_pow_div_factorial N s))
          (by positivity)
    _ = coordFlipInfl (clauseGate (C ℓ) k0) i *
          ((4 * Real.exp u * lam) ^ s / (Nat.factorial s : ℝ)) *
          Real.exp ((4 * (s : ℝ) + 24 * (s : ℝ) ^ 2) * Θ * ρ) := by
        dsimp only [lam]; rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring

/-! ### Part 5: Lemma 5 — Influence Floor, `log(1/q)` Bound, and Paley–Zygmund Harris-FKG -/

/-- Second moment of a `±1` Rademacher sum on `Cube M` is exactly `M`. -/
private lemma rademacher_second_moment (M : ℕ) :
    expectation (n := M) (fun x => (∑ i : Fin M, if x i then (1 : ℝ) else -1) ^ 2) = (M : ℝ) := by
  have hsq : ∀ x : Cube M, (∑ i : Fin M, if x i then (1 : ℝ) else -1) ^ 2 =
      ∑ i : Fin M, ∑ j : Fin M, chi {i} x * chi {j} x := by
    intro x
    have h1 : ∀ i : Fin M, (if x i then (1 : ℝ) else -1) = -chi {i} x := fun i => by
      unfold chi; simp; cases x i <;> norm_num
    simp_rw [h1, Finset.sum_neg_distrib, neg_sq, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  simp_rw [hsq, expectation_sum]
  have hinner : ∀ i : Fin M, ∑ j : Fin M, expectation (fun x => chi {i} x * chi {j} x) = 1 := fun i => by
    simp_rw [chi_orthogonality]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; rw [if_neg]; intro h; exact hne (Finset.singleton_injective h).symm
    · simp
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Fourth moment of a `±1` Rademacher sum on `Cube M` is `≤ 3 M^2`. -/
private lemma rademacher_fourth_moment (M : ℕ) :
    expectation (n := M) (fun x => (∑ i : Fin M, if x i then (1 : ℝ) else -1) ^ 4) ≤ 3 * (M : ℝ) ^ 2 := by
  have h4 : ∀ x : Cube M, (∑ i : Fin M, if x i then (1 : ℝ) else -1) ^ 4 =
      ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, ∑ l : Fin M,
        chi (symmDiff (symmDiff {i} {j}) (symmDiff {k} {l})) x := by
    intro x
    have h1 : ∀ i : Fin M, (if x i then (1 : ℝ) else -1) = -chi {i} x := fun i => by
      unfold chi; simp; cases x i <;> norm_num
    have hsq : (∑ i : Fin M, if x i then (1 : ℝ) else -1) ^ 2 =
        ∑ i : Fin M, ∑ j : Fin M, chi (symmDiff {i} {j}) x := by
      simp_rw [h1, Finset.sum_neg_distrib, neg_sq, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => chi_mul {i} {j} x
    calc (∑ i : Fin M, if x i then (1 : ℝ) else -1) ^ 4
        = ((∑ i : Fin M, if x i then (1 : ℝ) else -1) ^ 2) *
          ((∑ i : Fin M, if x i then (1 : ℝ) else -1) ^ 2) := by ring
      _ = (∑ i : Fin M, ∑ j : Fin M, chi (symmDiff {i} {j}) x) *
          (∑ k : Fin M, ∑ l : Fin M, chi (symmDiff {k} {l}) x) := by rw [hsq]
      _ = ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, ∑ l : Fin M,
            chi (symmDiff (symmDiff {i} {j}) (symmDiff {k} {l})) x := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => chi_mul _ _ x
  simp_rw [h4, expectation_sum, expectation_chi]
  have hpoint : ∀ i j k l : Fin M,
      (if symmDiff (symmDiff ({i} : Finset (Fin M)) {j}) (symmDiff {k} {l}) = ∅ then (1 : ℝ) else 0) ≤
      (if i = j ∧ k = l then (1 : ℝ) else 0) +
      (if i = k ∧ j = l then (1 : ℝ) else 0) +
      (if i = l ∧ j = k then (1 : ℝ) else 0) := by
    intro i j k l
    by_cases hE : symmDiff (symmDiff ({i} : Finset (Fin M)) {j}) (symmDiff {k} {l}) = ∅
    · rw [if_pos hE]
      have hsd : symmDiff ({i} : Finset (Fin M)) {j} = symmDiff {k} {l} :=
        Finset.symmDiff_eq_empty.mp hE
      have hdisj : (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
        by_cases hij : i = j
        · subst hij
          rw [symmDiff_self] at hsd
          exact Or.inl ⟨rfl, Finset.singleton_injective (Finset.symmDiff_eq_empty.mp hsd.symm)⟩
        · have hi_mem : i ∈ symmDiff ({k} : Finset (Fin M)) {l} := by
            rw [← hsd, Finset.mem_symmDiff]; exact Or.inl ⟨Finset.mem_singleton_self i, by simp [hij]⟩
          have hj_mem : j ∈ symmDiff ({k} : Finset (Fin M)) {l} := by
            rw [← hsd, Finset.mem_symmDiff]; exact Or.inr ⟨Finset.mem_singleton_self j, by simp [Ne.symm hij]⟩
          rw [Finset.mem_symmDiff] at hi_mem hj_mem
          rcases hi_mem with ⟨hik, hil⟩ | ⟨hil, hik⟩ <;> rcases hj_mem with ⟨hjk, hjl⟩ | ⟨hjl, hjk⟩
          · simp at hik hjk; exact absurd (hik.trans hjk.symm) hij
          · simp at hik hjl; exact Or.inr (Or.inl ⟨hik, hjl⟩)
          · simp at hil hjk; exact Or.inr (Or.inr ⟨hil, hjk⟩)
          · simp at hil hjl; exact absurd (hil.trans hjl.symm) hij
      rcases hdisj with h1 | h2 | h3
      · rw [if_pos h1]; linarith [show (0 : ℝ) ≤ (if i = k ∧ j = l then 1 else 0) by split_ifs <;> norm_num,
          show (0 : ℝ) ≤ (if i = l ∧ j = k then 1 else 0) by split_ifs <;> norm_num]
      · rw [if_pos h2]; linarith [show (0 : ℝ) ≤ (if i = j ∧ k = l then 1 else 0) by split_ifs <;> norm_num,
          show (0 : ℝ) ≤ (if i = l ∧ j = k then 1 else 0) by split_ifs <;> norm_num]
      · rw [if_pos h3]; linarith [show (0 : ℝ) ≤ (if i = j ∧ k = l then 1 else 0) by split_ifs <;> norm_num,
          show (0 : ℝ) ≤ (if i = k ∧ j = l then 1 else 0) by split_ifs <;> norm_num]
    · rw [if_neg hE]
      linarith [show (0 : ℝ) ≤ (if i = j ∧ k = l then 1 else 0) by split_ifs <;> norm_num,
        show (0 : ℝ) ≤ (if i = k ∧ j = l then 1 else 0) by split_ifs <;> norm_num,
        show (0 : ℝ) ≤ (if i = l ∧ j = k then 1 else 0) by split_ifs <;> norm_num]
  have hsum_le :
      ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, ∑ l : Fin M,
        (if symmDiff (symmDiff ({i} : Finset (Fin M)) {j}) (symmDiff {k} {l}) = ∅ then (1 : ℝ) else 0) ≤
      (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, ∑ l : Fin M, if i = j ∧ k = l then (1 : ℝ) else 0) +
      (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, ∑ l : Fin M, if i = k ∧ j = l then (1 : ℝ) else 0) +
      (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, ∑ l : Fin M, if i = l ∧ j = k then (1 : ℝ) else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hpoint i j k l
  have hs1 : (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, ∑ l : Fin M, if i = j ∧ k = l then (1 : ℝ) else 0) =
      (M : ℝ) ^ 2 := by
    have hinner : ∀ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, ∑ l : Fin M, (if i = j ∧ k = l then (1 : ℝ) else 0) =
        (M : ℝ) := fun i => by
      rw [Finset.sum_eq_single i]
      · simp only [true_and]
        have hk : ∀ k : Fin M, ∑ l : Fin M, (if k = l then (1 : ℝ) else 0) = 1 := fun k => by
          rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hne; exact if_neg (Ne.symm hne)
          · simp
        simp_rw [hk]; simp
      · intro j _ hne; refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
        rw [if_neg]; rintro ⟨h, _⟩; exact hne h.symm
      · simp
    simp_rw [hinner]; simp [sq]
  have hs2 : (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, ∑ l : Fin M, if i = k ∧ j = l then (1 : ℝ) else 0) =
      (M : ℝ) ^ 2 := by
    have hinner : ∀ i j : Fin M, ∑ k : Fin M, ∑ l : Fin M, (if i = k ∧ j = l then (1 : ℝ) else 0) = 1 := by
      intro i j
      rw [Finset.sum_eq_single i]
      · simp only [true_and]
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hne; exact if_neg (Ne.symm hne)
        · simp
      · intro k _ hne; refine Finset.sum_eq_zero fun l _ => by rw [if_neg]; rintro ⟨h, _⟩; exact hne h.symm
      · simp
    simp_rw [hinner]; simp [sq]
  have hs3 : (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, ∑ l : Fin M, if i = l ∧ j = k then (1 : ℝ) else 0) =
      (M : ℝ) ^ 2 := by
    have hinner : ∀ i j : Fin M, ∑ k : Fin M, ∑ l : Fin M, (if i = l ∧ j = k then (1 : ℝ) else 0) = 1 := by
      intro i j
      rw [Finset.sum_eq_single j]
      · simp only [and_true]
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hne; exact if_neg (Ne.symm hne)
        · simp
      · intro k _ hne; refine Finset.sum_eq_zero fun l _ => by rw [if_neg]; rintro ⟨_, h⟩; exact hne h.symm
      · simp
    simp_rw [hinner]; simp [sq]
  linarith

/-- Fourth-moment Hölder lower bound on `E[|S_M|]`: `√(M / 3) ≤ E[|S_M|]`. -/
private lemma rademacher_abs_mean_lower (M : ℕ) :
    Real.sqrt ((M : ℝ) / 3) ≤ expectation (n := M) (fun x => |∑ i : Fin M, if x i then (1 : ℝ) else -1|) := by
  by_cases hM0 : M = 0
  · subst hM0; simp [expectation]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  set S : Cube M → ℝ := fun x => ∑ i : Fin M, if x i then (1 : ℝ) else -1
  have h2 : expectation (fun x => (S x) ^ 2) = (M : ℝ) := rademacher_second_moment M
  have h4 : expectation (fun x => (S x) ^ 4) ≤ 3 * (M : ℝ) ^ 2 := rademacher_fourth_moment M
  have hE1_nn : 0 ≤ expectation (fun x => |S x|) := expectation_nonneg fun _ => abs_nonneg _
  have hE3_nn : 0 ≤ expectation (fun x => |S x| ^ 3) := expectation_nonneg fun _ => by positivity
  -- Helper: Cauchy–Schwarz for expectation: (E[f * g])^2 ≤ E[f^2] * E[g^2]
  have hCS : ∀ f g : Cube M → ℝ,
      (expectation (fun x => f x * g x)) ^ 2 ≤
        expectation (fun x => (f x) ^ 2) * expectation (fun x => (g x) ^ 2) := by
    intro f g; unfold expectation
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Cube M)) f g
    have h2n : (0 : ℝ) ≤ ((2 : ℝ) ^ M)⁻¹ ^ 2 := by positivity
    calc (((2 : ℝ) ^ M)⁻¹ * ∑ x, f x * g x) ^ 2
        = ((2 : ℝ) ^ M)⁻¹ ^ 2 * (∑ x, f x * g x) ^ 2 := by ring
      _ ≤ ((2 : ℝ) ^ M)⁻¹ ^ 2 * ((∑ x, (f x) ^ 2) * (∑ x, (g x) ^ 2)) :=
          mul_le_mul_of_nonneg_left h h2n
      _ = (((2 : ℝ) ^ M)⁻¹ * ∑ x, (f x) ^ 2) * (((2 : ℝ) ^ M)⁻¹ * ∑ x, (g x) ^ 2) := by ring
  -- CS 1: M^2 = (E[S^2])^2 ≤ E[|S|] * E[|S|^3]
  have hcs1 : (M : ℝ) ^ 2 ≤ expectation (fun x => |S x|) * expectation (fun x => |S x| ^ 3) := by
    have h := hCS (fun x => Real.sqrt |S x|) (fun x => Real.sqrt |S x| * |S x|)
    have hL : (fun x => Real.sqrt |S x| * (Real.sqrt |S x| * |S x|)) = fun x => (S x) ^ 2 := by
      funext x; rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), ← sq, sq_abs]
    have hR1 : (fun x => (Real.sqrt |S x|) ^ 2) = fun x => |S x| := by
      funext x; exact Real.sq_sqrt (abs_nonneg _)
    have hR2 : (fun x => (Real.sqrt |S x| * |S x|) ^ 2) = fun x => |S x| ^ 3 := by
      funext x; rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
    rwa [hL, hR1, hR2, h2] at h
  -- CS 2: (E[|S|^3])^2 ≤ E[S^2] * E[S^4] ≤ 3 M^3
  have hcs2 : (expectation (fun x => |S x| ^ 3)) ^ 2 ≤ 3 * (M : ℝ) ^ 3 := by
    have h := hCS (fun x => |S x|) (fun x => (S x) ^ 2)
    have hL : (fun x => |S x| * (S x) ^ 2) = fun x => |S x| ^ 3 := by
      funext x; rw [← sq_abs (S x)]; ring
    have hR1 : (fun x => |S x| ^ 2) = fun x => (S x) ^ 2 := funext fun x => sq_abs (S x)
    have hR2 : (fun x => ((S x) ^ 2) ^ 2) = fun x => (S x) ^ 4 := funext fun x => by ring
    rw [hL, hR1, hR2, h2] at h
    exact h.trans (by nlinarith)
  -- Combine: M^4 ≤ (E[|S|])^2 * 3 M^3 → M / 3 ≤ (E[|S|])^2
  have hcomb : (M : ℝ) ^ 4 ≤ (expectation (fun x => |S x|)) ^ 2 * (3 * (M : ℝ) ^ 3) := by
    calc (M : ℝ) ^ 4 = ((M : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ (expectation (fun x => |S x|) * expectation (fun x => |S x| ^ 3)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hcs1 2
      _ = (expectation (fun x => |S x|)) ^ 2 * (expectation (fun x => |S x| ^ 3)) ^ 2 := by ring
      _ ≤ (expectation (fun x => |S x|)) ^ 2 * (3 * (M : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
  have hsq_ge : (M : ℝ) / 3 ≤ (expectation (fun x => |S x|)) ^ 2 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
    have h1 : (M : ℝ) ^ 3 * (M : ℝ) ≤ (M : ℝ) ^ 3 * ((expectation (fun x => |S x|)) ^ 2 * 3) := by linarith
    exact le_of_mul_le_mul_left h1 (by positivity)
  calc Real.sqrt ((M : ℝ) / 3)
      ≤ Real.sqrt ((expectation (fun x => |S x|)) ^ 2) := Real.sqrt_le_sqrt hsq_ge
    _ = expectation (fun x => |S x|) := Real.sqrt_sq hE1_nn

/-- **Lemma 5(1a) (Exact Flip-Influence Identity & Floor):**
For every `M ≥ 2`, `4 * t ≤ M`, `t % 2 = M % 2`, `k0 = (M + t) / 2`, and `|B| = M`:
`I_flip(h_B) = 2 * ∑_{j = k0}^M (2 j - M) p_M(j) ≥ (1/4) (t + √M) q`. -/
theorem lemma5_influence_floor {n M t : ℕ} {B : Finset (Fin n)}
    (hB : B.card = M) (hM : 2 ≤ M) (ht_le : 4 * t ≤ M) (ht_par : t % 2 = M % 2) :
    let k0 := (M + t) / 2
    totalFlipInfl (clauseGate B k0) =
      2 * ∑ j ∈ Finset.Icc k0 M, (2 * (j : ℝ) - (M : ℝ)) * binomProb M j ∧
    (1 / 4 : ℝ) * ((t : ℝ) + Real.sqrt (M : ℝ)) * binomTailProb M k0 ≤
      totalFlipInfl (clauseGate B k0) := by
  intro k0
  have h2k0 : 2 * k0 = M + t := by omega
  have hk1 : 1 ≤ k0 := by omega
  have hkM : k0 ≤ M := by omega
  -- Exact identity: I_flip(h_B) = M * binomProb (M - 1) (k0 - 1) = 2 * (M - k0 + 1) * binomProb M (k0 - 1)
  have hI_eq : totalFlipInfl (clauseGate B k0) =
      2 * ∑ j ∈ Finset.Icc k0 M, (2 * (j : ℝ) - (M : ℝ)) * binomProb M j := by
    unfold totalFlipInfl
    have hout : ∀ i : Fin n, i ∉ B → coordFlipInfl (clauseGate B k0) i = 0 := by
      intro i hi; unfold coordFlipInfl
      have h0 : ∀ x : Cube n, clauseGate B k0 x = clauseGate B k0 (flipCoord x i) := by
        intro x
        have hcw : clauseWeight B x = clauseWeight B (flipCoord x i) := by
          unfold clauseWeight; congr 1; ext j; simp only [Finset.mem_filter]
          have hne : j ∈ B → j ≠ i := fun hjB h => hi (h ▸ hjB)
          exact ⟨fun ⟨hjB, hx⟩ => ⟨hjB, by simpa [flipCoord, Function.update_of_ne (hne hjB)] using hx⟩,
                 fun ⟨hjB, hx⟩ => ⟨hjB, by simpa [flipCoord, Function.update_of_ne (hne hjB)] using hx⟩⟩
        unfold clauseGate; rw [hcw]
      have hzero : ∀ x : Cube n, (if clauseGate B k0 x ≠ clauseGate B k0 (flipCoord x i) then (1 : ℝ) else 0) = 0 :=
        fun x => if_neg (not_not.mpr (h0 x))
      unfold expectation; rw [Finset.sum_eq_zero (fun x _ => hzero x), mul_zero]
    have hsumB : ∑ i : Fin n, coordFlipInfl (clauseGate B k0) i =
        ∑ i ∈ B, coordFlipInfl (clauseGate B k0) i := by
      symm; refine Finset.sum_subset (Finset.subset_univ B) fun i _ hi => hout i hi
    rw [hsumB]
    have hconst : ∀ i ∈ B, coordFlipInfl (clauseGate B k0) i = binomProb (M - 1) (k0 - 1) :=
      fun i hi => coordFlipInfl_clauseGate_eq hB hi hk1
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hB, nsmul_eq_mul]
    rw [← lemma2_excess_identity hk1 hkM]
    unfold binomProb
    have hnat : M * Nat.choose (M - 1) (k0 - 1) = (M - k0 + 1) * Nat.choose M (k0 - 1) := by
      have h1 := nat_add_one_mul_choose (M - 1) (k0 - 1)
      rw [show M - 1 + 1 = M by omega, show k0 - 1 + 1 = k0 by omega] at h1
      have h2 := Nat.choose_succ_right_eq M (k0 - 1)
      rw [show k0 - 1 + 1 = k0 by omega, show M - (k0 - 1) = M - k0 + 1 by omega] at h2
      linarith
    have hR : (M : ℝ) * (Nat.choose (M - 1) (k0 - 1) : ℝ) =
        ((M : ℝ) - (k0 : ℝ) + 1) * (Nat.choose M (k0 - 1) : ℝ) := by
      have := congrArg (Nat.cast : ℕ → ℝ) hnat
      push_cast [hkM] at this; exact this
    have hpow : (2 : ℝ) ^ M = 2 * (2 : ℝ) ^ (M - 1) := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ]
      ring
    rw [hpow, mul_inv]
    calc (M : ℝ) * (((2 : ℝ) ^ (M - 1))⁻¹ * (Nat.choose (M - 1) (k0 - 1) : ℝ))
        = ((2 : ℝ) ^ (M - 1))⁻¹ * ((M : ℝ) * (Nat.choose (M - 1) (k0 - 1) : ℝ)) := by ring
      _ = ((2 : ℝ) ^ (M - 1))⁻¹ * (((M : ℝ) - (k0 : ℝ) + 1) * (Nat.choose M (k0 - 1) : ℝ)) := by rw [hR]
      _ = _ := by ring
  refine ⟨hI_eq, ?_⟩
  rw [hI_eq]
  -- Lower bound 1: ∑_{j = k0}^M (2j - M) p(j) ≥ t * q
  have hlb_t : (t : ℝ) * binomTailProb M k0 ≤
      ∑ j ∈ Finset.Icc k0 M, (2 * (j : ℝ) - (M : ℝ)) * binomProb M j := by
    rw [binomTailProb_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (binomProb_nonneg _ _)
    have hj_ge : k0 ≤ j := (Finset.mem_Icc.mp hj).1
    have hR : (M : ℝ) + (t : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast (by omega : M + t ≤ 2 * j)
    linarith
  -- Lower bound 2: ∑_{j = k0}^M (2j - M) p(j) ≥ (1/2) * E[|S_M|] * q ≥ (1/2) * √(M/3) * q
  have hlb_sqrt : (1 / 2 : ℝ) * Real.sqrt ((M : ℝ) / 3) * binomTailProb M k0 ≤
      ∑ j ∈ Finset.Icc k0 M, (2 * (j : ℝ) - (M : ℝ)) * binomProb M j := by
    -- Express E[|S_M|] = 2 * ∑_{j = ⌈M/2⌉}^M (2j - M) p_M(j)
    set kmin := (M + 1) / 2
    have hkmin_le : kmin ≤ k0 := by omega
    have hEabs_eq :
        expectation (n := M) (fun x => |∑ i : Fin M, if x i then (1 : ℝ) else -1|) =
        2 * ∑ j ∈ Finset.Icc kmin M, (2 * (j : ℝ) - (M : ℝ)) * binomProb M j := by
      -- Map Cube M ↔ Finset (Fin M) grouped by cardinality j
      have hcube_bin :
          expectation (n := M) (fun x => |∑ i : Fin M, if x i then (1 : ℝ) else -1|) =
          ∑ j ∈ Finset.range (M + 1), |2 * (j : ℝ) - (M : ℝ)| * binomProb M j := by
        unfold expectation binomProb
        have hpull :
            ∑ j ∈ Finset.range (M + 1), |2 * (j : ℝ) - (M : ℝ)| * (((2 : ℝ) ^ M)⁻¹ * (Nat.choose M j : ℝ)) =
            ((2 : ℝ) ^ M)⁻¹ * ∑ j ∈ Finset.range (M + 1), |2 * (j : ℝ) - (M : ℝ)| * (Nat.choose M j : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hpull]; congr 1
        let eqv : Cube M ≃ Finset (Fin M) :=
          { toFun := fun x => Finset.univ.filter (fun i => x i = true)
            invFun := fun S i => decide (i ∈ S)
            left_inv := fun x => by funext i; simp
            right_inv := fun S => by ext i; simp }
        have hsum_x : ∀ x : Cube M,
            (∑ i : Fin M, if x i then (1 : ℝ) else -1) = 2 * ((eqv x).card : ℝ) - (M : ℝ) := by
          intro x
          have h1 : ∀ i : Fin M, (if x i then (1 : ℝ) else -1) =
              2 * (if x i = true then (1 : ℝ) else 0) - 1 := fun i => by cases x i <;> norm_num
          simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; rfl
        rw [Fintype.sum_equiv eqv _ (fun S => |2 * (S.card : ℝ) - (M : ℝ)|) (fun x => by rw [hsum_x])]
        have hbi : (Finset.univ : Finset (Finset (Fin M))) =
            (Finset.range (M + 1)).biUnion (fun j => (Finset.univ : Finset (Fin M)).powersetCard j) := by
          ext S; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
            Finset.mem_powersetCard, Finset.subset_univ, true_and, true_iff]
          exact ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S), rfl⟩
        rw [hbi, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hconst : ∀ S ∈ (Finset.univ : Finset (Fin M)).powersetCard j,
              |2 * (S.card : ℝ) - (M : ℝ)| = |2 * (j : ℝ) - (M : ℝ)| := fun S hS => by
            rw [(Finset.mem_powersetCard.mp hS).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        · intro j₁ _ j₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro S h1 h2
          rw [Finset.mem_powersetCard] at h1 h2; exact hne (h1.2.symm.trans h2.2)
      rw [hcube_bin]
      have hsplit : Finset.range (M + 1) = Finset.range kmin ∪ Finset.Icc kmin M := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.range kmin) (Finset.Icc kmin M) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hR : ∑ j ∈ Finset.Icc kmin M, |2 * (j : ℝ) - (M : ℝ)| * binomProb M j =
          ∑ j ∈ Finset.Icc kmin M, (2 * (j : ℝ) - (M : ℝ)) * binomProb M j :=
        Finset.sum_congr rfl fun j hj => by
          have : (M : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hj).1; omega : M ≤ 2 * j)
          rw [abs_of_nonneg (by linarith)]
      have hL : ∑ j ∈ Finset.range kmin, |2 * (j : ℝ) - (M : ℝ)| * binomProb M j =
          ∑ j ∈ Finset.Icc kmin M, (2 * (j : ℝ) - (M : ℝ)) * binomProb M j := by
        have hmid : ∑ j ∈ Finset.Icc kmin M, (2 * (j : ℝ) - (M : ℝ)) * binomProb M j =
            ∑ j ∈ Finset.Icc (M / 2 + 1) M, (2 * (j : ℝ) - (M : ℝ)) * binomProb M j := by
          symm
          refine Finset.sum_subset (fun j hj => by rw [Finset.mem_Icc] at hj ⊢; omega) fun j hj hnot => ?_
          rw [Finset.mem_Icc] at hj hnot
          have hR2 : 2 * (j : ℝ) = (M : ℝ) := by exact_mod_cast (by omega : 2 * j = M)
          rw [hR2, sub_self, zero_mul]
        rw [hmid]
        refine Finset.sum_bij (fun j _ => M - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
        · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
        · intro k hk; rw [Finset.mem_Icc] at hk
          exact ⟨M - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj; rw [Finset.mem_range] at hj
          have hjM : j ≤ M := by omega
          have hlt : 2 * (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 * j ≤ M)
          rw [abs_of_nonpos (by linarith), Nat.cast_sub hjM]
          have hp : binomProb M (M - j) = binomProb M j := by unfold binomProb; rw [Nat.choose_symm hjM]
          rw [hp]; ring
      rw [hL, hR]; ring
    -- Monotonicity of conditional mean: (∑_{kmin}^M (2j - M) p(j)) * T(k0) ≤ (∑_{k0}^M (2j - M) p(j)) * T(kmin)
    have hmono :
        (∑ j ∈ Finset.Icc kmin M, (2 * (j : ℝ) - (M : ℝ)) * binomProb M j) * binomTailProb M k0 ≤
        (∑ j ∈ Finset.Icc k0 M, (2 * (j : ℝ) - (M : ℝ)) * binomProb M j) * binomTailProb M kmin := by
      set A := Finset.Ico kmin k0
      set B_set := Finset.Icc k0 M
      have hunion : Finset.Icc kmin M = A ∪ B_set := by
        ext j; simp only [A, B_set, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint A B_set := by
        rw [Finset.disjoint_left]; intro j h1 h2
        rw [Finset.mem_Ico] at h1; rw [Finset.mem_Icc] at h2; omega
      rw [binomTailProb_eq_sum, binomTailProb_eq_sum, hunion, Finset.sum_union hdisj,
          Finset.sum_union hdisj, add_mul, mul_add]
      have hcross :
          (∑ a ∈ A, (2 * (a : ℝ) - (M : ℝ)) * binomProb M a) * (∑ b ∈ B_set, binomProb M b) ≤
          (∑ b ∈ B_set, (2 * (b : ℝ) - (M : ℝ)) * binomProb M b) * (∑ a ∈ A, binomProb M a) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
        have hab : (a : ℝ) ≤ (b : ℝ) := by
          exact_mod_cast (by have := (Finset.mem_Ico.mp ha).2; have := (Finset.mem_Icc.mp hb).1; omega : a ≤ b)
        have hp_nn : 0 ≤ binomProb M a * binomProb M b :=
          mul_nonneg (binomProb_nonneg _ _) (binomProb_nonneg _ _)
        nlinarith
      linarith
    have hTmin_le1 : binomTailProb M kmin ≤ 1 := binomTailProb_le_one M kmin
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc k0 M, (2 * (j : ℝ) - (M : ℝ)) * binomProb M j :=
      Finset.sum_nonneg fun j hj => mul_nonneg (by
        have : (M : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hj).1; omega : M ≤ 2 * j)
        linarith) (binomProb_nonneg _ _)
    have hsqrt_le : (1 / 2 : ℝ) * Real.sqrt ((M : ℝ) / 3) ≤
        ∑ j ∈ Finset.Icc kmin M, (2 * (j : ℝ) - (M : ℝ)) * binomProb M j := by
      have h := rademacher_abs_mean_lower M
      rw [hEabs_eq] at h; linarith
    calc (1 / 2 : ℝ) * Real.sqrt ((M : ℝ) / 3) * binomTailProb M k0
        ≤ (∑ j ∈ Finset.Icc kmin M, (2 * (j : ℝ) - (M : ℝ)) * binomProb M j) * binomTailProb M k0 :=
          mul_le_mul_of_nonneg_right hsqrt_le (binomTailProb_nonneg _ _)
      _ ≤ (∑ j ∈ Finset.Icc k0 M, (2 * (j : ℝ) - (M : ℝ)) * binomProb M j) * binomTailProb M kmin := hmono
      _ ≤ (∑ j ∈ Finset.Icc k0 M, (2 * (j : ℝ) - (M : ℝ)) * binomProb M j) * 1 :=
          mul_le_mul_of_nonneg_left hTmin_le1 hsum_nn
      _ = _ := mul_one _
  -- Combine hlb_t and hlb_sqrt: 2 * S ≥ t * q + (1/2) √(M/3) * q ≥ (1/4)(t + √M) q!
  have hsqrt3 : (1 / 2 : ℝ) * Real.sqrt (M : ℝ) ≤ Real.sqrt ((M : ℝ) / 3) := by
    have hsq : ((1 / 2 : ℝ) * Real.sqrt (M : ℝ)) ^ 2 ≤ (Real.sqrt ((M : ℝ) / 3)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) M]
    nlinarith [Real.sqrt_nonneg (M : ℝ), Real.sqrt_nonneg ((M : ℝ) / 3)]
  have hq_nn : 0 ≤ binomTailProb M k0 := binomTailProb_nonneg M k0
  nlinarith

/-- **Lemma 5(1b) (3-Line Coin-Splitting `log(1/q)` Bound):**
For `M ≥ 36`, `4 * t ≤ M`, `t % 2 = M % 2`, `k0 = (M + t) / 2`:
`0 < q` and `Real.log (1 / q) ≤ 2 * (t + √M)`. -/
theorem lemma5_log_inv_q {M t : ℕ} (hM : 36 ≤ M) (ht_le : 4 * t ≤ M) (ht_par : t % 2 = M % 2) :
    let k0 := (M + t) / 2
    0 < binomTailProb M k0 ∧
    Real.log (1 / binomTailProb M k0) ≤ 2 * ((t : ℝ) + Real.sqrt (M : ℝ)) := by
  intro k0
  have h2k0 : 2 * k0 = M + t := by omega
  have htM : t ≤ M := by omega
  -- Coin splitting: M = t + (M - t) → q ≥ 2^{-t} * binomTailProb (M - t) ((M - t + 1) / 2) ≥ 2^{-(t + 1)}!
  have hq_ge : ((2 : ℝ) ^ (t + 1))⁻¹ ≤ binomTailProb M k0 := by
    have hhalf := binomTailProb_half_ge (M - t)
    have hstep : ((2 : ℝ) ^ t)⁻¹ * binomTailProb (M - t) ((M - t + 1) / 2) ≤ binomTailProb M k0 := by
      unfold binomTailProb
      have hpow : (2 : ℝ) ^ M = (2 : ℝ) ^ t * (2 : ℝ) ^ (M - t) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, mul_inv, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
      -- For each b ∈ Icc ((M - t + 1)/2) (M - t), j = t + b ∈ Icc k0 M and C(M - t, b) ≤ C(M, t + b)!
      have hterm : ∀ b ∈ Finset.Icc ((M - t + 1) / 2) (M - t),
          (Nat.choose (M - t) b : ℝ) ≤ (Nat.choose M (t + b) : ℝ) := by
        intro b _
        have hv : Nat.choose M (t + b) = ∑ p ∈ Finset.antidiagonal (t + b), Nat.choose t p.1 * Nat.choose (M - t) p.2 := by
          have := Nat.add_choose_eq t (M - t) (t + b)
          rwa [show t + (M - t) = M by omega] at this
        have hsing : Nat.choose t t * Nat.choose (M - t) b ≤ Nat.choose M (t + b) := by
          rw [hv]
          exact Finset.single_le_sum (f := fun p : ℕ × ℕ => Nat.choose t p.1 * Nat.choose (M - t) p.2)
            (fun _ _ => Nat.zero_le _) (a := (t, b)) (Finset.mem_antidiagonal.mpr rfl)
        rw [Nat.choose_self, one_mul] at hsing
        exact_mod_cast hsing
      calc ∑ b ∈ Finset.Icc ((M - t + 1) / 2) (M - t), (Nat.choose (M - t) b : ℝ)
          ≤ ∑ b ∈ Finset.Icc ((M - t + 1) / 2) (M - t), (Nat.choose M (t + b) : ℝ) :=
            Finset.sum_le_sum hterm
        _ = ∑ j ∈ (Finset.Icc ((M - t + 1) / 2) (M - t)).image (fun b => t + b), (Nat.choose M j : ℝ) := by
            rw [Finset.sum_image (fun a _ b _ h => by omega)]
        _ ≤ ∑ j ∈ Finset.Icc k0 M, (Nat.choose M j : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
              rcases Finset.mem_image.mp hj with ⟨b, hb, rfl⟩
              rw [Finset.mem_Icc] at hb ⊢; omega) (fun _ _ _ => Nat.cast_nonneg _)
    calc ((2 : ℝ) ^ (t + 1))⁻¹ = ((2 : ℝ) ^ t)⁻¹ * (1 / 2 : ℝ) := by rw [pow_succ]; ring
      _ ≤ ((2 : ℝ) ^ t)⁻¹ * binomTailProb (M - t) ((M - t + 1) / 2) :=
          mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ ≤ binomTailProb M k0 := hstep
  have hq_pos : 0 < binomTailProb M k0 := lt_of_lt_of_le (by positivity) hq_ge
  refine ⟨hq_pos, ?_⟩
  have hinv_le : 1 / binomTailProb M k0 ≤ (2 : ℝ) ^ (t + 1) := by
    rw [div_le_iff₀ hq_pos]
    have := mul_le_mul_of_nonneg_right hq_ge (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (t + 1))
    rw [inv_mul_cancel₀ (by positivity)] at this
    linarith
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hsqrtM : (6 : ℝ) ≤ Real.sqrt (M : ℝ) := by
    have : (6 : ℝ) ^ 2 ≤ (M : ℝ) := by norm_num; exact_mod_cast hM
    calc (6 : ℝ) = Real.sqrt ((6 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt this
  calc Real.log (1 / binomTailProb M k0)
      ≤ Real.log ((2 : ℝ) ^ (t + 1)) := Real.log_le_log (by positivity) hinv_le
    _ = ((t + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (t + 1)
    _ ≤ ((t + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg _)
    _ = (t : ℝ) + 1 := by push_cast; ring
    _ ≤ 2 * ((t : ℝ) + Real.sqrt (M : ℝ)) := by linarith [Nat.cast_nonneg (α := ℝ) t]

/-- **Lemma 5(1c) (4-Line Chernoff Bound on `Θ`):**
For `M ≥ 2`, `4 * t ≤ M`, `t % 2 = M % 2`, `k0 = (M + t) / 2`:
`Θ = (t + √M)^2 / M ≤ 4 * Real.log (1 / q) + 2`. -/
theorem lemma5_theta_le_log_inv_q {M t : ℕ} (hM : 2 ≤ M) (ht_le : 4 * t ≤ M) (ht_par : t % 2 = M % 2) :
    let k0 := (M + t) / 2
    ((t : ℝ) + Real.sqrt (M : ℝ)) ^ 2 / (M : ℝ) ≤ 4 * Real.log (1 / binomTailProb M k0) + 2 := by
  intro k0
  have h2k0 : 2 * k0 = M + t := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hq_pos : 0 < binomTailProb M k0 := by
    rw [binomTailProb_eq_sum]
    exact lt_of_lt_of_le (mul_pos (by positivity) (by exact_mod_cast Nat.choose_pos (by omega : k0 ≤ M)))
      (Finset.single_le_sum (fun _ _ => binomProb_nonneg _ _) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  -- Chernoff at η = t / M: q ≤ exp(-t^2 / (2 M))
  set η : ℝ := (t : ℝ) / (M : ℝ)
  have hη_nn : 0 ≤ η := by positivity
  have hq_eq : binomTailProb M k0 =
      expectation (n := M) (fun x => indOfBool (clauseGate Finset.univ k0) x) := by
    have h := expectation_clauseGate_cond (n := M) Finset.univ ∅ k0 (fun _ => false)
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin,
      Finset.inter_empty, clauseWeight, Finset.filter_empty, Finset.card_empty, Nat.sub_zero] at h
    exact h.symm
  have hmarkov : binomTailProb M k0 * Real.exp (η * (t : ℝ)) ≤
      expectation (n := M) (fun x => Real.exp (∑ j : Fin M, η * (if x j then (1 : ℝ) else -1))) := by
    rw [hq_eq, mul_comm, ← expectation_const_mul]
    refine expectation_mono fun x => ?_
    unfold indOfBool clauseGate
    by_cases hact : k0 ≤ clauseWeight Finset.univ x
    · simp only [decide_eq_true_eq, hact, ↓reduceIte, mul_one]
      apply Real.exp_le_exp.mpr
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hη_nn
      have hsum : (∑ j : Fin M, if x j then (1 : ℝ) else -1) = 2 * (clauseWeight Finset.univ x : ℝ) - (M : ℝ) := by
        unfold clauseWeight
        have h1 : ∀ j : Fin M, (if x j then (1 : ℝ) else -1) =
            2 * (if x j = true then (1 : ℝ) else 0) - 1 := fun j => by cases x j <;> norm_num
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [hsum]
      have hR : (M : ℝ) + (t : ℝ) ≤ 2 * (clauseWeight Finset.univ x : ℝ) := by
        exact_mod_cast (by omega : M + t ≤ 2 * clauseWeight Finset.univ x)
      linarith
    · simp only [decide_eq_true_eq, hact, ↓reduceIte, mul_zero]
      exact (Real.exp_pos _).le
  have hmgf := expectation_indep_exp_le (n := M) Finset.univ (fun _ => η)
  have hmgf_simp : (1 / 2 : ℝ) * ∑ _j : Fin M, η ^ 2 = (t : ℝ) ^ 2 / (2 * (M : ℝ)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, η]
    field_simp [hM_pos.ne']
  rw [hmgf_simp] at hmgf
  have hq_exp : binomTailProb M k0 ≤ Real.exp (-((t : ℝ) ^ 2 / (2 * (M : ℝ)))) := by
    have h1 := hmarkov.trans hmgf
    have hηt : η * (t : ℝ) = (t : ℝ) ^ 2 / (M : ℝ) := by dsimp only [η]; ring
    rw [hηt] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-((t : ℝ) ^ 2 / (M : ℝ)))).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, ← Real.exp_add] at h2
    have h3 : (t : ℝ) ^ 2 / (2 * (M : ℝ)) + -((t : ℝ) ^ 2 / (M : ℝ)) = -((t : ℝ) ^ 2 / (2 * (M : ℝ))) := by ring
    rwa [h3] at h2
  have hlog_ge : (t : ℝ) ^ 2 / (2 * (M : ℝ)) ≤ Real.log (1 / binomTailProb M k0) := by
    have hinv : Real.exp ((t : ℝ) ^ 2 / (2 * (M : ℝ))) ≤ 1 / binomTailProb M k0 := by
      rw [le_div_iff₀ hq_pos]
      have := mul_le_mul_of_nonneg_left hq_exp (Real.exp_pos ((t : ℝ) ^ 2 / (2 * (M : ℝ)))).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    calc (t : ℝ) ^ 2 / (2 * (M : ℝ))
        = Real.log (Real.exp ((t : ℝ) ^ 2 / (2 * (M : ℝ)))) := (Real.log_exp _).symm
      _ ≤ Real.log (1 / binomTailProb M k0) := Real.log_le_log (Real.exp_pos _) hinv
  have hsq_le : ((t : ℝ) + Real.sqrt (M : ℝ)) ^ 2 ≤ 2 * (t : ℝ) ^ 2 + 2 * (M : ℝ) := by
    have : 0 ≤ ((t : ℝ) - Real.sqrt (M : ℝ)) ^ 2 := sq_nonneg _
    have hsqM : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt hM_pos.le
    nlinarith
  calc ((t : ℝ) + Real.sqrt (M : ℝ)) ^ 2 / (M : ℝ)
      ≤ (2 * (t : ℝ) ^ 2 + 2 * (M : ℝ)) / (M : ℝ) := div_le_div_of_nonneg_right hsq_le hM_pos.le
    _ = 4 * ((t : ℝ) ^ 2 / (2 * (M : ℝ))) + 2 := by field_simp [hM_pos.ne']; ring
    _ ≤ 4 * Real.log (1 / binomTailProb M k0) + 2 := by linarith

/-- Paley–Zygmund lower-tail bound for a Rademacher sum `S_{M_r}`:
`Pr(S_{M_r} < -(1/2) √M_r) ≥ 3/32` for every `M_r ≥ 1`. -/
private lemma rademacher_paley_zygmund {M_r : ℕ} (hMr : 1 ≤ M_r) :
    (3 / 32 : ℝ) ≤
      expectation (n := M_r) (fun x =>
        if (∑ i : Fin M_r, if x i then (1 : ℝ) else -1) < -(1 / 2 : ℝ) * Real.sqrt (M_r : ℝ)
        then (1 : ℝ) else 0) := by
  have hMr_pos : (0 : ℝ) < (M_r : ℝ) := by exact_mod_cast hMr
  set S : Cube M_r → ℝ := fun x => ∑ i : Fin M_r, if x i then (1 : ℝ) else -1
  -- Step 1: Pr(S^2 > M_r / 4) ≥ 3/16 via Paley–Zygmund on Z = S^2
  have hpz : (3 / 16 : ℝ) ≤
      expectation (n := M_r) (fun x => if (M_r : ℝ) / 4 < (S x) ^ 2 then (1 : ℝ) else 0) := by
    have hsplit : (3 / 4 : ℝ) * (M_r : ℝ) ≤
        expectation (fun x => (S x) ^ 2 * (if (M_r : ℝ) / 4 < (S x) ^ 2 then (1 : ℝ) else 0)) := by
      have hpoint : ∀ x : Cube M_r,
          (S x) ^ 2 ≤ (M_r : ℝ) / 4 + (S x) ^ 2 * (if (M_r : ℝ) / 4 < (S x) ^ 2 then (1 : ℝ) else 0) := by
        intro x; split_ifs with h
        · linarith
        · push Not at h; linarith
      have hm := expectation_mono hpoint
      rw [rademacher_second_moment M_r, expectation_add, expectation_const] at hm
      linarith
    -- Cauchy–Schwarz: (E[S^2 * 1_E])^2 ≤ E[S^4] * E[1_E]
    have hCS :
        (expectation (fun x => (S x) ^ 2 * (if (M_r : ℝ) / 4 < (S x) ^ 2 then (1 : ℝ) else 0))) ^ 2 ≤
        expectation (fun x => (S x) ^ 4) *
          expectation (fun x => if (M_r : ℝ) / 4 < (S x) ^ 2 then (1 : ℝ) else 0) := by
      unfold expectation
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Cube M_r))
        (fun x => (S x) ^ 2) (fun x => if (M_r : ℝ) / 4 < (S x) ^ 2 then (1 : ℝ) else 0)
      have h4eq : (∑ x : Cube M_r, ((S x) ^ 2) ^ 2) = ∑ x : Cube M_r, (S x) ^ 4 :=
        Finset.sum_congr rfl fun _ _ => by ring
      have h1eq : (∑ x : Cube M_r, (if (M_r : ℝ) / 4 < (S x) ^ 2 then (1 : ℝ) else 0) ^ 2) =
          ∑ x : Cube M_r, if (M_r : ℝ) / 4 < (S x) ^ 2 then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun _ _ => by split_ifs <;> norm_num
      rw [h4eq, h1eq] at h
      have h2n : (0 : ℝ) ≤ ((2 : ℝ) ^ M_r)⁻¹ ^ 2 := by positivity
      calc (((2 : ℝ) ^ M_r)⁻¹ * ∑ x, (S x) ^ 2 * if (M_r : ℝ) / 4 < (S x) ^ 2 then 1 else 0) ^ 2
          = ((2 : ℝ) ^ M_r)⁻¹ ^ 2 * (∑ x, (S x) ^ 2 * if (M_r : ℝ) / 4 < (S x) ^ 2 then 1 else 0) ^ 2 := by ring
        _ ≤ ((2 : ℝ) ^ M_r)⁻¹ ^ 2 * ((∑ x, (S x) ^ 4) * (∑ x, if (M_r : ℝ) / 4 < (S x) ^ 2 then 1 else 0)) :=
            mul_le_mul_of_nonneg_left h h2n
        _ = _ := by ring
    have h4 := rademacher_fourth_moment M_r
    have hE_nn : 0 ≤ expectation (n := M_r) (fun x => if (M_r : ℝ) / 4 < (S x) ^ 2 then (1 : ℝ) else 0) :=
      expectation_nonneg fun _ => by split_ifs <;> norm_num
    have hsq : ((3 / 4 : ℝ) * (M_r : ℝ)) ^ 2 ≤
        (3 * (M_r : ℝ) ^ 2) * expectation (n := M_r) (fun x => if (M_r : ℝ) / 4 < (S x) ^ 2 then (1 : ℝ) else 0) :=
      (pow_le_pow_left₀ (by positivity) hsplit 2).trans (hCS.trans (mul_le_mul_of_nonneg_right h4 hE_nn))
    have hM2_pos : (0 : ℝ) < (M_r : ℝ) ^ 2 := by positivity
    nlinarith
  -- Step 2: By sign symmetry x ↦ !x, Pr(S^2 > M_r / 4) = 2 * Pr(S < -(1/2) √M_r)
  have hsymm :
      expectation (n := M_r) (fun x => if (M_r : ℝ) / 4 < (S x) ^ 2 then (1 : ℝ) else 0) =
      2 * expectation (n := M_r) (fun x => if S x < -(1 / 2 : ℝ) * Real.sqrt (M_r : ℝ) then (1 : ℝ) else 0) := by
    let negEqv : Cube M_r ≃ Cube M_r :=
      { toFun := fun x i => !x i
        invFun := fun x i => !x i
        left_inv := fun x => by funext i; simp
        right_inv := fun x => by funext i; simp }
    have hS_neg : ∀ x : Cube M_r, S (negEqv x) = -S x := fun x => by
      dsimp only [S, negEqv]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by cases h : x i <;> simp [h]
    have hpos_eq_neg :
        expectation (n := M_r) (fun x => if (1 / 2 : ℝ) * Real.sqrt (M_r : ℝ) < S x then (1 : ℝ) else 0) =
        expectation (n := M_r) (fun x => if S x < -(1 / 2 : ℝ) * Real.sqrt (M_r : ℝ) then (1 : ℝ) else 0) := by
      unfold expectation; congr 1
      refine Fintype.sum_equiv negEqv _ _ fun x => ?_
      rw [hS_neg x]
      have hiff : (1 / 2 : ℝ) * Real.sqrt (M_r : ℝ) < S x ↔ -S x < -(1 / 2 : ℝ) * Real.sqrt (M_r : ℝ) := by
        constructor <;> intro h <;> linarith
      by_cases h : (1 / 2 : ℝ) * Real.sqrt (M_r : ℝ) < S x
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun hc => h (hiff.mpr hc))]
    have hpart : ∀ x : Cube M_r,
        (if (M_r : ℝ) / 4 < (S x) ^ 2 then (1 : ℝ) else 0) =
        (if (1 / 2 : ℝ) * Real.sqrt (M_r : ℝ) < S x then (1 : ℝ) else 0) +
        (if S x < -(1 / 2 : ℝ) * Real.sqrt (M_r : ℝ) then (1 : ℝ) else 0) := by
      intro x
      have hsq_half : ((1 / 2 : ℝ) * Real.sqrt (M_r : ℝ)) ^ 2 = (M_r : ℝ) / 4 := by
        rw [mul_pow, Real.sq_sqrt hMr_pos.le]; ring
      have hsqrt_pos : 0 < (1 / 2 : ℝ) * Real.sqrt (M_r : ℝ) := by positivity
      by_cases h1 : (1 / 2 : ℝ) * Real.sqrt (M_r : ℝ) < S x
      · have hnot2 : ¬ S x < -(1 / 2 : ℝ) * Real.sqrt (M_r : ℝ) := by linarith
        have hsq_gt : (M_r : ℝ) / 4 < (S x) ^ 2 := by rw [← hsq_half]; nlinarith
        rw [if_pos hsq_gt, if_pos h1, if_neg hnot2]; ring
      · by_cases h2 : S x < -(1 / 2 : ℝ) * Real.sqrt (M_r : ℝ)
        · have hsq_gt : (M_r : ℝ) / 4 < (S x) ^ 2 := by rw [← hsq_half]; nlinarith
          rw [if_pos hsq_gt, if_neg h1, if_pos h2]; ring
        · push Not at h1 h2
          have hsq_le : (S x) ^ 2 ≤ (M_r : ℝ) / 4 := by rw [← hsq_half]; nlinarith
          have hnot : ¬ (M_r : ℝ) / 4 < (S x) ^ 2 := not_lt.mpr hsq_le
          rw [if_neg hnot, if_neg (not_lt.mpr h1), if_neg (not_lt.mpr h2)]; ring
    simp_rw [hpart, expectation_add, hpos_eq_neg]; ring
  linarith

/-- Elementary inequality: `exp(-3 p) ≤ 1 - p` for all `p ∈ [0, 29/32]`. -/
private lemma exp_neg_three_le_one_sub {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 29 / 32) :
    Real.exp (-3 * p) ≤ 1 - p := by
  let f : ℝ → ℝ := fun x => (1 - x) * Real.exp (3 * x)
  have hf_deriv : ∀ x : ℝ, HasDerivAt f ((2 - 3 * x) * Real.exp (3 * x)) x := by
    intro x
    have h1 : HasDerivAt (fun t => 1 - t) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
    have h2 : HasDerivAt (fun t => Real.exp (3 * t)) (Real.exp (3 * x) * 3) x := by
      have h3 : HasDerivAt (fun t => 3 * t) 3 x := by simpa using (hasDerivAt_id x).const_mul 3
      exact (Real.hasDerivAt_exp (3 * x)).comp x h3
    have hmul := h1.mul h2
    have heq : -1 * Real.exp (3 * x) + (1 - x) * (Real.exp (3 * x) * 3) = (2 - 3 * x) * Real.exp (3 * x) := by ring
    rwa [heq] at hmul
  have hf_ge1 : 1 ≤ f p := by
    rcases le_total p (2 / 3 : ℝ) with hle | hge
    · have hmono : MonotoneOn f (Set.Icc 0 (2 / 3)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (2 / 3))
        · exact fun x _ => (hf_deriv x).continuousAt.continuousWithinAt
        · exact fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hf_deriv x).deriv]
          have hx_hi : x ≤ 2 / 3 := (interior_subset hx).2
          exact mul_nonneg (by linarith) (Real.exp_pos _).le
      have hf0 : f 0 = 1 := by dsimp only [f]; simp
      rw [← hf0]
      exact hmono ⟨le_rfl, by norm_num⟩ ⟨hp0, hle⟩ hp0
    · have hanti : AntitoneOn f (Set.Icc (2 / 3) (29 / 32)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc (2 / 3) (29 / 32))
        · exact fun x _ => (hf_deriv x).continuousAt.continuousWithinAt
        · exact fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hf_deriv x).deriv]
          have hx_lo : 2 / 3 ≤ x := (interior_subset hx).1
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
      have htop : 1 ≤ f (29 / 32) := by
        dsimp only [f]
        have htay := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 * (29 / 32 : ℝ) by norm_num) 4
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
          div_one] at htay
        have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
        rw [hfac3] at htay
        have hnum : (1 : ℝ) ≤ (1 - 29 / 32 : ℝ) *
            (1 + 3 * (29 / 32) + (3 * (29 / 32)) ^ 2 / 2 + (3 * (29 / 32)) ^ 3 / 6) := by norm_num
        nlinarith
      exact htop.trans (hanti ⟨hge, hp1⟩ ⟨by norm_num, le_rfl⟩ hp1)
  have hmul := mul_le_mul_of_nonneg_right hf_ge1 (Real.exp_pos (-3 * p)).le
  dsimp only [f] at hmul
  rw [one_mul, mul_assoc, ← Real.exp_add] at hmul
  have h0 : 3 * p + -3 * p = 0 := by ring
  rw [h0, Real.exp_zero, mul_one] at hmul
  exact hmul

/-- Elementary tangent-line Jensen inequality for `exp` on a nonempty finite set `G`. -/
private lemma exp_avg_le_avg_exp {α : Type*} (G : Finset α) (hG : G.Nonempty) (X : α → ℝ) :
    (G.card : ℝ) * Real.exp ((G.card : ℝ)⁻¹ * ∑ z ∈ G, X z) ≤ ∑ z ∈ G, Real.exp (X z) := by
  have hG_pos : (0 : ℝ) < (G.card : ℝ) := by exact_mod_cast hG.card_pos
  set m : ℝ := (G.card : ℝ)⁻¹ * ∑ z ∈ G, X z
  have htang : ∀ z ∈ G, Real.exp m * (1 + (X z - m)) ≤ Real.exp (X z) := fun z _ => by
    have h1 := Real.add_one_le_exp (X z - m)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos m).le
    rw [← Real.exp_add] at h2
    have heq : m + (X z - m) = X z := by ring
    rw [heq] at h2
    linarith
  have hsum := Finset.sum_le_sum htang
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one] at hsum
  have hcancel : ∑ z ∈ G, X z - (G.card : ℝ) * m = 0 := by
    dsimp only [m]; field_simp [hG_pos.ne']; ring
  rw [hcancel, add_zero] at hsum
  linarith

/-- Step 1 of Lemma 5(2): Disjoint unique-witness lower bound on `I(OR_N)`. -/
private lemma orClauses_influence_ge_disj {n N : ℕ} (C : Fin N → Finset (Fin n)) (k0 : ℕ) :
    ∑ ℓ : Fin N, ∑ i ∈ C ℓ,
      expectation (fun x =>
        clauseDeriv (C ℓ) k0 i x *
          ∏ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ,
            (1 - indOfBool (clauseGate (C b) k0) (Function.update x i true))) ≤
    totalInfluence (pmOfBool (orClauses C k0)) := by
  rw [← totalFlipInfl_eq_totalInfluence]
  unfold totalFlipInfl
  have hswap :
      ∑ ℓ : Fin N, ∑ i ∈ C ℓ,
        expectation (fun x =>
          clauseDeriv (C ℓ) k0 i x *
            ∏ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ,
              (1 - indOfBool (clauseGate (C b) k0) (Function.update x i true))) =
      ∑ i : Fin n, expectation (fun x =>
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N => i ∈ C ℓ),
          clauseDeriv (C ℓ) k0 i x *
            ∏ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ,
              (1 - indOfBool (clauseGate (C b) k0) (Function.update x i true))) := by
    have h1 : ∀ ℓ : Fin N,
        ∑ i ∈ C ℓ, expectation (fun x =>
          clauseDeriv (C ℓ) k0 i x *
            ∏ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ,
              (1 - indOfBool (clauseGate (C b) k0) (Function.update x i true))) =
        ∑ i : Fin n, if i ∈ C ℓ then expectation (fun x =>
          clauseDeriv (C ℓ) k0 i x *
            ∏ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ,
              (1 - indOfBool (clauseGate (C b) k0) (Function.update x i true))) else 0 := fun ℓ => by
      have hflt : Finset.univ.filter (fun i : Fin n => i ∈ C ℓ) = C ℓ := by ext i; simp
      rw [← Finset.sum_filter, hflt]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, expectation_sum]
  rw [hswap]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold coordFlipInfl
  change expectation _ ≤ expectation (fun x => if orClauses C k0 x ≠ orClauses C k0 (flipCoord x i) then (1 : ℝ) else 0)
  refine expectation_mono fun x => ?_
  have hterm_01 : ∀ ℓ : Fin N,
      clauseDeriv (C ℓ) k0 i x *
        ∏ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ,
          (1 - indOfBool (clauseGate (C b) k0) (Function.update x i true)) =
      if clauseGate (C ℓ) k0 (Function.update x i true) = true ∧
         clauseGate (C ℓ) k0 (Function.update x i false) = false ∧
         ∀ b : Fin N, b ≠ ℓ → clauseGate (C b) k0 (Function.update x i true) = false
      then (1 : ℝ) else 0 := by
    intro ℓ
    by_cases hcond : clauseGate (C ℓ) k0 (Function.update x i true) = true ∧
        clauseGate (C ℓ) k0 (Function.update x i false) = false ∧
        ∀ b : Fin N, b ≠ ℓ → clauseGate (C b) k0 (Function.update x i true) = false
    · rw [if_pos hcond]
      have hd : clauseDeriv (C ℓ) k0 i x = 1 := by
        unfold clauseDeriv indOfBool; rw [hcond.1, hcond.2.1]; simp
      have hp : ∏ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ,
          (1 - indOfBool (clauseGate (C b) k0) (Function.update x i true)) = 1 :=
        Finset.prod_eq_one fun b hb => by
          unfold indOfBool; rw [hcond.2.2 b (Finset.mem_erase.mp hb).1]; simp
      rw [hd, hp, mul_one]
    · rw [if_neg hcond]
      by_cases hd1 : clauseGate (C ℓ) k0 (Function.update x i true) = true ∧
          clauseGate (C ℓ) k0 (Function.update x i false) = false
      · have hex : ∃ b : Fin N, b ≠ ℓ ∧ clauseGate (C b) k0 (Function.update x i true) = true := by
          by_contra hnone; push Not at hnone
          apply hcond; refine ⟨hd1.1, hd1.2, fun b hne => ?_⟩
          cases hb : clauseGate (C b) k0 (Function.update x i true)
          · rfl
          · exact absurd hb (hnone b hne)
        rcases hex with ⟨b, hne, hb⟩
        have hp0 : ∏ b' ∈ (Finset.univ : Finset (Fin N)).erase ℓ,
            (1 - indOfBool (clauseGate (C b') k0) (Function.update x i true)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ b⟩)
            (by unfold indOfBool; rw [hb]; simp)
        rw [hp0, mul_zero]
      · have hd0 : clauseDeriv (C ℓ) k0 i x = 0 := by
          unfold clauseDeriv indOfBool
          have hmono : clauseGate (C ℓ) k0 (Function.update x i false) = true →
              clauseGate (C ℓ) k0 (Function.update x i true) = true := by
            unfold clauseGate; simp only [decide_eq_true_eq]
            intro hle; exact hle.trans (Finset.card_le_card fun j hj => by
              rw [Finset.mem_filter] at hj ⊢; refine ⟨hj.1, ?_⟩
              by_cases hji : j = i
              · subst hji; simp at hj
              · simpa [Function.update_of_ne hji] using hj.2)
          cases ht : clauseGate (C ℓ) k0 (Function.update x i true) <;>
            cases hf : clauseGate (C ℓ) k0 (Function.update x i false) <;> simp_all
        rw [hd0, zero_mul]
  simp_rw [hterm_01]
  by_cases hex : ∃ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N => i ∈ C ℓ),
      clauseGate (C ℓ) k0 (Function.update x i true) = true ∧
      clauseGate (C ℓ) k0 (Function.update x i false) = false ∧
      ∀ b : Fin N, b ≠ ℓ → clauseGate (C b) k0 (Function.update x i true) = false
  · rcases hex with ⟨ℓ₀, hℓ₀, hcond₀⟩
    have huniq :
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N => i ∈ C ℓ),
          (if clauseGate (C ℓ) k0 (Function.update x i true) = true ∧
              clauseGate (C ℓ) k0 (Function.update x i false) = false ∧
              ∀ b : Fin N, b ≠ ℓ → clauseGate (C b) k0 (Function.update x i true) = false
            then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single ℓ₀]
      · exact if_pos hcond₀
      · intro ℓ _ hne; rw [if_neg]; intro h
        have := hcond₀.2.2 ℓ hne; rw [h.1] at this; exact Bool.noConfusion this
      · intro hnot; exact absurd hℓ₀ hnot
    rw [huniq]
    have hor_t : orClauses C k0 (Function.update x i true) = true := by
      unfold orClauses; rw [decide_eq_true_eq]; exact ⟨ℓ₀, hcond₀.1⟩
    have hor_f : orClauses C k0 (Function.update x i false) = false := by
      unfold orClauses; rw [decide_eq_false_iff_not]; rintro ⟨b, hb⟩
      by_cases hbℓ : b = ℓ₀
      · subst hbℓ; rw [hcond₀.2.1] at hb; exact Bool.noConfusion hb
      · have hmono : clauseGate (C b) k0 (Function.update x i false) = true →
            clauseGate (C b) k0 (Function.update x i true) = true := by
          unfold clauseGate; simp only [decide_eq_true_eq]
          intro hle; exact hle.trans (Finset.card_le_card fun j hj => by
            rw [Finset.mem_filter] at hj ⊢; refine ⟨hj.1, ?_⟩
            by_cases hji : j = i
            · subst hji; simp at hj
            · simpa [Function.update_of_ne hji] using hj.2)
        have hbt := hmono hb
        rw [hcond₀.2.2 b hbℓ] at hbt; exact Bool.noConfusion hbt
    have hflip_ne : orClauses C k0 x ≠ orClauses C k0 (flipCoord x i) := by
      have h1 : Function.update x i (x i) = x := Function.update_eq_self i x
      have h2 : Function.update x i (!x i) = flipCoord x i := rfl
      cases hxi : x i
      · have hfx : Function.update x i false = x := by rw [← hxi, h1]
        have htx : Function.update x i true = flipCoord x i := by
          have : (!x i) = true := by rw [hxi]; rfl
          rw [← this, h2]
        have heq1 : orClauses C k0 x = false := by rw [← hfx, hor_f]
        have heq2 : orClauses C k0 (flipCoord x i) = true := by rw [← htx, hor_t]
        rw [heq1, heq2]; decide
      · have htx : Function.update x i true = x := by rw [← hxi, h1]
        have hfx : Function.update x i false = flipCoord x i := by
          have : (!x i) = false := by rw [hxi]; rfl
          rw [← this, h2]
        have heq1 : orClauses C k0 x = true := by rw [← htx, hor_t]
        have heq2 : orClauses C k0 (flipCoord x i) = false := by rw [← hfx, hor_f]
        rw [heq1, heq2]; decide
    rw [if_pos hflip_ne]
  · have hzero :
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N => i ∈ C ℓ),
          (if clauseGate (C ℓ) k0 (Function.update x i true) = true ∧
              clauseGate (C ℓ) k0 (Function.update x i false) = false ∧
              ∀ b : Fin N, b ≠ ℓ → clauseGate (C b) k0 (Function.update x i true) = false
            then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun ℓ hℓ => if_neg fun h => hex ⟨ℓ, hℓ, h⟩
    rw [hzero]; split_ifs <;> norm_num

/-- Step 2b helper: single-clause bad-slice Chernoff bound `Pr_slice(y_b > t + (1/3)√M) ≤ (2N)⁻¹`. -/
private lemma lemma5_good_slice_bad_prob_single {n N M t d_int : ℕ}
    (C : Fin N → Finset (Fin n))
    (hM : 36 ≤ M) (hN : 2 ≤ N) (ht_le : 4 * t ≤ M) (ht_par : t % 2 = M % 2)
    (h_card : ∀ ℓ : Fin N, (C ℓ).card = M)
    (h_int : ∀ a b : Fin N, a ≠ b → (C a ∩ C b).card ≤ d_int)
    (hρ : (d_int : ℝ) / (M : ℝ) ≤
      1 / (1500000 * Real.log (N : ℝ) * (Real.log (N : ℝ) + (N : ℝ) * binomTailProb M ((M + t) / 2))))
    (ℓ b : Fin N) (hne : b ≠ ℓ) {i : Fin n} (hi : i ∈ C ℓ) :
    let k0 := (M + t) / 2
    expectation (fun z : Cube n =>
      clauseDeriv (C ℓ) k0 i z *
        (if (t : ℝ) + (1 / 3 : ℝ) * Real.sqrt (M : ℝ) <
          clauseSignedSum (C b ∩ C ℓ) (Function.update z i true) then (1 : ℝ) else 0)) ≤
    (2 * (N : ℝ))⁻¹ * coordFlipInfl (clauseGate (C ℓ) k0) i := by
  intro k0
  have h2k0 : 2 * k0 = M + t := by omega
  have hk1 : 1 ≤ k0 := by omega
  have hM2 : 2 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hq_pos : 0 < binomTailProb M k0 := (lemma5_log_inv_q hM ht_le ht_par).1
  set K : ℝ := Real.log (N : ℝ)
  set lam : ℝ := (N : ℝ) * binomTailProb M k0
  set ρ : ℝ := (d_int : ℝ) / (M : ℝ)
  set Θ : ℝ := ((t : ℝ) + Real.sqrt (M : ℝ)) ^ 2 / (M : ℝ)
  set S_ℓ := (C ℓ).erase i
  have hlam_pos : 0 < lam := mul_pos hN_pos hq_pos
  have hK_ge : (1 / 2 : ℝ) ≤ K :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hK_pos : 0 < K := by linarith
  have hρ_le_small : ρ ≤ 1 / 375000 :=
    hρ.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  have hd_le_M4 : 4 * d_int ≤ M := by
    have h1 : (d_int : ℝ) ≤ (M : ℝ) / 375000 := by
      have := (div_le_iff₀ hM_pos).mp hρ_le_small; linarith
    exact_mod_cast (show (4 * d_int : ℝ) ≤ (M : ℝ) by linarith)
  have hI_pos : 0 < coordFlipInfl (clauseGate (C ℓ) k0) i := by
    rw [coordFlipInfl_clauseGate_eq (h_card ℓ) hi hk1]; unfold binomProb
    exact mul_pos (by positivity) (by exact_mod_cast Nat.choose_pos (by omega : k0 - 1 ≤ M - 1))
  set Rb' := (C b ∩ C ℓ).erase i
  have hRb'_sub : Rb' ⊆ S_ℓ := Finset.erase_subset_erase i Finset.inter_subset_right
  have hRb'_le : Rb'.card ≤ d_int := (Finset.card_erase_le).trans (h_int b ℓ hne)
  have hsqrtM : (6 : ℝ) ≤ Real.sqrt (M : ℝ) := by
    have : (6 : ℝ) ^ 2 ≤ (M : ℝ) := by norm_num; exact_mod_cast hM
    calc (6 : ℝ) = Real.sqrt ((6 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt this
  have hyb_le : ∀ z : Cube n,
      clauseSignedSum (C b ∩ C ℓ) (Function.update z i true) ≤ 1 + clauseSignedSum Rb' z := by
    intro z; unfold clauseSignedSum
    by_cases hiRb : i ∈ C b ∩ C ℓ
    · rw [← Finset.add_sum_erase _ _ hiRb]
      have hhead : (if Function.update z i true i then (1 : ℝ) else -1) = 1 := by simp
      have htail : ∑ j ∈ Rb', (if Function.update z i true j then (1 : ℝ) else -1) =
          ∑ j ∈ Rb', if z j then (1 : ℝ) else -1 :=
        Finset.sum_congr rfl fun j hj => by simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hhead, htail]
    · have her : Rb' = C b ∩ C ℓ := Finset.erase_eq_of_notMem hiRb
      have htail : ∑ j ∈ C b ∩ C ℓ, (if Function.update z i true j then (1 : ℝ) else -1) =
          ∑ j ∈ Rb', if z j then (1 : ℝ) else -1 := by
        rw [her]; exact Finset.sum_congr rfl fun j hj => by
          have hji : j ≠ i := fun h => hiRb (h ▸ hj)
          simp [Function.update_of_ne hji]
      rw [htail]; linarith
  by_cases hd0 : Rb'.card = 0
  · have hzero : ∀ z : Cube n,
        (if (t : ℝ) + (1 / 3 : ℝ) * Real.sqrt (M : ℝ) <
          clauseSignedSum (C b ∩ C ℓ) (Function.update z i true) then (1 : ℝ) else 0) = 0 := by
      intro z; rw [if_neg]; push Not
      have hE : Rb' = ∅ := Finset.card_eq_zero.mp hd0
      have hcs0 : clauseSignedSum Rb' z = 0 := by rw [hE]; simp [clauseSignedSum]
      linarith [hyb_le z, Nat.cast_nonneg (α := ℝ) t]
    simp_rw [hzero, mul_zero, expectation_const]; positivity
  · have hd_pos : (0 : ℝ) < (Rb'.card : ℝ) := by exact_mod_cast (by omega : 0 < Rb'.card)
    have hd_int_pos : (0 : ℝ) < (d_int : ℝ) := by exact_mod_cast (by omega : 0 < d_int)
    have hρ_pos : 0 < ρ := div_pos hd_int_pos hM_pos
    set thr : ℝ := (t : ℝ) + (1 / 3 : ℝ) * Real.sqrt (M : ℝ) - 1
    set δ0 : ℝ := thr - ((t : ℝ) / (M : ℝ)) * (Rb'.card : ℝ)
    have hδ0_ge : (1 / 6 : ℝ) * ((t : ℝ) + Real.sqrt (M : ℝ)) ≤ δ0 := by
      have htm : ((t : ℝ) / (M : ℝ)) * (Rb'.card : ℝ) ≤ (t : ℝ) / 4 := by
        have h4 : (Rb'.card : ℝ) ≤ (M : ℝ) / 4 := by
          have hR : 4 * (Rb'.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 4 * Rb'.card ≤ M)
          linarith
        calc ((t : ℝ) / (M : ℝ)) * (Rb'.card : ℝ)
            ≤ ((t : ℝ) / (M : ℝ)) * ((M : ℝ) / 4) := mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = (t : ℝ) / 4 := by field_simp [hM_pos.ne']
      dsimp only [δ0, thr]; linarith [Nat.cast_nonneg (α := ℝ) t]
    have hδ0_pos : 0 < δ0 := by linarith [Nat.cast_nonneg (α := ℝ) t]
    set η : ℝ := δ0 / (Rb'.card : ℝ)
    have hη_nn : 0 ≤ η := by positivity
    let α : Fin n → ℝ := fun j => if j ∈ Rb' then η else 0
    have hflt : S_ℓ.filter (fun j => j ∈ Rb') = Rb' := by
      ext j; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hRb'_sub h, h⟩⟩
    have hmarkov :
        expectation (fun z : Cube n =>
          clauseDeriv (C ℓ) k0 i z *
            (if (t : ℝ) + (1 / 3 : ℝ) * Real.sqrt (M : ℝ) <
              clauseSignedSum (C b ∩ C ℓ) (Function.update z i true) then (1 : ℝ) else 0)) ≤
        Real.exp (-η * thr) *
          expectation (fun z : Cube n =>
            clauseDeriv (C ℓ) k0 i z *
              Real.exp (∑ j ∈ S_ℓ, α j * (if z j then (1 : ℝ) else -1))) := by
      rw [← expectation_const_mul]
      refine expectation_mono fun z => ?_
      have hd_nn : 0 ≤ clauseDeriv (C ℓ) k0 i z := by
        rw [clauseDeriv_eq_ind_slice hi hk1]; split_ifs <;> norm_num
      have hsum_α : ∑ j ∈ S_ℓ, α j * (if z j then (1 : ℝ) else -1) = η * clauseSignedSum Rb' z := by
        have h1 : ∀ j ∈ S_ℓ, α j * (if z j then (1 : ℝ) else -1) =
            if j ∈ Rb' then η * (if z j then (1 : ℝ) else -1) else 0 := fun j _ => by
          dsimp only [α]; split_ifs <;> ring
        rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, hflt, ← Finset.mul_sum]; rfl
      rw [hsum_α]
      by_cases hgt : (t : ℝ) + (1 / 3 : ℝ) * Real.sqrt (M : ℝ) <
          clauseSignedSum (C b ∩ C ℓ) (Function.update z i true)
      · rw [if_pos hgt, mul_one]
        have hcs_gt : thr < clauseSignedSum Rb' z := by dsimp only [thr]; linarith [hyb_le z]
        have h1 : 1 ≤ Real.exp (-η * thr) * Real.exp (η * clauseSignedSum Rb' z) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
        calc clauseDeriv (C ℓ) k0 i z = clauseDeriv (C ℓ) k0 i z * 1 := (mul_one _).symm
          _ ≤ clauseDeriv (C ℓ) k0 i z * (Real.exp (-η * thr) * Real.exp (η * clauseSignedSum Rb' z)) :=
              mul_le_mul_of_nonneg_left h1 hd_nn
          _ = _ := by ring
      · rw [if_neg hgt, mul_zero]; exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hd_nn (Real.exp_pos _).le)
    have hL3 := expectation_clauseDeriv_mul_exp_le (h_card ℓ) hi hM2 ht_le ht_par α
      (fun j _ => by dsimp only [α]; split_ifs <;> linarith)
    dsimp only at hL3
    have hsum_α1 : ∑ j ∈ S_ℓ, α j = (Rb'.card : ℝ) * η := by
      dsimp only [α]; rw [← Finset.sum_filter, hflt, Finset.sum_const, nsmul_eq_mul]
    have hsum_α2 : ∑ j ∈ S_ℓ, (α j) ^ 2 = (Rb'.card : ℝ) * η ^ 2 := by
      have h1 : ∀ j ∈ S_ℓ, (α j) ^ 2 = if j ∈ Rb' then η ^ 2 else 0 := fun j _ => by
        dsimp only [α]; split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, hflt, Finset.sum_const, nsmul_eq_mul]
    have hL3' : expectation (fun z : Cube n =>
        clauseDeriv (C ℓ) k0 i z * Real.exp (∑ j ∈ S_ℓ, α j * (if z j then (1 : ℝ) else -1))) ≤
        coordFlipInfl (clauseGate (C ℓ) k0) i *
          Real.exp (((t : ℝ) / (M : ℝ)) * ((Rb'.card : ℝ) * η) + (1 / 2 : ℝ) * ((Rb'.card : ℝ) * η ^ 2)) := by
      rw [← hsum_α1, ← hsum_α2]; exact hL3
    have hexp_eval :
        -η * thr + (((t : ℝ) / (M : ℝ)) * ((Rb'.card : ℝ) * η) + (1 / 2 : ℝ) * ((Rb'.card : ℝ) * η ^ 2)) =
        -(δ0 ^ 2 / (2 * (Rb'.card : ℝ))) := by
      dsimp only [η, δ0]; field_simp [hd_pos.ne']; ring
    have hΘ_ge1 : 1 ≤ Θ := by
      dsimp only [Θ]; rw [le_div_iff₀ hM_pos]
      nlinarith [Real.sq_sqrt hM_pos.le, Nat.cast_nonneg (α := ℝ) t, Real.sqrt_nonneg (M : ℝ)]
    have hexp_le : -(δ0 ^ 2 / (2 * (Rb'.card : ℝ))) ≤ -(K + Real.log 2) := by
      have h1 : Θ / (72 * ρ) ≤ δ0 ^ 2 / (2 * (Rb'.card : ℝ)) := by
        have hd_le_R : (Rb'.card : ℝ) ≤ (d_int : ℝ) := by exact_mod_cast hRb'_le
        have hsq_ge : ((1 / 6 : ℝ) * ((t : ℝ) + Real.sqrt (M : ℝ))) ^ 2 ≤ δ0 ^ 2 :=
          pow_le_pow_left₀ (by positivity) hδ0_ge 2
        calc Θ / (72 * ρ)
            = ((1 / 6 : ℝ) * ((t : ℝ) + Real.sqrt (M : ℝ))) ^ 2 / (2 * (d_int : ℝ)) := by
              dsimp only [Θ, ρ]; field_simp [hM_pos.ne', hd_int_pos.ne']; ring
          _ ≤ δ0 ^ 2 / (2 * (d_int : ℝ)) := div_le_div_of_nonneg_right hsq_ge (by positivity)
          _ ≤ δ0 ^ 2 / (2 * (Rb'.card : ℝ)) :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      have h2 : K + Real.log 2 ≤ 1 / (72 * ρ) := by
        have hinv : 1500000 * K * (K + lam) ≤ 1 / ρ := by
          rw [le_div_iff₀ hρ_pos]
          have := mul_le_mul_of_nonneg_left hρ (by positivity : (0 : ℝ) ≤ 1500000 * K * (K + lam))
          rw [mul_one_div_cancel (by positivity)] at this; linarith
        have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
        have hdiv : 1500000 * K * (K + lam) / 72 ≤ 1 / (72 * ρ) := by
          have heq : 1 / (72 * ρ) = (1 / ρ) / 72 := by ring
          rw [heq]; linarith
        have hK_ge_half : (1 / 2 : ℝ) ≤ K :=
          (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
            (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
        have hKK : K * (1 / 2 : ℝ) ≤ K * (K + lam) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        linarith
      have h3 : 1 / (72 * ρ) ≤ Θ / (72 * ρ) := div_le_div_of_nonneg_right hΘ_ge1 (by positivity)
      linarith
    have hexp_2N : Real.exp (-(K + Real.log 2)) = (2 * (N : ℝ))⁻¹ := by
      rw [Real.exp_neg, Real.exp_add, Real.exp_log hN_pos, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      ring
    have hprod_le :
        Real.exp (-η * thr) *
          (coordFlipInfl (clauseGate (C ℓ) k0) i *
            Real.exp (((t : ℝ) / (M : ℝ)) * ((Rb'.card : ℝ) * η) +
              (1 / 2 : ℝ) * ((Rb'.card : ℝ) * η ^ 2))) ≤
        (2 * (N : ℝ))⁻¹ * coordFlipInfl (clauseGate (C ℓ) k0) i := by
      have hrearr :
          Real.exp (-η * thr) *
            (coordFlipInfl (clauseGate (C ℓ) k0) i *
              Real.exp (((t : ℝ) / (M : ℝ)) * ((Rb'.card : ℝ) * η) +
                (1 / 2 : ℝ) * ((Rb'.card : ℝ) * η ^ 2))) =
          Real.exp (-(δ0 ^ 2 / (2 * (Rb'.card : ℝ)))) * coordFlipInfl (clauseGate (C ℓ) k0) i := by
        have h1 : ∀ a b c : ℝ, a * (b * c) = (a * c) * b := fun _ _ _ => by ring
        rw [h1, ← Real.exp_add, hexp_eval]
      rw [hrearr, ← hexp_2N]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) hI_pos.le
    exact (hmarkov.trans (mul_le_mul_of_nonneg_left hL3' (Real.exp_pos _).le)).trans hprod_le

/-- Step 2b of Lemma 5(2): Bad-slice probability bound `Pr_slice(¬ G) ≤ 1/2` via Lemma 3 + Chernoff. -/
private lemma lemma5_good_slice_bad_prob {n N M t d_int : ℕ}
    (C : Fin N → Finset (Fin n))
    (hM : 36 ≤ M) (hN : 2 ≤ N) (ht_le : 4 * t ≤ M) (ht_par : t % 2 = M % 2)
    (h_card : ∀ ℓ : Fin N, (C ℓ).card = M)
    (h_int : ∀ a b : Fin N, a ≠ b → (C a ∩ C b).card ≤ d_int)
    (hρ : (d_int : ℝ) / (M : ℝ) ≤
      1 / (1500000 * Real.log (N : ℝ) * (Real.log (N : ℝ) + (N : ℝ) * binomTailProb M ((M + t) / 2))))
    (ℓ : Fin N) {i : Fin n} (hi : i ∈ C ℓ) :
    let k0 := (M + t) / 2
    let isGood : Cube n → Prop := fun z =>
      ∀ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ,
        clauseSignedSum (C b ∩ C ℓ) (Function.update z i true) ≤ (t : ℝ) + (1 / 3 : ℝ) * Real.sqrt (M : ℝ)
    expectation (fun z : Cube n => clauseDeriv (C ℓ) k0 i z * (if isGood z then (0 : ℝ) else 1)) ≤
      (1 / 2 : ℝ) * coordFlipInfl (clauseGate (C ℓ) k0) i := by
  intro k0 isGood
  have hk1 : 1 ≤ k0 := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hI_pos : 0 < coordFlipInfl (clauseGate (C ℓ) k0) i := by
    rw [coordFlipInfl_clauseGate_eq (h_card ℓ) hi hk1]; unfold binomProb
    exact mul_pos (by positivity) (by exact_mod_cast Nat.choose_pos (by omega : k0 - 1 ≤ M - 1))
  have hunion : ∀ z : Cube n,
      clauseDeriv (C ℓ) k0 i z * (if isGood z then (0 : ℝ) else 1) ≤
      ∑ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ,
        clauseDeriv (C ℓ) k0 i z *
          (if (t : ℝ) + (1 / 3 : ℝ) * Real.sqrt (M : ℝ) <
            clauseSignedSum (C b ∩ C ℓ) (Function.update z i true) then (1 : ℝ) else 0) := by
    intro z
    have hd_nn : 0 ≤ clauseDeriv (C ℓ) k0 i z := by
      rw [clauseDeriv_eq_ind_slice hi hk1]; split_ifs <;> norm_num
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hd_nn
    by_cases hG : isGood z
    · rw [if_pos hG]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · rw [if_neg hG]
      have hex : ∃ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ,
          (t : ℝ) + (1 / 3 : ℝ) * Real.sqrt (M : ℝ) <
            clauseSignedSum (C b ∩ C ℓ) (Function.update z i true) := by
        by_contra hnone; push Not at hnone; exact hG hnone
      rcases hex with ⟨b₀, hb₀, hgt⟩
      calc (1 : ℝ) = if (t : ℝ) + (1 / 3 : ℝ) * Real.sqrt (M : ℝ) <
              clauseSignedSum (C b₀ ∩ C ℓ) (Function.update z i true) then (1 : ℝ) else 0 := (if_pos hgt).symm
        _ ≤ ∑ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ,
              if (t : ℝ) + (1 / 3 : ℝ) * Real.sqrt (M : ℝ) <
                clauseSignedSum (C b ∩ C ℓ) (Function.update z i true) then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun b => if (t : ℝ) + (1 / 3 : ℝ) * Real.sqrt (M : ℝ) <
              clauseSignedSum (C b ∩ C ℓ) (Function.update z i true) then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hb₀
  calc expectation (fun z : Cube n => clauseDeriv (C ℓ) k0 i z * (if isGood z then (0 : ℝ) else 1))
      ≤ ∑ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ,
          expectation (fun z : Cube n =>
            clauseDeriv (C ℓ) k0 i z *
              (if (t : ℝ) + (1 / 3 : ℝ) * Real.sqrt (M : ℝ) <
                clauseSignedSum (C b ∩ C ℓ) (Function.update z i true) then (1 : ℝ) else 0)) := by
        rw [← expectation_sum]; exact expectation_mono hunion
    _ ≤ ∑ _b ∈ (Finset.univ : Finset (Fin N)).erase ℓ,
          ((2 * (N : ℝ))⁻¹ * coordFlipInfl (clauseGate (C ℓ) k0) i) :=
        Finset.sum_le_sum fun b hb =>
          lemma5_good_slice_bad_prob_single C hM hN ht_le ht_par h_card h_int hρ ℓ b (Finset.mem_erase.mp hb).1 hi
    _ = ((((Finset.univ : Finset (Fin N)).erase ℓ).card : ℝ) * (2 * (N : ℝ))⁻¹) *
          coordFlipInfl (clauseGate (C ℓ) k0) i := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (1 / 2 : ℝ) * coordFlipInfl (clauseGate (C ℓ) k0) i := by
        refine mul_le_mul_of_nonneg_right ?_ hI_pos.le
        have hle : (((Finset.univ : Finset (Fin N)).erase ℓ).card : ℝ) ≤ (N : ℝ) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          exact_mod_cast Nat.sub_le N 1
        have h1 := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ (2 * (N : ℝ))⁻¹)
        have heq : (N : ℝ) * (2 * (N : ℝ))⁻¹ = 1 / 2 := by field_simp [hN_pos.ne']
        linarith

/-- Step 2c of Lemma 5(2): `s = 1` derivative-moment bound `E[∂_i h_ℓ * ∑_{b ≠ ℓ} p_b] ≤ (32 λ + 4) I_i(h_ℓ)`. -/
private lemma lemma5_sum_pb_bound {n N M t d_int : ℕ}
    (C : Fin N → Finset (Fin n))
    (hM : 36 ≤ M) (hN : 2 ≤ N) (ht_le : 4 * t ≤ M) (ht_par : t % 2 = M % 2)
    (h_card : ∀ ℓ : Fin N, (C ℓ).card = M)
    (h_int : ∀ a b : Fin N, a ≠ b → (C a ∩ C b).card ≤ d_int)
    (hρ : (d_int : ℝ) / (M : ℝ) ≤
      1 / (1500000 * Real.log (N : ℝ) * (Real.log (N : ℝ) + (N : ℝ) * binomTailProb M ((M + t) / 2))))
    (ℓ : Fin N) {i : Fin n} (hi : i ∈ C ℓ) :
    let k0 := (M + t) / 2
    let lam : ℝ := (N : ℝ) * binomTailProb M k0
    expectation (fun z : Cube n =>
      clauseDeriv (C ℓ) k0 i z *
        ∑ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ,
          binomTailProb (C b \ C ℓ).card (k0 - clauseWeight (C b ∩ C ℓ) (Function.update z i true))) ≤
      (32 * lam + 4) * coordFlipInfl (clauseGate (C ℓ) k0) i := by
  intro k0 lam
  have h2k0 : 2 * k0 = M + t := by omega
  have hk1 : 1 ≤ k0 := by omega
  have hM2 : 2 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set q : ℝ := binomTailProb M k0
  have hq_pos : 0 < q := (lemma5_log_inv_q hM ht_le ht_par).1
  have hlam_pos : 0 < lam := mul_pos hN_pos hq_pos
  set K : ℝ := Real.log (N : ℝ)
  set ρ : ℝ := (d_int : ℝ) / (M : ℝ)
  set Θ : ℝ := ((t : ℝ) + Real.sqrt (M : ℝ)) ^ 2 / (M : ℝ)
  set u : ℝ := 4 * ((t : ℝ) + Real.sqrt (M : ℝ)) / (M : ℝ)
  set S_ℓ := (C ℓ).erase i
  have hK_ge : (1 / 2 : ℝ) ≤ K := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hK_pos : 0 < K := by linarith
  have hρ_le_small : ρ ≤ 1 / 375000 :=
    hρ.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  have hd_le_M4 : 4 * d_int ≤ M := by
    have h1 : (d_int : ℝ) ≤ (M : ℝ) / 375000 := by
      have := (div_le_iff₀ hM_pos).mp hρ_le_small; linarith
    exact_mod_cast (show (4 * d_int : ℝ) ≤ (M : ℝ) by linarith)
  have h2d_le_M : 2 * 1 * d_int ≤ M := by omega
  have hI_pos : 0 < coordFlipInfl (clauseGate (C ℓ) k0) i := by
    rw [coordFlipInfl_clauseGate_eq (h_card ℓ) hi hk1]; unfold binomProb
    exact mul_pos (by positivity) (by exact_mod_cast Nat.choose_pos (by omega : k0 - 1 ≤ M - 1))
  have heq_L4 :
      expectation (fun z : Cube n =>
        clauseDeriv (C ℓ) k0 i z *
          ∑ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ,
            binomTailProb (C b \ C ℓ).card (k0 - clauseWeight (C b ∩ C ℓ) (Function.update z i true))) =
      expectation (fun x =>
        clauseDeriv (C ℓ) k0 i x *
          (Nat.choose (activeCountExcept C k0 ℓ (Function.update x i true)) 1 : ℝ)) := by
    have hch1 : ∀ x : Cube n,
        (Nat.choose (activeCountExcept C k0 ℓ (Function.update x i true)) 1 : ℝ) =
        ∑ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ,
          indOfBool (clauseGate (C b) k0) (Function.update x i true) := by
      intro x; rw [Nat.choose_one_right]; unfold activeCountExcept indOfBool
      rw [Finset.sum_boole]
    simp_rw [hch1]
    conv_rhs => rw [expectation_cond_eq (C ℓ)]
    congr 1; funext z
    have hdc : ∀ y : Cube n,
        clauseDeriv (C ℓ) k0 i (fun j => if j ∈ C ℓ then z j else y j) = clauseDeriv (C ℓ) k0 i z := by
      intro y; rw [clauseDeriv_eq_ind_slice hi hk1, clauseDeriv_eq_ind_slice hi hk1]
      have hcw : clauseWeight S_ℓ (fun j => if j ∈ C ℓ then z j else y j) = clauseWeight S_ℓ z := by
        unfold clauseWeight; congr 1; ext j
        simp only [S_ℓ, Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨hne, hjC⟩, h⟩ => ⟨⟨hne, hjC⟩, by simpa [hjC] using h⟩,
               fun ⟨⟨hne, hjC⟩, h⟩ => ⟨⟨hne, hjC⟩, by simpa [hjC] using h⟩⟩
      rw [hcw]
    have hupd : ∀ y : Cube n,
        Function.update (fun j => if j ∈ C ℓ then z j else y j) i true =
        (fun j => if j ∈ C ℓ then Function.update z i true j else y j) := by
      intro y; funext j; by_cases hji : j = i
      · subst hji; simp [hi]
      · simp [Function.update_of_ne hji]
    simp_rw [hdc, hupd, expectation_const_mul, expectation_sum]
    congr 1; refine Finset.sum_congr rfl fun b _ => ?_
    exact (expectation_clauseGate_cond (C b) (C ℓ) k0 (Function.update z i true)).symm
  rw [heq_L4]
  have hL4 := lemma4_deriv_moment C hM2 ht_le ht_par h_card h_int (s := 1) le_rfl h2d_le_M ℓ hi
  dsimp only at hL4
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, mul_one, one_pow] at hL4
  have hu_le : u ≤ 5 / 3 := by
    dsimp only [u]
    have hsqrtM : (6 : ℝ) ≤ Real.sqrt (M : ℝ) := by
      have : (6 : ℝ) ^ 2 ≤ (M : ℝ) := by norm_num; exact_mod_cast hM
      calc (6 : ℝ) = Real.sqrt ((6 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt this
    have htM4 : 4 * (t : ℝ) ≤ (M : ℝ) := by exact_mod_cast ht_le
    have h4s : 4 * Real.sqrt (M : ℝ) / (M : ℝ) ≤ 2 / 3 := by
      rw [div_le_iff₀ hM_pos]
      have hsq : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt hM_pos.le
      nlinarith
    have h4t : 4 * (t : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr htM4
    have heq : 4 * ((t : ℝ) + Real.sqrt (M : ℝ)) / (M : ℝ) =
        4 * (t : ℝ) / (M : ℝ) + 4 * Real.sqrt (M : ℝ) / (M : ℝ) := by ring
    linarith
  have hexp2_lt8 : Real.exp 2 < 8 := by
    have he1 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith [Real.exp_pos 1]
  have hΘ_bd := lemma5_theta_le_log_inv_q hM2 ht_le ht_par
  have hcoeff_le : 4 * Real.exp u * lam * Real.exp ((4 + 24) * Θ * ρ) ≤ 32 * lam + 4 := by
    by_cases hq_small : Real.log (1 / q) ≤ 5 * K
    · have h28 : (4 + 24) * Θ * ρ ≤ 1 / 3 := by
        have hΘ_K : Θ ≤ 24 * K := by dsimp only [Θ]; linarith
        have h1 : (4 + 24) * Θ * ρ ≤ 28 * (24 * K) * (1 / (1500000 * K * (K + lam))) := by
          have h28_nn : (0 : ℝ) ≤ 28 * (24 * K) := by positivity
          calc (4 + 24) * Θ * ρ = 28 * Θ * ρ := by ring
            _ ≤ 28 * (24 * K) * ρ := by nlinarith [div_nonneg (Nat.cast_nonneg (α := ℝ) d_int) hM_pos.le]
            _ ≤ 28 * (24 * K) * (1 / (1500000 * K * (K + lam))) := mul_le_mul_of_nonneg_left hρ h28_nn
        have h2 : 28 * (24 * K) * (1 / (1500000 * K * (K + lam))) ≤ 1 / 3 := by
          have hden_pos : 0 < 1500000 * K * (K + lam) := by positivity
          rw [mul_one_div, div_le_iff₀ hden_pos]; nlinarith
        exact h1.trans h2
      have hexp_u28 : Real.exp u * Real.exp ((4 + 24) * Θ * ρ) ≤ 8 := by
        rw [← Real.exp_add]
        exact (Real.exp_le_exp.mpr (by linarith)).trans hexp2_lt8.le
      calc 4 * Real.exp u * lam * Real.exp ((4 + 24) * Θ * ρ)
          = 4 * lam * (Real.exp u * Real.exp ((4 + 24) * Θ * ρ)) := by ring
        _ ≤ 4 * lam * 8 := mul_le_mul_of_nonneg_left hexp_u28 (by positivity)
        _ ≤ 32 * lam + 4 := by linarith
    · push Not at hq_small
      have hlog_nn : 0 ≤ Real.log (1 / q) := by linarith
      have h28 : (4 + 24) * Θ * ρ ≤ (1 / 5 : ℝ) * Real.log (1 / q) + 1 / 3 := by
        have h1 : (4 + 24) * Θ * ρ ≤ 28 * (4 * Real.log (1 / q) + 2) * (1 / 375000) := by
          have hρ_nn : 0 ≤ ρ := div_nonneg (Nat.cast_nonneg _) hM_pos.le
          have h2 : (4 + 24) * Θ ≤ 28 * (4 * Real.log (1 / q) + 2) := by dsimp only [Θ]; linarith
          calc (4 + 24) * Θ * ρ ≤ 28 * (4 * Real.log (1 / q) + 2) * ρ := mul_le_mul_of_nonneg_right h2 hρ_nn
            _ ≤ 28 * (4 * Real.log (1 / q) + 2) * (1 / 375000) := mul_le_mul_of_nonneg_left hρ_le_small (by positivity)
        linarith
      have hlam_q : lam * Real.exp ((1 / 5 : ℝ) * Real.log (1 / q)) ≤ 1 / 8 := by
        have hlog_le : Real.log (lam * Real.exp ((1 / 5 : ℝ) * Real.log (1 / q))) ≤ Real.log (1 / 8 : ℝ) := by
          rw [Real.log_mul hlam_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
          dsimp only [lam]
          rw [Real.log_mul hN_pos.ne' hq_pos.ne', Real.log_div one_ne_zero hq_pos.ne', Real.log_one, zero_sub]
          have hlog8 : Real.log (1 / 8 : ℝ) = -3 * Real.log 2 := by
            have h1 : (1 / 8 : ℝ) = ((2 : ℝ) ^ 3)⁻¹ := by norm_num
            rw [h1, Real.log_inv, Real.log_pow]; ring
          rw [hlog8]
          have hK_log2 : Real.log 2 ≤ K := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
          have hq_neg : 5 * K < -Real.log q := by
            have := hq_small
            rwa [Real.log_div one_ne_zero hq_pos.ne', Real.log_one, zero_sub] at this
          linarith
        exact (Real.log_le_log_iff (mul_pos hlam_pos (Real.exp_pos _)) (by norm_num)).mp hlog_le
      have hexp_u13 : Real.exp u * Real.exp (1 / 3 : ℝ) ≤ 8 := by
        rw [← Real.exp_add]
        exact (Real.exp_le_exp.mpr (by linarith)).trans hexp2_lt8.le
      calc 4 * Real.exp u * lam * Real.exp ((4 + 24) * Θ * ρ)
          ≤ 4 * Real.exp u * lam * Real.exp ((1 / 5 : ℝ) * Real.log (1 / q) + 1 / 3) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h28) (by positivity)
        _ = 4 * (Real.exp u * Real.exp (1 / 3 : ℝ)) * (lam * Real.exp ((1 / 5 : ℝ) * Real.log (1 / q))) := by
            rw [Real.exp_add]; ring
        _ ≤ 4 * 8 * (1 / 8 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_u13 (by norm_num)) hlam_q (by positivity) (by norm_num)
        _ ≤ 32 * lam + 4 := by linarith
  calc expectation (fun x =>
        clauseDeriv (C ℓ) k0 i x *
          (Nat.choose (activeCountExcept C k0 ℓ (Function.update x i true)) 1 : ℝ))
      ≤ coordFlipInfl (clauseGate (C ℓ) k0) i * (4 * Real.exp u * lam) *
          Real.exp ((4 + 24) * Θ * ρ) := by simpa using hL4
    _ = (4 * Real.exp u * lam * Real.exp ((4 + 24) * Θ * ρ)) * coordFlipInfl (clauseGate (C ℓ) k0) i := by ring
    _ ≤ (32 * lam + 4) * coordFlipInfl (clauseGate (C ℓ) k0) i :=
        mul_le_mul_of_nonneg_right hcoeff_le hI_pos.le

/-- **Lemma 5(2) (Paley–Zygmund Truncated Harris-FKG Influence Lower Bound):**
For all `M ≥ 36`, `N ≥ 2`, `4 * t ≤ M` (`t % 2 = M % 2`), uniform clause size `M`,
pairwise overlap `≤ d_int` satisfying `ρ ≤ 1 / (1500000 * K * (K + λ))`:
`I(f) ≥ (1 / 2) * exp(-940 * λ - 24) * ∑_ℓ I_flip(h_ℓ)`. -/
theorem lemma5_harris_fkg_influence {n N M t d_int : ℕ}
    (C : Fin N → Finset (Fin n))
    (hM : 36 ≤ M) (hN : 2 ≤ N) (ht_le : 4 * t ≤ M) (ht_par : t % 2 = M % 2)
    (h_card : ∀ ℓ : Fin N, (C ℓ).card = M)
    (h_int : ∀ a b : Fin N, a ≠ b → (C a ∩ C b).card ≤ d_int)
    (hρ : (d_int : ℝ) / (M : ℝ) ≤
      1 / (1500000 * Real.log (N : ℝ) * (Real.log (N : ℝ) + (N : ℝ) * binomTailProb M ((M + t) / 2)))) :
    let k0 := (M + t) / 2
    let q : ℝ := binomTailProb M k0
    let lam : ℝ := (N : ℝ) * q
    (1 / 2 : ℝ) * Real.exp (-940 * lam - 24) * ∑ ℓ : Fin N, totalFlipInfl (clauseGate (C ℓ) k0) ≤
      totalInfluence (pmOfBool (orClauses C k0)) := by
  intro k0 q lam
  have h2k0 : 2 * k0 = M + t := by omega
  have hk1 : 1 ≤ k0 := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hq_pos : 0 < q := (lemma5_log_inv_q hM ht_le ht_par).1
  have hlam_pos : 0 < lam := mul_pos hN_pos hq_pos
  set K : ℝ := Real.log (N : ℝ)
  set ρ : ℝ := (d_int : ℝ) / (M : ℝ)
  have hK_ge : (1 / 2 : ℝ) ≤ K := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hρ_le_small : ρ ≤ 1 / 375000 :=
    hρ.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  have hd_le_M4 : 4 * d_int ≤ M := by
    have h1 : (d_int : ℝ) ≤ (M : ℝ) / 375000 := by
      have := (div_le_iff₀ hM_pos).mp hρ_le_small; linarith
    exact_mod_cast (show (4 * d_int : ℝ) ≤ (M : ℝ) by linarith)
  have hper_pair : ∀ ℓ : Fin N, ∀ i ∈ C ℓ,
      (1 / 2 : ℝ) * Real.exp (-940 * lam - 24) * coordFlipInfl (clauseGate (C ℓ) k0) i ≤
      expectation (fun x =>
        clauseDeriv (C ℓ) k0 i x *
          ∏ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ,
            (1 - indOfBool (clauseGate (C b) k0) (Function.update x i true))) := by
    intro ℓ i hi
    set S_ℓ := (C ℓ).erase i
    have hI_eq : coordFlipInfl (clauseGate (C ℓ) k0) i = binomProb (M - 1) (k0 - 1) :=
      coordFlipInfl_clauseGate_eq (h_card ℓ) hi hk1
    have hI_pos : 0 < coordFlipInfl (clauseGate (C ℓ) k0) i := by
      rw [hI_eq]; unfold binomProb
      exact mul_pos (by positivity) (by exact_mod_cast Nat.choose_pos (by omega : k0 - 1 ≤ M - 1))
    rw [expectation_cond_eq (C ℓ)]
    have hpull : ∀ z : Cube n,
        expectation (fun y : Cube n =>
          clauseDeriv (C ℓ) k0 i (fun j => if j ∈ C ℓ then z j else y j) *
            ∏ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ,
              (1 - indOfBool (clauseGate (C b) k0)
                (Function.update (fun j => if j ∈ C ℓ then z j else y j) i true))) =
        clauseDeriv (C ℓ) k0 i z *
          expectation (fun y : Cube n =>
            ∏ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ,
              (1 - indOfBool (clauseGate (C b) k0)
                (fun j => if j ∈ C ℓ then Function.update z i true j else y j))) := by
      intro z
      have hdc : ∀ y : Cube n,
          clauseDeriv (C ℓ) k0 i (fun j => if j ∈ C ℓ then z j else y j) = clauseDeriv (C ℓ) k0 i z := by
        intro y; rw [clauseDeriv_eq_ind_slice hi hk1, clauseDeriv_eq_ind_slice hi hk1]
        have hcw : clauseWeight S_ℓ (fun j => if j ∈ C ℓ then z j else y j) = clauseWeight S_ℓ z := by
          unfold clauseWeight; congr 1; ext j
          simp only [S_ℓ, Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨hne, hjC⟩, h⟩ => ⟨⟨hne, hjC⟩, by simpa [hjC] using h⟩,
                 fun ⟨⟨hne, hjC⟩, h⟩ => ⟨⟨hne, hjC⟩, by simpa [hjC] using h⟩⟩
        rw [hcw]
      have hupd : ∀ y : Cube n,
          Function.update (fun j => if j ∈ C ℓ then z j else y j) i true =
          (fun j => if j ∈ C ℓ then Function.update z i true j else y j) := by
        intro y; funext j; by_cases hji : j = i
        · subst hji; simp [hi]
        · simp [Function.update_of_ne hji]
      simp_rw [hdc, hupd, expectation_const_mul]
    simp_rw [hpull]
    let p_b : Fin N → Cube n → ℝ := fun b z =>
      binomTailProb (C b \ C ℓ).card (k0 - clauseWeight (C b ∩ C ℓ) (Function.update z i true))
    have hfkg_z : ∀ z : Cube n,
        ∏ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ, (1 - p_b b z) ≤
        expectation (fun y : Cube n =>
          ∏ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ,
            (1 - indOfBool (clauseGate (C b) k0)
              (fun j => if j ∈ C ℓ then Function.update z i true j else y j))) := by
      intro z
      have hfkg := harris_fkg_prod_decreasing ((Finset.univ : Finset (Fin N)).erase ℓ)
        (fun b y => 1 - indOfBool (clauseGate (C b) k0)
          (fun j => if j ∈ C ℓ then Function.update z i true j else y j))
        (fun b _ y => by unfold indOfBool; split_ifs <;> norm_num)
        (fun b _ y₁ y₂ hle => by
          have hmono : clauseWeight (C b) (fun j => if j ∈ C ℓ then Function.update z i true j else y₁ j) ≤
              clauseWeight (C b) (fun j => if j ∈ C ℓ then Function.update z i true j else y₂ j) := by
            unfold clauseWeight
            exact Finset.card_le_card fun j hj => by
              rw [Finset.mem_filter] at hj ⊢; refine ⟨hj.1, ?_⟩
              by_cases hjC : j ∈ C ℓ
              · simpa [hjC] using hj.2
              · simp only [hjC, ↓reduceIte] at hj ⊢; exact hle j hj.2
          unfold indOfBool clauseGate
          by_cases h1 : k0 ≤ clauseWeight (C b) (fun j => if j ∈ C ℓ then Function.update z i true j else y₁ j)
          · have h2 : k0 ≤ clauseWeight (C b) (fun j => if j ∈ C ℓ then Function.update z i true j else y₂ j) :=
              h1.trans hmono
            simp [h1, h2]
          · simp only [decide_eq_true_eq, h1, ↓reduceIte]; split_ifs <;> norm_num)
      have heq_fac : ∀ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ,
          expectation (fun y : Cube n =>
            1 - indOfBool (clauseGate (C b) k0)
              (fun j => if j ∈ C ℓ then Function.update z i true j else y j)) =
          1 - p_b b z := fun b _ => by
        rw [expectation_sub, expectation_const, expectation_clauseGate_cond]
      rwa [Finset.prod_congr rfl heq_fac] at hfkg
    let y_b : Fin N → Cube n → ℝ := fun b z => clauseSignedSum (C b ∩ C ℓ) (Function.update z i true)
    let isGood : Cube n → Prop := fun z =>
      ∀ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ, y_b b z ≤ (t : ℝ) + (1 / 3 : ℝ) * Real.sqrt (M : ℝ)
    have hpb_le_on_G : ∀ z : Cube n, isGood z → ∀ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ,
        p_b b z ≤ 29 / 32 := by
      intro z hz b hb
      have hne : b ≠ ℓ := (Finset.mem_erase.mp hb).1
      set Fb := C b \ C ℓ
      set Rb := C b ∩ C ℓ
      set Mr := Fb.card
      have hRb_le : Rb.card ≤ d_int := h_int b ℓ hne
      have hMr_eq : Mr + Rb.card = M := by
        have := Finset.card_sdiff_add_card_inter (C b) (C ℓ); rwa [h_card b] at this
      have hMr_ge : 3 * M ≤ 4 * Mr := by omega
      have hMr1 : 1 ≤ Mr := by omega
      have h1mpb : (3 / 32 : ℝ) ≤ 1 - p_b b z := by
        have h_eq : 1 - p_b b z =
            expectation (n := Mr) (fun w =>
              if (∑ r : Fin Mr, if w r then (1 : ℝ) else -1) < (t : ℝ) - y_b b z then (1 : ℝ) else 0) := by
          have htail := expectation_clauseGate_cond (n := Mr) Finset.univ ∅ (k0 - clauseWeight Rb (Function.update z i true)) (fun _ => false)
          simp only [Finset.notMem_empty, ↓reduceIte, Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin,
            Finset.inter_empty, clauseWeight, Finset.filter_empty, Finset.card_empty, Nat.sub_zero] at htail
          have hpb_eq : p_b b z = expectation (n := Mr) (fun w =>
              indOfBool (clauseGate Finset.univ (k0 - clauseWeight Rb (Function.update z i true))) w) := htail.symm
          rw [hpb_eq]
          conv_lhs => arg 1; rw [← expectation_const (n := Mr) 1]
          rw [← expectation_sub]
          congr 1; funext w
          have hSw : (∑ r : Fin Mr, if w r then (1 : ℝ) else -1) = 2 * (clauseWeight Finset.univ w : ℝ) - (Mr : ℝ) := by
            unfold clauseWeight
            have h1 : ∀ r : Fin Mr, (if w r then (1 : ℝ) else -1) =
                2 * (if w r = true then (1 : ℝ) else 0) - 1 := fun r => by cases w r <;> norm_num
            simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          have hyb : y_b b z = 2 * (clauseWeight Rb (Function.update z i true) : ℝ) - (Rb.card : ℝ) := by
            dsimp only [y_b]; unfold clauseSignedSum clauseWeight
            have h1 : ∀ j ∈ Rb, (if Function.update z i true j then (1 : ℝ) else -1) =
                2 * (if Function.update z i true j = true then (1 : ℝ) else 0) - 1 :=
              fun j _ => by cases Function.update z i true j <;> norm_num
            rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
              Finset.sum_const, nsmul_eq_mul, mul_one]
          have hiff : ¬ (k0 - clauseWeight Rb (Function.update z i true) ≤ clauseWeight Finset.univ w) ↔
              (∑ r : Fin Mr, if w r then (1 : ℝ) else -1) < (t : ℝ) - y_b b z := by
            rw [hSw, hyb]
            have hMrR : (Mr : ℝ) + (Rb.card : ℝ) = (M : ℝ) := by exact_mod_cast hMr_eq
            have h2kR : 2 * (k0 : ℝ) = (M : ℝ) + (t : ℝ) := by exact_mod_cast h2k0
            constructor
            · intro hnot
              have hltR : (clauseWeight Rb (Function.update z i true) : ℝ) + (clauseWeight Finset.univ w : ℝ) < (k0 : ℝ) := by
                exact_mod_cast (by omega : clauseWeight Rb (Function.update z i true) + clauseWeight Finset.univ w < k0)
              linarith
            · intro hlt hge
              have hgeR : (k0 : ℝ) ≤ (clauseWeight Rb (Function.update z i true) : ℝ) + (clauseWeight Finset.univ w : ℝ) := by
                exact_mod_cast (by omega : k0 ≤ clauseWeight Rb (Function.update z i true) + clauseWeight Finset.univ w)
              linarith
          unfold indOfBool clauseGate
          by_cases hact : k0 - clauseWeight Rb (Function.update z i true) ≤ clauseWeight Finset.univ w
          · have hnot : ¬ ((∑ r : Fin Mr, if w r then (1 : ℝ) else -1) < (t : ℝ) - y_b b z) :=
              fun hc => hiff.mpr hc hact
            rw [if_pos (decide_eq_true hact), if_neg hnot]; ring
          · have hlt : (∑ r : Fin Mr, if w r then (1 : ℝ) else -1) < (t : ℝ) - y_b b z := hiff.mp hact
            have hdf : decide (k0 - clauseWeight Rb (Function.update z i true) ≤ clauseWeight Finset.univ w) ≠ true := by
              simp [hact]
            rw [if_neg hdf, if_pos hlt]; ring
        rw [h_eq]
        have hcomp : -(1 / 2 : ℝ) * Real.sqrt (Mr : ℝ) ≤ (t : ℝ) - y_b b z := by
          have hy := hz b hb
          have hsq : ((1 / 3 : ℝ) * Real.sqrt (M : ℝ)) ^ 2 ≤ ((1 / 2 : ℝ) * Real.sqrt (Mr : ℝ)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hM_pos.le, Real.sq_sqrt (Nat.cast_nonneg _)]
            have hMr_geR : 3 * (M : ℝ) ≤ 4 * (Mr : ℝ) := by exact_mod_cast hMr_ge
            linarith
          have hsqrt_le : (1 / 3 : ℝ) * Real.sqrt (M : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt (Mr : ℝ) := by
            nlinarith [Real.sqrt_nonneg (M : ℝ), Real.sqrt_nonneg (Mr : ℝ)]
          linarith
        refine (rademacher_paley_zygmund hMr1).trans (expectation_mono fun w => ?_)
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (lt_of_lt_of_le h1 hcomp) h2
        · norm_num
        · exact le_rfl
      linarith
    have hbad_le := lemma5_good_slice_bad_prob C hM hN ht_le ht_par h_card h_int hρ ℓ hi
    dsimp only at hbad_le
    have hsum_pb_le := lemma5_sum_pb_bound C hM hN ht_le ht_par h_card h_int hρ ℓ hi
    dsimp only at hsum_pb_le
    let G_fin : Finset (Cube n) :=
      Finset.univ.filter (fun z : Cube n => clauseWeight S_ℓ z = k0 - 1 ∧ isGood z)
    have hG_card_ge : ((2 : ℝ) ^ n) * ((1 / 2 : ℝ) * coordFlipInfl (clauseGate (C ℓ) k0) i) ≤ (G_fin.card : ℝ) := by
      have htot : expectation (fun z : Cube n => clauseDeriv (C ℓ) k0 i z) =
          coordFlipInfl (clauseGate (C ℓ) k0) i := by
        rw [hI_eq]
        have hfun : clauseDeriv (C ℓ) k0 i = fun x => if clauseWeight S_ℓ x = k0 - 1 then (1 : ℝ) else 0 :=
          funext (clauseDeriv_eq_ind_slice hi hk1)
        rw [hfun, expectation_clauseWeight_eq, Finset.card_erase_of_mem hi, h_card ℓ]
      have hsplit_G :
          expectation (fun z : Cube n => clauseDeriv (C ℓ) k0 i z * (if isGood z then (1 : ℝ) else 0)) +
          expectation (fun z : Cube n => clauseDeriv (C ℓ) k0 i z * (if isGood z then (0 : ℝ) else 1)) =
          coordFlipInfl (clauseGate (C ℓ) k0) i := by
        rw [← expectation_add, ← htot]; congr 1; funext z; split_ifs <;> ring
      have hG_exp :
          expectation (fun z : Cube n => clauseDeriv (C ℓ) k0 i z * (if isGood z then (1 : ℝ) else 0)) =
          ((2 : ℝ) ^ n)⁻¹ * (G_fin.card : ℝ) := by
        unfold expectation; congr 1
        have h1 : ∀ z : Cube n, clauseDeriv (C ℓ) k0 i z * (if isGood z then (1 : ℝ) else 0) =
            if clauseWeight S_ℓ z = k0 - 1 ∧ isGood z then (1 : ℝ) else 0 := fun z => by
          rw [clauseDeriv_eq_ind_slice hi hk1]
          change (if clauseWeight S_ℓ z = k0 - 1 then (1 : ℝ) else 0) * (if isGood z then (1 : ℝ) else 0) = _
          by_cases h1 : clauseWeight S_ℓ z = k0 - 1 <;> by_cases h2 : isGood z <;> simp [h1, h2]
        simp_rw [h1, Finset.sum_boole]; rfl
      have hge : (1 / 2 : ℝ) * coordFlipInfl (clauseGate (C ℓ) k0) i ≤ ((2 : ℝ) ^ n)⁻¹ * (G_fin.card : ℝ) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
      rw [← mul_assoc ((2 : ℝ) ^ n) ((2 : ℝ) ^ n)⁻¹, mul_inv_cancel₀ (by positivity), one_mul] at hmul
      exact hmul
    have hG_ne : G_fin.Nonempty := by
      have hpos : (0 : ℝ) < (G_fin.card : ℝ) := lt_of_lt_of_le (by positivity) hG_card_ge
      exact Finset.card_pos.mp (by exact_mod_cast hpos)
    have hG_card_pos : (0 : ℝ) < (G_fin.card : ℝ) := by exact_mod_cast hG_ne.card_pos
    let X : Cube n → ℝ := fun z => ∑ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ, p_b b z
    have havg_X : (G_fin.card : ℝ)⁻¹ * ∑ z ∈ G_fin, X z ≤ 64 * lam + 8 := by
      have hsum_le_all : ((2 : ℝ) ^ n)⁻¹ * ∑ z ∈ G_fin, X z ≤
          expectation (fun z : Cube n => clauseDeriv (C ℓ) k0 i z * X z) := by
        unfold expectation
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hrew : ∑ z ∈ G_fin, X z = ∑ z ∈ G_fin, clauseDeriv (C ℓ) k0 i z * X z :=
          Finset.sum_congr rfl fun z hz => by
            rw [clauseDeriv_eq_ind_slice hi hk1, if_pos (Finset.mem_filter.mp hz).2.1, one_mul]
        rw [hrew]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G_fin) fun z _ _ => ?_
        exact mul_nonneg (by rw [clauseDeriv_eq_ind_slice hi hk1]; split_ifs <;> norm_num)
          (Finset.sum_nonneg fun _ _ => binomTailProb_nonneg _ _)
      have hsum_X : ∑ z ∈ G_fin, X z ≤ ((2 : ℝ) ^ n) * ((32 * lam + 4) * coordFlipInfl (clauseGate (C ℓ) k0) i) := by
        have h1 := hsum_le_all.trans hsum_pb_le
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
        rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h2
      rw [inv_mul_le_iff₀ hG_card_pos]
      calc ∑ z ∈ G_fin, X z
          ≤ ((2 : ℝ) ^ n) * ((32 * lam + 4) * coordFlipInfl (clauseGate (C ℓ) k0) i) := hsum_X
        _ = (64 * lam + 8) * (((2 : ℝ) ^ n) * ((1 / 2 : ℝ) * coordFlipInfl (clauseGate (C ℓ) k0) i)) := by ring
        _ ≤ (64 * lam + 8) * (G_fin.card : ℝ) := mul_le_mul_of_nonneg_left hG_card_ge (by positivity)
        _ = (G_fin.card : ℝ) * (64 * lam + 8) := by ring
    have hstep1 :
        ((2 : ℝ) ^ n)⁻¹ * ∑ z ∈ G_fin, Real.exp (-3 * X z) ≤
        expectation (fun z : Cube n =>
          clauseDeriv (C ℓ) k0 i z *
            expectation (fun y : Cube n =>
              ∏ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ,
                (1 - indOfBool (clauseGate (C b) k0)
                  (fun j => if j ∈ C ℓ then Function.update z i true j else y j)))) := by
      have hmono_z :
          expectation (fun z : Cube n =>
            clauseDeriv (C ℓ) k0 i z * ∏ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ, (1 - p_b b z)) ≤
          expectation (fun z : Cube n =>
            clauseDeriv (C ℓ) k0 i z *
              expectation (fun y : Cube n =>
                ∏ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ,
                  (1 - indOfBool (clauseGate (C b) k0)
                    (fun j => if j ∈ C ℓ then Function.update z i true j else y j)))) :=
        expectation_mono fun z => mul_le_mul_of_nonneg_left (hfkg_z z)
          (by rw [clauseDeriv_eq_ind_slice hi hk1]; split_ifs <;> norm_num)
      refine le_trans ?_ hmono_z
      unfold expectation
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hterm_G : ∀ z ∈ G_fin,
          Real.exp (-3 * X z) ≤
          clauseDeriv (C ℓ) k0 i z * ∏ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ, (1 - p_b b z) := by
        intro z hz
        have hmem := (Finset.mem_filter.mp hz).2
        rw [clauseDeriv_eq_ind_slice hi hk1, if_pos hmem.1, one_mul]
        dsimp only [X]
        rw [Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun b hb => ?_
        exact exp_neg_three_le_one_sub (binomTailProb_nonneg _ _) (hpb_le_on_G z hmem.2 b hb)
      calc ∑ z ∈ G_fin, Real.exp (-3 * X z)
          ≤ ∑ z ∈ G_fin, clauseDeriv (C ℓ) k0 i z *
              ∏ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ, (1 - p_b b z) := Finset.sum_le_sum hterm_G
        _ ≤ ∑ z : Cube n, clauseDeriv (C ℓ) k0 i z *
              ∏ b ∈ (Finset.univ : Finset (Fin N)).erase ℓ, (1 - p_b b z) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G_fin) fun z _ _ =>
              mul_nonneg (by rw [clauseDeriv_eq_ind_slice hi hk1]; split_ifs <;> norm_num)
                (Finset.prod_nonneg fun b _ => by
                  have hle1 := binomTailProb_le_one (C b \ C ℓ).card (k0 - clauseWeight (C b ∩ C ℓ) (Function.update z i true))
                  dsimp only [p_b]; linarith)
    have hjensen := exp_avg_le_avg_exp G_fin hG_ne (fun z => -3 * X z)
    have havg_neg : -940 * lam - 24 ≤ (G_fin.card : ℝ)⁻¹ * ∑ z ∈ G_fin, (-3 * X z) := by
      rw [← Finset.mul_sum]
      have h1 : (G_fin.card : ℝ)⁻¹ * (-3 * ∑ z ∈ G_fin, X z) = -3 * ((G_fin.card : ℝ)⁻¹ * ∑ z ∈ G_fin, X z) := by ring
      rw [h1]; linarith
    have hexp_ge : Real.exp (-940 * lam - 24) ≤ Real.exp ((G_fin.card : ℝ)⁻¹ * ∑ z ∈ G_fin, (-3 * X z)) :=
      Real.exp_le_exp.mpr havg_neg
    have hfinal_G :
        (1 / 2 : ℝ) * Real.exp (-940 * lam - 24) * coordFlipInfl (clauseGate (C ℓ) k0) i ≤
        ((2 : ℝ) ^ n)⁻¹ * ∑ z ∈ G_fin, Real.exp (-3 * X z) := by
      have h1 : ((2 : ℝ) ^ n) * ((1 / 2 : ℝ) * coordFlipInfl (clauseGate (C ℓ) k0) i) *
          Real.exp (-940 * lam - 24) ≤ ∑ z ∈ G_fin, Real.exp (-3 * X z) :=
        (mul_le_mul hG_card_ge hexp_ge (Real.exp_pos _).le hG_card_pos.le).trans hjensen
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹)
      have hL : ((2 : ℝ) ^ n)⁻¹ * (((2 : ℝ) ^ n) * ((1 / 2 : ℝ) * coordFlipInfl (clauseGate (C ℓ) k0) i) *
          Real.exp (-940 * lam - 24)) =
          (1 / 2 : ℝ) * Real.exp (-940 * lam - 24) * coordFlipInfl (clauseGate (C ℓ) k0) i := by
        field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)]
      linarith
    exact hfinal_G.trans hstep1
  have hsum_I :
      (1 / 2 : ℝ) * Real.exp (-940 * lam - 24) * ∑ ℓ : Fin N, totalFlipInfl (clauseGate (C ℓ) k0) =
      ∑ ℓ : Fin N, ∑ i ∈ C ℓ,
        (1 / 2 : ℝ) * Real.exp (-940 * lam - 24) * coordFlipInfl (clauseGate (C ℓ) k0) i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hsub : totalFlipInfl (clauseGate (C ℓ) k0) = ∑ i ∈ C ℓ, coordFlipInfl (clauseGate (C ℓ) k0) i := by
      unfold totalFlipInfl; symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      unfold coordFlipInfl
      have h0 : ∀ x : Cube n, clauseGate (C ℓ) k0 x = clauseGate (C ℓ) k0 (flipCoord x i) := fun x => by
        have hcw : clauseWeight (C ℓ) x = clauseWeight (C ℓ) (flipCoord x i) := by
          unfold clauseWeight; congr 1; ext j; simp only [Finset.mem_filter]
          have hne : j ∈ C ℓ → j ≠ i := fun hj h => hi (h ▸ hj)
          exact ⟨fun ⟨hj, hx⟩ => ⟨hj, by simpa [flipCoord, Function.update_of_ne (hne hj)] using hx⟩,
                 fun ⟨hj, hx⟩ => ⟨hj, by simpa [flipCoord, Function.update_of_ne (hne hj)] using hx⟩⟩
        unfold clauseGate; rw [hcw]
      have hzero : ∀ x : Cube n, (if clauseGate (C ℓ) k0 x ≠ clauseGate (C ℓ) k0 (flipCoord x i) then (1 : ℝ) else 0) = 0 :=
        fun x => if_neg (not_not.mpr (h0 x))
      unfold expectation; rw [Finset.sum_eq_zero (fun x _ => hzero x), mul_zero]
    rw [hsub, Finset.mul_sum]
  rw [hsum_I]
  exact (Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun i hi => hper_pair ℓ i hi).trans
    (orClauses_influence_ge_disj C k0)

/-! ### Part 6: Peres Import Bridge, Clause-Covering Gibbs Subprobability, and Flagship Theorem -/

/-- Bridge from `clauseGate B k0` on `Cube n` to `Standalone.BiasedPeresNoise.biased_peres_noise_sensitivity`
(already Lean-verified with zero external hypotheses in `Standalone/BiasedPeresNoise.lean`). -/
private lemma clauseGate_noiseSensitivity_le {n M k0 : ℕ} {B : Finset (Fin n)}
    (hB : B.card = M) (hM : 1 ≤ M) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    noiseSensitivity δ (clauseGate B k0) ≤
      3 * Real.sqrt (2 * δ / (M : ℝ)) * totalFlipInfl (clauseGate B k0) := by
  let e : {j : Fin n // j ∈ B} ≃ Fin M := B.equivFin.trans (Fin.castOrderIso hB).toEquiv
  let eqCube : Cube n ≃ (Fin M → Bool) × ({j : Fin n // j ∉ B} → Bool) :=
    { toFun := fun x => (fun r => x (e.symm r).1, fun j => x j.1)
      invFun := fun p j => if hj : j ∈ B then p.1 (e ⟨j, hj⟩) else p.2 ⟨j, hj⟩
      left_inv := fun x => by
        funext j; dsimp only; split_ifs with hj
        · simp
        · rfl
      right_inv := fun ⟨u, v⟩ => by
        refine Prod.ext (funext fun r => ?_) (funext fun ⟨j, hj⟩ => ?_)
        · dsimp only; rw [dif_pos (e.symm r).2]; simp
        · simp [hj] }
  have hgate_eq : ∀ u : Fin M → Bool, ∀ v : {j : Fin n // j ∉ B} → Bool,
      clauseGate B k0 (eqCube.symm (u, v)) = Standalone.BiasedPeresNoise.symThreshold M k0 u := by
    intro u v
    have hcw : clauseWeight B (eqCube.symm (u, v)) = Standalone.BiasedPeresNoise.hammingWeight u := by
      unfold clauseWeight Standalone.BiasedPeresNoise.hammingWeight
      refine Finset.card_bij (fun j hj => e ⟨j, (Finset.mem_filter.mp hj).1⟩) ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa [eqCube, hj.1] using hj.2
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := e.injective heq
        exact congrArg Subtype.val h1
      · intro r hr; rw [Finset.mem_filter] at hr
        refine ⟨(e.symm r).1, Finset.mem_filter.mpr ⟨(e.symm r).2, ?_⟩, by simp⟩
        simp only [eqCube, Equiv.coe_fn_symm_mk]
        rw [dif_pos (e.symm r).2]; simpa using hr.2
    unfold clauseGate Standalone.BiasedPeresNoise.symThreshold; rw [hcw]
  -- Step 1: noiseSensitivity δ (clauseGate B k0) = Standalone.BiasedPeresNoise.noiseSensitivity δ (symThreshold M k0)
  have hNS_eq : noiseSensitivity δ (clauseGate B k0) =
      Standalone.BiasedPeresNoise.noiseSensitivity δ (Standalone.BiasedPeresNoise.symThreshold M k0) := by
    unfold noiseSensitivity Standalone.BiasedPeresNoise.noiseSensitivity
    have hcard : B.card + Bᶜ.card = n := by
      have hle : B.card ≤ n := by simpa using Finset.card_le_univ B
      rw [Finset.card_compl, Fintype.card_fin]; omega
    have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ M * (2 : ℝ) ^ Bᶜ.card := by rw [← pow_add, ← hB, hcard]
    rw [h2n, mul_inv, mul_assoc]; congr 1
    rw [Fintype.sum_equiv eqCube _ (fun p => ∑ y : Cube n,
      (∏ j : Fin n, if y j = eqCube.symm p j then (1 - δ) else δ) *
        (if clauseGate B k0 (eqCube.symm p) ≠ clauseGate B k0 y then (1 : ℝ) else 0))
      (fun x => by simp)]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ u : Fin M → Bool, ∀ v : {j : Fin n // j ∉ B} → Bool,
        ∑ y : Cube n, (∏ j : Fin n, if y j = eqCube.symm (u, v) j then (1 - δ) else δ) *
          (if clauseGate B k0 (eqCube.symm (u, v)) ≠ clauseGate B k0 y then (1 : ℝ) else 0) =
        ∑ u' : Fin M → Bool, (∏ r : Fin M, if u' r = u r then (1 - δ) else δ) *
          (if Standalone.BiasedPeresNoise.symThreshold M k0 u ≠
              Standalone.BiasedPeresNoise.symThreshold M k0 u' then (1 : ℝ) else 0) := by
      intro u v
      rw [Fintype.sum_equiv eqCube _ (fun q =>
        (∏ j : Fin n, if eqCube.symm q j = eqCube.symm (u, v) j then (1 - δ) else δ) *
          (if clauseGate B k0 (eqCube.symm (u, v)) ≠ clauseGate B k0 (eqCube.symm q) then (1 : ℝ) else 0))
        (fun y => by simp)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u' _ => ?_
      have hfac : ∀ v' : {j : Fin n // j ∉ B} → Bool,
          (∏ j : Fin n, if eqCube.symm (u', v') j = eqCube.symm (u, v) j then (1 - δ) else δ) =
          (∏ r : Fin M, if u' r = u r then (1 - δ) else δ) *
          (∏ j : {j : Fin n // j ∉ B}, if v' j = v j then (1 - δ) else δ) := by
        intro v'
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => j ∈ B)]
        congr 1
        · have hflt : Finset.univ.filter (fun j : Fin n => j ∈ B) = B := by ext j; simp
          rw [hflt, ← Finset.prod_attach B]
          exact Fintype.prod_equiv e _ _ fun ⟨j, hj⟩ => by dsimp only [eqCube]; simp [hj]
        · rw [← Finset.prod_attach (Finset.univ.filter (fun j : Fin n => j ∉ B))]
          refine Fintype.prod_equiv
            ({ toFun := fun ⟨j, hj⟩ => ⟨j, (Finset.mem_filter.mp hj).2⟩
               invFun := fun ⟨j, hj⟩ => ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
               left_inv := fun ⟨_, _⟩ => rfl
               right_inv := fun ⟨_, _⟩ => rfl }) _ _ fun ⟨j, hj⟩ => by
            have hjnot : j ∉ B := (Finset.mem_filter.mp hj).2
            dsimp only [eqCube]; simp [hjnot]
      have hker1 : ∑ v' : {j : Fin n // j ∉ B} → Bool,
          ∏ j : {j : Fin n // j ∉ B}, (if v' j = v j then (1 - δ) else δ) = 1 := by
        rw [← Fintype.prod_sum (fun j b => if b = v j then (1 - δ) else δ)]
        exact Finset.prod_eq_one fun j _ => by cases v j <;> simp
      simp_rw [hfac, hgate_eq]
      calc ∑ v' : {j : Fin n // j ∉ B} → Bool,
            ((∏ r : Fin M, if u' r = u r then (1 - δ) else δ) *
              (∏ j : {j : Fin n // j ∉ B}, if v' j = v j then (1 - δ) else δ)) *
            (if Standalone.BiasedPeresNoise.symThreshold M k0 u ≠
                Standalone.BiasedPeresNoise.symThreshold M k0 u' then (1 : ℝ) else 0)
          = ((∏ r : Fin M, if u' r = u r then (1 - δ) else δ) *
              (if Standalone.BiasedPeresNoise.symThreshold M k0 u ≠
                  Standalone.BiasedPeresNoise.symThreshold M k0 u' then (1 : ℝ) else 0)) *
              ∑ v' : {j : Fin n // j ∉ B} → Bool,
                ∏ j : {j : Fin n // j ∉ B}, if v' j = v j then (1 - δ) else δ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [hker1, mul_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    have hsub : Fintype.card {j : Fin n // j ∉ B} = Bᶜ.card := by
      rw [Fintype.card_subtype]; congr 1; ext j; simp
    rw [hsub, ← Finset.mul_sum]; push_cast
    have h2p : (2 : ℝ) ^ Bᶜ.card ≠ 0 := by positivity
    field_simp [h2p]
  -- Step 2: totalFlipInfl (clauseGate B k0) = Standalone.BiasedPeresNoise.totalInfluence (symThreshold M k0)
  have hI_eq : totalFlipInfl (clauseGate B k0) =
      Standalone.BiasedPeresNoise.totalInfluence (Standalone.BiasedPeresNoise.symThreshold M k0) := by
    unfold totalFlipInfl Standalone.BiasedPeresNoise.totalInfluence
    have hout : ∀ i : Fin n, i ∉ B → coordFlipInfl (clauseGate B k0) i = 0 := by
      intro i hi; unfold coordFlipInfl expectation
      have h0 : ∀ x : Cube n, (if clauseGate B k0 x ≠ clauseGate B k0 (flipCoord x i) then (1 : ℝ) else 0) = 0 := by
        intro x; apply if_neg; rw [not_not]
        have hcw : clauseWeight B x = clauseWeight B (flipCoord x i) := by
          unfold clauseWeight; congr 1; ext j; simp only [Finset.mem_filter]
          have hne : j ∈ B → j ≠ i := fun hj h => hi (h ▸ hj)
          exact ⟨fun ⟨hj, hx⟩ => ⟨hj, by simpa [flipCoord, Function.update_of_ne (hne hj)] using hx⟩,
                 fun ⟨hj, hx⟩ => ⟨hj, by simpa [flipCoord, Function.update_of_ne (hne hj)] using hx⟩⟩
        unfold clauseGate; rw [hcw]
      rw [Finset.sum_eq_zero (fun x _ => h0 x), mul_zero]
    have hsumB : ∑ i : Fin n, coordFlipInfl (clauseGate B k0) i = ∑ i ∈ B, coordFlipInfl (clauseGate B k0) i := by
      symm; exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hout i hi
    rw [hsumB, ← Finset.sum_attach B]
    refine Fintype.sum_equiv e _ _ fun ⟨i, hi⟩ => ?_
    unfold coordFlipInfl expectation Standalone.BiasedPeresNoise.coordInfluence
    have hcard : B.card + Bᶜ.card = n := by
      have hle : B.card ≤ n := by simpa using Finset.card_le_univ B
      rw [Finset.card_compl, Fintype.card_fin]; omega
    have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ M * (2 : ℝ) ^ Bᶜ.card := by rw [← pow_add, ← hB, hcard]
    rw [h2n, mul_inv, mul_assoc]; congr 1
    rw [Fintype.sum_equiv eqCube _ (fun p =>
      if clauseGate B k0 (eqCube.symm p) ≠ clauseGate B k0 (flipCoord (eqCube.symm p) i)
      then (1 : ℝ) else 0) (fun x => by simp)]
    rw [Fintype.sum_prod_type]
    have hflip : ∀ u : Fin M → Bool, ∀ v : {j : Fin n // j ∉ B} → Bool,
        flipCoord (eqCube.symm (u, v)) i = eqCube.symm (Standalone.BiasedPeresNoise.flipCoord u (e ⟨i, hi⟩), v) := by
      intro u v; funext j
      unfold flipCoord Standalone.BiasedPeresNoise.flipCoord
      by_cases hji : j = i
      · subst hji; dsimp only [eqCube]; simp [hi]
      · rw [Function.update_of_ne hji]
        simp only [eqCube, Equiv.coe_fn_symm_mk]
        by_cases hjB : j ∈ B
        · rw [dif_pos hjB, dif_pos hjB]
          have hne : e ⟨j, hjB⟩ ≠ e ⟨i, hi⟩ := fun h => hji (congrArg Subtype.val (e.injective h))
          rw [Function.update_of_ne hne]
        · rw [dif_neg hjB, dif_neg hjB]
    simp_rw [hflip, hgate_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    have hsub : Fintype.card {j : Fin n // j ∉ B} = Bᶜ.card := by
      rw [Fintype.card_subtype]; congr 1; ext j; simp
    rw [hsub, ← Finset.mul_sum]; push_cast
    have h2p : (2 : ℝ) ^ Bᶜ.card ≠ 0 := by positivity
    field_simp [h2p]
  rw [hNS_eq, hI_eq]
  exact Standalone.BiasedPeresNoise.biased_peres_noise_sensitivity hM k0 hδ0 hδ1

/-- Union bound on noise sensitivity of `OR_N(h_1, ..., h_N)`:
`NS_δ(OR_N) ≤ ∑_ℓ NS_δ(h_ℓ)` for all `δ ∈ [0, 1]`. -/
private lemma orClauses_noiseSensitivity_le {n N : ℕ} (C : Fin N → Finset (Fin n)) (k0 : ℕ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    noiseSensitivity δ (orClauses C k0) ≤ ∑ ℓ : Fin N, noiseSensitivity δ (clauseGate (C ℓ) k0) := by
  unfold noiseSensitivity
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ => by split_ifs <;> linarith)
  by_cases hne : orClauses C k0 x ≠ orClauses C k0 y
  · rw [if_pos hne]
    have hex : ∃ ℓ : Fin N, clauseGate (C ℓ) k0 x ≠ clauseGate (C ℓ) k0 y := by
      by_contra hall; push Not at hall
      apply hne; unfold orClauses; congr 1
      exact propext ⟨fun ⟨ℓ, h⟩ => ⟨ℓ, hall ℓ ▸ h⟩, fun ⟨ℓ, h⟩ => ⟨ℓ, (hall ℓ).symm ▸ h⟩⟩
    rcases hex with ⟨ℓ₀, hℓ₀⟩
    calc (1 : ℝ) = if clauseGate (C ℓ₀) k0 x ≠ clauseGate (C ℓ₀) k0 y then (1 : ℝ) else 0 := (if_pos hℓ₀).symm
      _ ≤ ∑ ℓ : Fin N, if clauseGate (C ℓ) k0 x ≠ clauseGate (C ℓ) k0 y then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f := fun ℓ => if clauseGate (C ℓ) k0 x ≠ clauseGate (C ℓ) k0 y then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ ℓ₀)
  · rw [if_neg hne]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- **Term A Bound (Elementary Dyadic Scale Summation + Biased Peres Lemma):**
For all `M ≥ 1` and uniform clause size `M`, letting `f := pmOfBool (orClauses C k0)`:
`∑_{S ≠ ∅} |S| f̂(S)^2 max 0 (log(2 e M / |S|)) ≤ 170 * ∑_ℓ I_flip(h_ℓ)`. -/
private lemma or_peres_log_degree_bound {n N M k0 : ℕ}
    (C : Fin N → Finset (Fin n)) (hM : 1 ≤ M) (h_card : ∀ ℓ : Fin N, (C ℓ).card = M) :
    let f := pmOfBool (orClauses C k0)
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
      (S.card : ℝ) * (fourierCoeff f S) ^ 2 *
        max 0 (Real.log (2 * Real.exp 1 * (M : ℝ) / (S.card : ℝ))) ≤
      170 * ∑ ℓ : Fin N, totalFlipInfl (clauseGate (C ℓ) k0) := by
  intro f
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set K_M : ℕ := Nat.log 2 (12 * M)
  have hKM_lo : 2 ^ K_M ≤ 12 * M := Nat.pow_log_le_self 2 (by omega)
  have hKM_hi : 12 * M < 2 ^ (K_M + 1) := Nat.lt_pow_succ_log_self (by norm_num) (12 * M)
  -- Elementary inequality: exp(-t) ≤ 1 - t + t^2 / 2 for all t ≥ 0
  have hexp_neg_le : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
    intro t ht
    let g : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x)
    have hg_deriv : ∀ x : ℝ, HasDerivAt g (x - 1 + Real.exp (-x)) x := fun x => by
      have h1 : HasDerivAt (fun u => 1 - u) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
      have h2 : HasDerivAt (fun u => u ^ 2 / 2) x x := by
        have h3 := (hasDerivAt_pow 2 x).div_const 2
        have heq : (2 : ℝ) * x ^ (2 - 1) / 2 = x := by ring
        simpa [heq] using h3
      have h3 : HasDerivAt (fun u => Real.exp (-u)) (-Real.exp (-x)) x := by
        have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
        have heq : Real.exp (-x) * -1 = -Real.exp (-x) := by ring
        rwa [heq] at h
      have hcomb := (h1.add h2).sub h3
      have heq : -1 + x - -Real.exp (-x) = x - 1 + Real.exp (-x) := by ring
      rwa [heq] at hcomb
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun x _ => (hg_deriv x).continuousAt.continuousWithinAt
      · exact fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt
      · intro x _
        rw [(hg_deriv x).deriv]; linarith [Real.add_one_le_exp (-x)]
    have hg0 : g 0 = 0 := by dsimp only [g]; norm_num
    have hgt : 0 ≤ g t := by rw [← hg0]; exact hmono (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp only [g] at hgt; linarith
  -- Lower bound on dyadic spectral multiplier: ∑_{k=0}^{K_M} 2^k (1 - (1 - 2^{-k})^d) ≥ (1/2) d max 0 (log(2 e M / d))!
  have hdyad_lb : ∀ d : ℕ, 1 ≤ d →
      (1 / 2 : ℝ) * (d : ℝ) * max 0 (Real.log (2 * Real.exp 1 * (M : ℝ) / (d : ℝ))) ≤
      ∑ k ∈ Finset.range (K_M + 1), (2 : ℝ) ^ k * (1 - (1 - ((2 : ℝ) ^ k)⁻¹) ^ d) := by
    intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hterm_nn : ∀ k : ℕ, 0 ≤ (2 : ℝ) ^ k * (1 - (1 - ((2 : ℝ) ^ k)⁻¹) ^ d) := fun k => by
      refine mul_nonneg (by positivity) ?_
      have h1 : 0 ≤ 1 - ((2 : ℝ) ^ k)⁻¹ := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
        linarith
      have h2 : (1 - ((2 : ℝ) ^ k)⁻¹) ^ d ≤ 1 := pow_le_one₀ h1 (by linarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)])
      linarith
    have hterm_ge : ∀ k : ℕ, d ≤ 2 ^ k →
        (1 / 2 : ℝ) * (d : ℝ) ≤ (2 : ℝ) ^ k * (1 - (1 - ((2 : ℝ) ^ k)⁻¹) ^ d) := by
      intro k hdk
      set x : ℝ := ((2 : ℝ) ^ k)⁻¹
      have hx0 : 0 ≤ x := by positivity
      have hdx_le1 : (d : ℝ) * x ≤ 1 := by
        dsimp only [x]; rw [mul_inv_le_iff₀ (by positivity), one_mul]; exact_mod_cast hdk
      have h1mx_nn : 0 ≤ 1 - x := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have : x ≤ 1 := inv_le_one_of_one_le₀ this
        linarith
      have hpow_le : (1 - x) ^ d ≤ Real.exp (-((d : ℝ) * x)) := by
        have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
        calc (1 - x) ^ d ≤ (Real.exp (-x)) ^ d := pow_le_pow_left₀ h1mx_nn h1 d
          _ = Real.exp (-((d : ℝ) * x)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hexp_bd := hexp_neg_le ((d : ℝ) * x) (by positivity)
      have h1sub : (1 / 2 : ℝ) * ((d : ℝ) * x) ≤ 1 - (1 - x) ^ d := by
        have hsq : ((d : ℝ) * x) ^ 2 ≤ (d : ℝ) * x := by nlinarith [mul_nonneg hd_pos.le hx0]
        linarith [hpow_le.trans hexp_bd]
      have hmul := mul_le_mul_of_nonneg_left h1sub (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
      have hL : (2 : ℝ) ^ k * ((1 / 2 : ℝ) * ((d : ℝ) * x)) = (1 / 2 : ℝ) * (d : ℝ) := by
        dsimp only [x]; field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]
      linarith
    -- Let k0 = Nat.clog 2 d (so d ≤ 2^k0 and 2^k0 ≤ 2 * d)
    set k0 := Nat.clog 2 d
    have hd_le_2k0 : d ≤ 2 ^ k0 := Nat.le_pow_clog (by norm_num) d
    have h2k0_le_2d : 2 ^ k0 ≤ 2 * d := by
      by_cases hd1 : d = 1
      · subst hd1; simp [k0]
      · have hk0_pos : 1 ≤ k0 := by
          by_contra h; push Not at h
          have hk0 : k0 = 0 := by omega
          rw [hk0, pow_zero] at hd_le_2k0; omega
        have hlt : 2 ^ (k0 - 1) < d := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
        have hpow : 2 ^ k0 = 2 * 2 ^ (k0 - 1) := by
          conv_lhs => rw [show k0 = (k0 - 1) + 1 by omega, pow_succ]
          ring
        omega
    by_cases hk0_le : k0 ≤ K_M
    · have hsub_sum :
          ((K_M + 1 - k0 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (d : ℝ)) ≤
          ∑ k ∈ Finset.range (K_M + 1), (2 : ℝ) ^ k * (1 - (1 - ((2 : ℝ) ^ k)⁻¹) ^ d) := by
        have hsub : Finset.Ico k0 (K_M + 1) ⊆ Finset.range (K_M + 1) := fun k hk =>
          Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
        calc ((K_M + 1 - k0 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (d : ℝ))
            = ∑ _k ∈ Finset.Ico k0 (K_M + 1), ((1 / 2 : ℝ) * (d : ℝ)) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ ∑ k ∈ Finset.Ico k0 (K_M + 1), (2 : ℝ) ^ k * (1 - (1 - ((2 : ℝ) ^ k)⁻¹) ^ d) :=
              Finset.sum_le_sum fun k hk => hterm_ge k (hd_le_2k0.trans
                (Nat.pow_le_pow_right (by norm_num) (Finset.mem_Ico.mp hk).1))
          _ ≤ ∑ k ∈ Finset.range (K_M + 1), (2 : ℝ) ^ k * (1 - (1 - ((2 : ℝ) ^ k)⁻¹) ^ d) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hterm_nn k
      have hcnt_ge : max 0 (Real.log (2 * Real.exp 1 * (M : ℝ) / (d : ℝ))) ≤ ((K_M + 1 - k0 : ℕ) : ℝ) := by
        apply max_le (Nat.cast_nonneg _)
        have hpow_ge : 2 * Real.exp 1 * (M : ℝ) / (d : ℝ) ≤ (2 : ℝ) ^ (K_M + 1 - k0) := by
          rw [div_le_iff₀ hd_pos]
          have h1 : (2 : ℝ) ^ (K_M + 1) = (2 : ℝ) ^ (K_M + 1 - k0) * (2 : ℝ) ^ k0 := by
            rw [← pow_add]; congr 1; omega
          have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
          have h2 : (12 * (M : ℝ)) ≤ (2 : ℝ) ^ (K_M + 1) := by exact_mod_cast hKM_hi.le
          have h3 : (2 : ℝ) ^ k0 ≤ 2 * (d : ℝ) := by exact_mod_cast h2k0_le_2d
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (K_M + 1 - k0) by positivity]
        have hlog_le : Real.log (2 * Real.exp 1 * (M : ℝ) / (d : ℝ)) ≤
            ((K_M + 1 - k0 : ℕ) : ℝ) * Real.log 2 := by
          calc Real.log (2 * Real.exp 1 * (M : ℝ) / (d : ℝ))
              ≤ Real.log ((2 : ℝ) ^ (K_M + 1 - k0)) := Real.log_le_log (by positivity) hpow_ge
            _ = ((K_M + 1 - k0 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
        have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
        nlinarith [Nat.cast_nonneg (α := ℝ) (K_M + 1 - k0)]
      have hmul := mul_le_mul_of_nonneg_left hcnt_ge (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (d : ℝ))
      linarith
    · -- k0 > K_M implies 12 M < 2^{K_M + 1} ≤ 2^{k0} ≤ 2 d, so 2 e M / d < 1 and max 0 log = 0!
      push Not at hk0_le
      have hlt : 2 * Real.exp 1 * (M : ℝ) / (d : ℝ) ≤ 1 := by
        rw [div_le_one hd_pos]
        have hpow : 2 ^ (K_M + 1) ≤ 2 ^ k0 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h6M : 6 * M ≤ d := by omega
        have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have h6MR : 6 * (M : ℝ) ≤ (d : ℝ) := by exact_mod_cast h6M
        nlinarith
      have hmax0 : max 0 (Real.log (2 * Real.exp 1 * (M : ℝ) / (d : ℝ))) = 0 :=
        max_eq_left (Real.log_nonpos (by positivity) hlt)
      rw [hmax0, mul_zero]
      exact Finset.sum_nonneg fun k _ => hterm_nn k
  -- Combine lower bound with 2 * ∑_{k=0}^{K_M} 2^{k+1} * NS_{2^{-(k+1)}}(OR_N)
  have hLHS_le :
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
        (S.card : ℝ) * (fourierCoeff f S) ^ 2 *
          max 0 (Real.log (2 * Real.exp 1 * (M : ℝ) / (S.card : ℝ))) ≤
      2 * ∑ k ∈ Finset.range (K_M + 1),
        (2 : ℝ) ^ (k + 1) * noiseSensitivity (((2 : ℝ) ^ (k + 1))⁻¹) (orClauses C k0) := by
    have hns_rew : ∀ k : ℕ,
        (2 : ℝ) ^ (k + 1) * noiseSensitivity (((2 : ℝ) ^ (k + 1))⁻¹) (orClauses C k0) =
        ∑ S : Finset (Fin n), (2 : ℝ) ^ k * (1 - (1 - ((2 : ℝ) ^ k)⁻¹) ^ S.card) * (fourierCoeff f S) ^ 2 := by
      intro k
      rw [noiseSensitivity_eq_fourier, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      have h2k : 2 * ((2 : ℝ) ^ (k + 1))⁻¹ = ((2 : ℝ) ^ k)⁻¹ := by
        rw [pow_succ, mul_inv]; field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]
      have h2k1 : (2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) = (2 : ℝ) ^ k := by rw [pow_succ]; ring
      rw [h2k, h2k1]; ring
    simp_rw [hns_rew]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hsub :
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
          (S.card : ℝ) * (fourierCoeff f S) ^ 2 *
            max 0 (Real.log (2 * Real.exp 1 * (M : ℝ) / (S.card : ℝ))) ≤
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
          2 * ∑ k ∈ Finset.range (K_M + 1),
            (2 : ℝ) ^ k * (1 - (1 - ((2 : ℝ) ^ k)⁻¹) ^ S.card) * (fourierCoeff f S) ^ 2 := by
      refine Finset.sum_le_sum fun S hS => ?_
      have hSne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
      have hS1 : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
      rw [← Finset.sum_mul]
      have h1 := hdyad_lb S.card hS1
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (fourierCoeff f S))
      linarith
    refine hsub.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun S _ _ => ?_)
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => mul_nonneg ?_ (sq_nonneg _))
    refine mul_nonneg (by positivity) ?_
    have h1 : 0 ≤ 1 - ((2 : ℝ) ^ k)⁻¹ := by
      have : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      linarith
    have h2 : (1 - ((2 : ℝ) ^ k)⁻¹) ^ S.card ≤ 1 :=
      pow_le_one₀ h1 (by linarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)])
    linarith
  -- Upper bound via Union Bound + Biased Peres Lemma + geometric sum ∑_{k=0}^{K_M} (√2)^k
  set sumI : ℝ := ∑ ℓ : Fin N, totalFlipInfl (clauseGate (C ℓ) k0)
  have hsumI_nn : 0 ≤ sumI := Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun i _ =>
    expectation_nonneg fun _ => by split_ifs <;> norm_num
  have hsqrt_pow : ∀ (a : ℝ) (m : ℕ), 0 ≤ a → Real.sqrt (a ^ m) = (Real.sqrt a) ^ m := by
    intro a m ha; induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg ha m), ih]
  have hper_k : ∀ k : ℕ,
      (2 : ℝ) ^ (k + 1) * noiseSensitivity (((2 : ℝ) ^ (k + 1))⁻¹) (orClauses C k0) ≤
      (6 / Real.sqrt (M : ℝ)) * (Real.sqrt 2) ^ k * sumI := by
    intro k
    have hδ0 : 0 ≤ ((2 : ℝ) ^ (k + 1))⁻¹ := by positivity
    have hδ1 : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ 1 / 2 := by
      have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := k)]
      rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
    have hns_le : noiseSensitivity (((2 : ℝ) ^ (k + 1))⁻¹) (orClauses C k0) ≤
        3 * Real.sqrt (2 * ((2 : ℝ) ^ (k + 1))⁻¹ / (M : ℝ)) * sumI := by
      calc noiseSensitivity (((2 : ℝ) ^ (k + 1))⁻¹) (orClauses C k0)
          ≤ ∑ ℓ : Fin N, noiseSensitivity (((2 : ℝ) ^ (k + 1))⁻¹) (clauseGate (C ℓ) k0) :=
            orClauses_noiseSensitivity_le C k0 hδ0 (by linarith)
        _ ≤ ∑ ℓ : Fin N, (3 * Real.sqrt (2 * ((2 : ℝ) ^ (k + 1))⁻¹ / (M : ℝ)) *
              totalFlipInfl (clauseGate (C ℓ) k0)) :=
            Finset.sum_le_sum fun ℓ _ => clauseGate_noiseSensitivity_le (h_card ℓ) hM hδ0 hδ1
        _ = 3 * Real.sqrt (2 * ((2 : ℝ) ^ (k + 1))⁻¹ / (M : ℝ)) * sumI := (Finset.mul_sum _ _ _).symm
    have hcoeff : (2 : ℝ) ^ (k + 1) * (3 * Real.sqrt (2 * ((2 : ℝ) ^ (k + 1))⁻¹ / (M : ℝ))) =
        (6 / Real.sqrt (M : ℝ)) * (Real.sqrt 2) ^ k := by
      have h2k : 2 * ((2 : ℝ) ^ (k + 1))⁻¹ = ((2 : ℝ) ^ k)⁻¹ := by
        rw [pow_succ, mul_inv]; field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]
      rw [h2k, Real.sqrt_div (by positivity), Real.sqrt_inv, hsqrt_pow 2 k (by norm_num)]
      have hpow2 : (2 : ℝ) ^ k = (Real.sqrt 2) ^ k * (Real.sqrt 2) ^ k := by
        rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
      have hsq2_pos : 0 < (Real.sqrt 2) ^ k := by positivity
      rw [pow_succ, hpow2]
      field_simp [hsq2_pos.ne', (Real.sqrt_pos.mpr hM_pos).ne']; ring
    calc (2 : ℝ) ^ (k + 1) * noiseSensitivity (((2 : ℝ) ^ (k + 1))⁻¹) (orClauses C k0)
        ≤ (2 : ℝ) ^ (k + 1) * (3 * Real.sqrt (2 * ((2 : ℝ) ^ (k + 1))⁻¹ / (M : ℝ)) * sumI) :=
          mul_le_mul_of_nonneg_left hns_le (by positivity)
      _ = ((2 : ℝ) ^ (k + 1) * (3 * Real.sqrt (2 * ((2 : ℝ) ^ (k + 1))⁻¹ / (M : ℝ)))) * sumI := by ring
      _ = (6 / Real.sqrt (M : ℝ)) * (Real.sqrt 2) ^ k * sumI := by rw [hcoeff]
  -- Bound geometric sum ∑_{k=0}^{K_M} (√2)^k ≤ 4 * √(12 * M)
  have hgeom : ∑ k ∈ Finset.range (K_M + 1), (Real.sqrt 2) ^ k ≤ 4 * Real.sqrt (12 * (M : ℝ)) := by
    have hsq2_gt : (1.4 : ℝ) < Real.sqrt 2 := by
      have : (1.4 : ℝ) ^ 2 < 2 := by norm_num
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hsq2_lt : Real.sqrt 2 < (1.5 : ℝ) := by
      have : (2 : ℝ) < (1.5 : ℝ) ^ 2 := by norm_num
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hsum_eq : (Real.sqrt 2 - 1) * ∑ k ∈ Finset.range (K_M + 1), (Real.sqrt 2) ^ k =
        (Real.sqrt 2) ^ (K_M + 1) - 1 := by
      have h := geom_sum_mul (Real.sqrt 2) (K_M + 1)
      linarith
    have hpow_le : (Real.sqrt 2) ^ K_M ≤ Real.sqrt (12 * (M : ℝ)) := by
      rw [← hsqrt_pow 2 K_M (by norm_num)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hKM_lo)
    have hpow1_le : (Real.sqrt 2) ^ (K_M + 1) ≤ (1.5 : ℝ) * Real.sqrt (12 * (M : ℝ)) := by
      rw [pow_succ]; nlinarith [Real.sqrt_nonneg (12 * (M : ℝ)), Real.sqrt_nonneg 2]
    nlinarith [Real.sqrt_nonneg (12 * (M : ℝ))]
  have hfinal_const : 2 * ((6 / Real.sqrt (M : ℝ)) * (4 * Real.sqrt (12 * (M : ℝ)))) ≤ 170 := by
    have h12 : Real.sqrt (12 * (M : ℝ)) = Real.sqrt 12 * Real.sqrt (M : ℝ) := Real.sqrt_mul (by norm_num) _
    rw [h12]
    have hsimp : 2 * ((6 / Real.sqrt (M : ℝ)) * (4 * (Real.sqrt 12 * Real.sqrt (M : ℝ)))) =
        48 * Real.sqrt 12 := by
      field_simp [(Real.sqrt_pos.mpr hM_pos).ne']; ring
    rw [hsimp]
    have hsq12 : Real.sqrt 12 < 3.5 := by
      have : (12 : ℝ) < (3.5 : ℝ) ^ 2 := by norm_num
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 12 by norm_num), Real.sqrt_nonneg 12]
    linarith
  calc ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
        (S.card : ℝ) * (fourierCoeff f S) ^ 2 *
          max 0 (Real.log (2 * Real.exp 1 * (M : ℝ) / (S.card : ℝ)))
      ≤ 2 * ∑ k ∈ Finset.range (K_M + 1),
          (2 : ℝ) ^ (k + 1) * noiseSensitivity (((2 : ℝ) ^ (k + 1))⁻¹) (orClauses C k0) := hLHS_le
    _ ≤ 2 * ∑ k ∈ Finset.range (K_M + 1), ((6 / Real.sqrt (M : ℝ)) * (Real.sqrt 2) ^ k * sumI) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hper_k k) (by norm_num)
    _ = 2 * ((6 / Real.sqrt (M : ℝ)) * (∑ k ∈ Finset.range (K_M + 1), (Real.sqrt 2) ^ k)) * sumI := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ 2 * ((6 / Real.sqrt (M : ℝ)) * (4 * Real.sqrt (12 * (M : ℝ)))) * sumI :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hgeom (by positivity)) (by norm_num)) hsumI_nn
    _ ≤ 170 * sumI := mul_le_mul_of_nonneg_right hfinal_const hsumI_nn

/-- Minimal clause-covering number `r(S) = min {m : CoveredBy C m S}` (returns `0` if uncovered). -/
noncomputable def clauseCoverNum {n N : ℕ} (C : Fin N → Finset (Fin n)) (S : Finset (Fin n)) : ℕ :=
  open Classical in
  if h : ∃ m : ℕ, CoveredBy C m S then Nat.find h else 0

private lemma clauseCoverNum_spec {n N : ℕ} {C : Fin N → Finset (Fin n)} {S : Finset (Fin n)}
    (hcov : CoveredBy C N S) :
    CoveredBy C (clauseCoverNum C S) S ∧ clauseCoverNum C S ≤ N ∧
    (∀ m : ℕ, m < clauseCoverNum C S ↔ ¬ CoveredBy C m S) := by
  classical
  have hex : ∃ m : ℕ, CoveredBy C m S := ⟨N, hcov⟩
  have hdef : clauseCoverNum C S = Nat.find hex := dif_pos hex
  rw [hdef]
  refine ⟨Nat.find_spec hex, Nat.find_min' hex hcov, fun m => ⟨Nat.find_min hex, fun hnot => ?_⟩⟩
  by_contra hle; push Not at hle
  obtain ⟨J, hJm, hJS⟩ := Nat.find_spec hex
  exact hnot ⟨J, hJm.trans hle, hJS⟩

private lemma clauseCoverNum_pos {n N : ℕ} {C : Fin N → Finset (Fin n)} {S : Finset (Fin n)}
    (hSne : S ≠ ∅) (hcov : CoveredBy C N S) : 1 ≤ clauseCoverNum C S := by
  have hspec := (clauseCoverNum_spec hcov).1
  by_contra h0; push Not at h0
  have hr0 : clauseCoverNum C S = 0 := by omega
  rw [hr0] at hspec
  rcases hspec with ⟨J, hJ0, hJS⟩
  have hJe : J = ∅ := Finset.card_eq_zero.mp (by omega)
  rw [hJe, Finset.biUnion_empty, Finset.subset_empty] at hJS
  exact hSne hJS

/-- Elementary binomial upper bound `C(A, d) ≤ (e * A / d)^d` for `1 ≤ d`. -/
private lemma choose_le_exp_ratio_pow {A d : ℕ} (hd : 1 ≤ d) :
    (Nat.choose A d : ℝ) ≤ (Real.exp 1 * (A : ℝ) / (d : ℝ)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hdd_le : (d : ℝ) ^ d / (Nat.factorial d : ℝ) ≤ (Real.exp 1) ^ d := by
    rw [← Real.exp_nat_mul, mul_one]
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) d) (d + 1)
    exact (Finset.single_le_sum (f := fun k => (d : ℝ) ^ k / (Nat.factorial k : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self d))).trans hsum
  have hinv_fac : ((Nat.factorial d : ℝ))⁻¹ ≤ (Real.exp 1 / (d : ℝ)) ^ d := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h := hdd_le
    rwa [div_eq_mul_inv, mul_comm] at h
  calc (Nat.choose A d : ℝ)
      ≤ (A : ℝ) ^ d / (Nat.factorial d : ℝ) := choose_le_pow_div_factorial A d
    _ = (A : ℝ) ^ d * ((Nat.factorial d : ℝ))⁻¹ := div_eq_mul_inv _ _
    _ ≤ (A : ℝ) ^ d * (Real.exp 1 / (d : ℝ)) ^ d := mul_le_mul_of_nonneg_left hinv_fac (by positivity)
    _ = (Real.exp 1 * (A : ℝ) / (d : ℝ)) ^ d := by rw [← mul_pow]; congr 1; ring

/-- **Clause-Covering Gibbs Entropy Decomposition:**
Decomposes `H(OR_N)` into variance boundary `η(1-W) + η(W)` plus Terms A, B, and C. -/
private lemma clause_gibbs_entropy_decomp {n N M k0 : ℕ}
    (C : Fin N → Finset (Fin n)) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (h_card : ∀ ℓ : Fin N, (C ℓ).card = M) :
    open Classical in
    let f := pmOfBool (orClauses C k0)
    let W : ℝ := 1 - (fourierCoeff f ∅) ^ 2
    let 𝒮 : Finset (Finset (Fin n)) :=
      Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅ ∧ CoveredBy C N S)
    fourierEntropy f ≤
      (1 - W) * Real.log (1 / (1 - W)) + W * Real.log (1 / W) +
      ∑ S ∈ 𝒮, (S.card : ℝ) * (fourierCoeff f S) ^ 2 *
        max 0 (Real.log (2 * Real.exp 1 * (M : ℝ) / (S.card : ℝ))) +
      (Real.log (N : ℝ) + 1) * ∑ S ∈ 𝒮, (clauseCoverNum C S : ℝ) * (fourierCoeff f S) ^ 2 +
      ∑ S ∈ 𝒮, (S.card : ℝ) * (fourierCoeff f S) ^ 2 * Real.log (clauseCoverNum C S : ℝ) := by
  classical
  intro f W 𝒮
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  -- Fourier coefficients outside ⋃_ℓ C ℓ vanish!
  have hvanish : ∀ S : Finset (Fin n), ¬ CoveredBy C N S → fourierCoeff f S = 0 := by
    intro S hnot
    let U : Finset (Fin n) := (Finset.univ : Finset (Fin N)).biUnion C
    have hnotU : ¬ S ⊆ U := fun hsub => hnot ⟨Finset.univ, by simp, hsub⟩
    refine fourierCoeff_eq_zero_of_indep (U := U) (S := S) (fun x y hxy => ?_) hnotU
    unfold f pmOfBool orClauses
    have hcw : ∀ ℓ : Fin N, clauseWeight (C ℓ) x = clauseWeight (C ℓ) y := fun ℓ => by
      unfold clauseWeight; congr 1; ext j; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hj, hx⟩ => ⟨hj, by rwa [← hxy j (Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ ℓ, hj⟩)]⟩,
             fun ⟨hj, hy⟩ => ⟨hj, by rwa [hxy j (Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ ℓ, hj⟩)]⟩⟩
    have hdec : decide (∃ ℓ : Fin N, clauseGate (C ℓ) k0 x = true) =
        decide (∃ ℓ : Fin N, clauseGate (C ℓ) k0 y = true) :=
      decide_eq_decide.mpr ⟨fun ⟨ℓ, hℓ⟩ => ⟨ℓ, by unfold clauseGate at hℓ ⊢; rwa [← hcw ℓ]⟩,
                            fun ⟨ℓ, hℓ⟩ => ⟨ℓ, by unfold clauseGate at hℓ ⊢; rwa [hcw ℓ]⟩⟩
    rw [hdec]
  -- Parseval: ∑ S, f̂(S)^2 = 1 → ∑ S ∈ 𝒮, f̂(S)^2 = W
  have hpars1 : ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 = 1 := by
    rw [← parseval]
    have h1 : (fun x : Cube n => (f x) ^ 2) = fun _ => 1 := funext fun x => by
      dsimp only [f, pmOfBool]; cases orClauses C k0 x <;> norm_num
    rw [h1, expectation_const]
  have hW_eq : ∑ S ∈ 𝒮, (fourierCoeff f S) ^ 2 = W := by
    have hsplit : ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 =
        (fourierCoeff f ∅) ^ 2 + ∑ S ∈ 𝒮, (fourierCoeff f S) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
      congr 1; symm
      refine Finset.sum_subset (fun S hS => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hS).2.1, Finset.mem_univ _⟩)
        fun S hS hnot => ?_
      have hSne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
      have hnc : ¬ CoveredBy C N S := fun hc => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne, hc⟩)
      rw [hvanish S hnc]; ring
    dsimp only [W]; linarith
  have hH_split : fourierEntropy f =
      (1 - W) * Real.log (1 / (1 - W)) +
        ∑ S ∈ 𝒮, (fourierCoeff f S) ^ 2 * Real.log (1 / (fourierCoeff f S) ^ 2) := by
    unfold fourierEntropy
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    have h1W : 1 - W = (fourierCoeff f ∅) ^ 2 := by dsimp only [W]; ring
    rw [h1W]; congr 1; symm
    refine Finset.sum_subset (fun S hS => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hS).2.1, Finset.mem_univ _⟩)
      fun S hS hnot => ?_
    have hSne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
    have hnc : ¬ CoveredBy C N S := fun hc => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne, hc⟩)
    rw [hvanish S hnc]; simp
  -- Define explicit subprobability Q(S) on 𝒮
  let Q : Finset (Fin n) → ℝ := fun S =>
    ((2 : ℝ) ^ (clauseCoverNum C S) * (2 : ℝ) ^ S.card *
      (Nat.choose N (clauseCoverNum C S) : ℝ) * (Nat.choose (clauseCoverNum C S * M) S.card : ℝ))⁻¹
  have hQ_pos : ∀ S ∈ 𝒮, 0 < Q S := by
    intro S hS
    have hmem := (Finset.mem_filter.mp hS).2
    have hspec := clauseCoverNum_spec hmem.2
    have hr1 : 1 ≤ clauseCoverNum C S := clauseCoverNum_pos hmem.1 hmem.2
    have hrN : clauseCoverNum C S ≤ N := hspec.2.1
    have hd_le : S.card ≤ clauseCoverNum C S * M := by
      rcases hspec.1 with ⟨J, hJr, hJS⟩
      calc S.card ≤ (J.biUnion C).card := Finset.card_le_card hJS
        _ ≤ ∑ ℓ ∈ J, (C ℓ).card := Finset.card_biUnion_le
        _ = J.card * M := by simp [h_card]
        _ ≤ clauseCoverNum C S * M := Nat.mul_le_mul_right M hJr
    have hc1 : (0 : ℝ) < (Nat.choose N (clauseCoverNum C S) : ℝ) := by exact_mod_cast Nat.choose_pos hrN
    have hc2 : (0 : ℝ) < (Nat.choose (clauseCoverNum C S * M) S.card : ℝ) := by exact_mod_cast Nat.choose_pos hd_le
    dsimp only [Q]; positivity
  -- Prove ∑ S ∈ 𝒮, Q S ≤ 1 by grouping by (r, d)!
  have hQ_subprob : ∑ S ∈ 𝒮, Q S ≤ 1 := by
    -- Partition 𝒮 by r ∈ Icc 1 N, then by d ∈ Icc 1 (r * M)
    have hpart_r : 𝒮 = (Finset.Icc 1 N).biUnion (fun r => 𝒮.filter (fun S => clauseCoverNum C S = r)) := by
      ext S; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · intro hS
        have hmem := (Finset.mem_filter.mp hS).2
        exact ⟨clauseCoverNum C S, ⟨clauseCoverNum_pos hmem.1 hmem.2, (clauseCoverNum_spec hmem.2).2.1⟩, hS, rfl⟩
      · rintro ⟨_, _, hS, _⟩; exact hS
    rw [hpart_r, Finset.sum_biUnion]
    · -- For each r ∈ Icc 1 N, sum over d ∈ Icc 1 (r * M) gives ≤ 2^{-r}!
      have hper_r : ∀ r ∈ Finset.Icc 1 N,
          ∑ S ∈ 𝒮.filter (fun S => clauseCoverNum C S = r), Q S ≤ ((2 : ℝ) ^ r)⁻¹ := by
        intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrN : r ≤ N := (Finset.mem_Icc.mp hr).2
        have hpart_d : 𝒮.filter (fun S => clauseCoverNum C S = r) =
            (Finset.Icc 1 (r * M)).biUnion (fun d => (𝒮.filter (fun S => clauseCoverNum C S = r)).filter (fun S => S.card = d)) := by
          ext S; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
          constructor
          · rintro ⟨hS, hrc⟩
            have hmem := (Finset.mem_filter.mp hS).2
            have hd1 : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hmem.1)
            have hd_le : S.card ≤ r * M := by
              have hspec := (clauseCoverNum_spec hmem.2).1
              rw [hrc] at hspec; rcases hspec with ⟨J, hJr, hJS⟩
              calc S.card ≤ (J.biUnion C).card := Finset.card_le_card hJS
                _ ≤ ∑ ℓ ∈ J, (C ℓ).card := Finset.card_biUnion_le
                _ = J.card * M := by simp [h_card]
                _ ≤ r * M := Nat.mul_le_mul_right M hJr
            exact ⟨S.card, ⟨hd1, hd_le⟩, ⟨hS, hrc⟩, rfl⟩
          · rintro ⟨_, _, h, _⟩; exact h
        rw [hpart_d, Finset.sum_biUnion]
        · have hper_d : ∀ d ∈ Finset.Icc 1 (r * M),
              ∑ S ∈ (𝒮.filter (fun S => clauseCoverNum C S = r)).filter (fun S => S.card = d), Q S ≤
              ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ d)⁻¹ := by
            intro d hd
            have hd_le : d ≤ r * M := (Finset.mem_Icc.mp hd).2
            set ℱ := (𝒮.filter (fun S => clauseCoverNum C S = r)).filter (fun S => S.card = d)
            have hcard_ℱ : ℱ.card ≤ Nat.choose N r * Nat.choose (r * M) d := by
              -- Every S ∈ ℱ is in (J.biUnion C).powersetCard d for some J ∈ univ.powersetCard r!
              have hsub : ℱ ⊆ ((Finset.univ : Finset (Fin N)).powersetCard r).biUnion
                  (fun J => (J.biUnion C).powersetCard d) := by
                intro S hS
                simp only [ℱ, Finset.mem_filter] at hS
                have hspec := (clauseCoverNum_spec (Finset.mem_filter.mp hS.1.1).2.2).1
                rw [hS.1.2] at hspec
                rcases hspec with ⟨J, hJr, hJS⟩
                -- Pad J to J' ⊆ univ of exact cardinality r (since |J| ≤ r ≤ N)!
                obtain ⟨J', hJJ', hJ'card⟩ : ∃ J' : Finset (Fin N), J ⊆ J' ∧ J'.card = r := by
                  have hcompl_card : r - J.card ≤ (Finset.univ \ J).card := by
                    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
                    omega
                  obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hcompl_card
                  refine ⟨J ∪ K, Finset.subset_union_left, ?_⟩
                  have hdisj : Disjoint J K := Disjoint.mono_right hKsub Finset.disjoint_sdiff
                  rw [Finset.card_union_of_disjoint hdisj, hKcard]; omega
                refine Finset.mem_biUnion.mpr ⟨J', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJ'card⟩,
                  Finset.mem_powersetCard.mpr ⟨hJS.trans (Finset.biUnion_subset_biUnion_of_subset_left C hJJ'), hS.2⟩⟩
              calc ℱ.card
                  ≤ (((Finset.univ : Finset (Fin N)).powersetCard r).biUnion
                      (fun J => (J.biUnion C).powersetCard d)).card := Finset.card_le_card hsub
                _ ≤ ∑ J ∈ (Finset.univ : Finset (Fin N)).powersetCard r, ((J.biUnion C).powersetCard d).card :=
                    Finset.card_biUnion_le
                _ ≤ ∑ _J ∈ (Finset.univ : Finset (Fin N)).powersetCard r, Nat.choose (r * M) d := by
                    refine Finset.sum_le_sum fun J hJ => ?_
                    rw [Finset.card_powersetCard]
                    have hJcard : J.card = r := (Finset.mem_powersetCard.mp hJ).2
                    have hle : (J.biUnion C).card ≤ r * M := by
                      calc (J.biUnion C).card ≤ ∑ ℓ ∈ J, (C ℓ).card := Finset.card_biUnion_le
                        _ = J.card * M := by simp [h_card]
                        _ = r * M := by rw [hJcard]
                    exact Nat.choose_le_choose d hle
                _ = Nat.choose N r * Nat.choose (r * M) d := by
                    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            have hconstQ : ∀ S ∈ ℱ, Q S = ((2 : ℝ) ^ r * (2 : ℝ) ^ d *
                (Nat.choose N r : ℝ) * (Nat.choose (r * M) d : ℝ))⁻¹ := fun S hS => by
              simp only [ℱ, Finset.mem_filter] at hS
              dsimp only [Q]; rw [hS.1.2, hS.2]
            rw [Finset.sum_congr rfl hconstQ, Finset.sum_const, nsmul_eq_mul]
            have hc1 : (0 : ℝ) < (Nat.choose N r : ℝ) := by exact_mod_cast Nat.choose_pos hrN
            have hc2 : (0 : ℝ) < (Nat.choose (r * M) d : ℝ) := by exact_mod_cast Nat.choose_pos hd_le
            have hcardR : (ℱ.card : ℝ) ≤ (Nat.choose N r : ℝ) * (Nat.choose (r * M) d : ℝ) := by
              exact_mod_cast hcard_ℱ
            have hmul := mul_le_mul_of_nonneg_right hcardR (by positivity :
              (0 : ℝ) ≤ ((2 : ℝ) ^ r * (2 : ℝ) ^ d * (Nat.choose N r : ℝ) * (Nat.choose (r * M) d : ℝ))⁻¹)
            have hsimp : ((Nat.choose N r : ℝ) * (Nat.choose (r * M) d : ℝ)) *
                ((2 : ℝ) ^ r * (2 : ℝ) ^ d * (Nat.choose N r : ℝ) * (Nat.choose (r * M) d : ℝ))⁻¹ =
                ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ d)⁻¹ := by
              field_simp [(by positivity : (2 : ℝ) ^ r ≠ 0), (by positivity : (2 : ℝ) ^ d ≠ 0), hc1.ne', hc2.ne']
            linarith
          have hgeom_d : ∀ L : ℕ, ∑ d ∈ Finset.Icc 1 L, ((2 : ℝ) ^ d)⁻¹ ≤ 1 := by
            intro L; induction L with
            | zero => simp
            | succ L ih =>
              have hI : Finset.Icc 1 (L + 1) = (Finset.Icc 1 L) ∪ {L + 1} := by
                ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
              -- Actually prove exact sum = 1 - 2^{-L}!
              suffices hexact : ∀ m : ℕ, ∑ d ∈ Finset.Icc 1 m, ((2 : ℝ) ^ d)⁻¹ = 1 - ((2 : ℝ) ^ m)⁻¹ by
                rw [hexact (L + 1)]; linarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ (L + 1))⁻¹ by positivity]
              intro m; induction m with
              | zero => simp
              | succ m ihm =>
                have hIm : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
                  ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hIm, Finset.sum_insert (by simp), ihm, pow_succ, mul_inv]; ring
          calc ∑ d ∈ Finset.Icc 1 (r * M),
                ∑ S ∈ (𝒮.filter (fun S => clauseCoverNum C S = r)).filter (fun S => S.card = d), Q S
              ≤ ∑ d ∈ Finset.Icc 1 (r * M), (((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ d)⁻¹) := Finset.sum_le_sum hper_d
            _ = ((2 : ℝ) ^ r)⁻¹ * ∑ d ∈ Finset.Icc 1 (r * M), ((2 : ℝ) ^ d)⁻¹ := (Finset.mul_sum _ _ _).symm
            _ ≤ ((2 : ℝ) ^ r)⁻¹ * 1 := mul_le_mul_of_nonneg_left (hgeom_d (r * M)) (by positivity)
            _ = ((2 : ℝ) ^ r)⁻¹ := mul_one _
        · intro d₁ _ d₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro S h1 h2
          rw [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
      have hgeom_r : ∑ r ∈ Finset.Icc 1 N, ((2 : ℝ) ^ r)⁻¹ ≤ 1 := by
        suffices hexact : ∀ m : ℕ, ∑ r ∈ Finset.Icc 1 m, ((2 : ℝ) ^ r)⁻¹ = 1 - ((2 : ℝ) ^ m)⁻¹ by
          rw [hexact N]; linarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ N)⁻¹ by positivity]
        intro m; induction m with
        | zero => simp
        | succ m ihm =>
          have hIm : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIm, Finset.sum_insert (by simp), ihm, pow_succ, mul_inv]; ring
      exact (Finset.sum_le_sum hper_r).trans hgeom_r
    · intro r₁ _ r₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro S h1 h2
      rw [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  -- Gibbs inequality: ∑_{S ∈ 𝒮} p_S log(1/p_S) ≤ W log(1/W) + ∑_{S ∈ 𝒮} p_S log(1/Q(S))
  have hgibbs :
      ∑ S ∈ 𝒮, (fourierCoeff f S) ^ 2 * Real.log (1 / (fourierCoeff f S) ^ 2) ≤
      W * Real.log (1 / W) + ∑ S ∈ 𝒮, (fourierCoeff f S) ^ 2 * Real.log (1 / Q S) := by
    by_cases hW0 : W = 0
    · have hall0 : ∀ S ∈ 𝒮, (fourierCoeff f S) ^ 2 = 0 := fun S hS => by
        have hle : (fourierCoeff f S) ^ 2 ≤ ∑ T ∈ 𝒮, (fourierCoeff f T) ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) hS
        rw [hW_eq, hW0] at hle; linarith [sq_nonneg (fourierCoeff f S)]
      have hL : ∑ S ∈ 𝒮, (fourierCoeff f S) ^ 2 * Real.log (1 / (fourierCoeff f S) ^ 2) = 0 :=
        Finset.sum_eq_zero fun S hS => by rw [hall0 S hS, zero_mul]
      have hR : ∑ S ∈ 𝒮, (fourierCoeff f S) ^ 2 * Real.log (1 / Q S) = 0 :=
        Finset.sum_eq_zero fun S hS => by rw [hall0 S hS, zero_mul]
      rw [hL, hR, hW0, zero_mul, add_zero]
    · have hW_pos : 0 < W := lt_of_le_of_ne (hW_eq ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hW0)
      -- Pointwise: p_S * log(W * Q(S) / p_S) ≤ W * Q(S) - p_S!
      have hpoint : ∀ S ∈ 𝒮,
          (fourierCoeff f S) ^ 2 * Real.log (1 / (fourierCoeff f S) ^ 2) -
          (fourierCoeff f S) ^ 2 * Real.log (1 / W) -
          (fourierCoeff f S) ^ 2 * Real.log (1 / Q S) ≤
          W * Q S - (fourierCoeff f S) ^ 2 := by
        intro S hS
        set p := (fourierCoeff f S) ^ 2
        have hqS := hQ_pos S hS
        by_cases hp0 : p = 0
        · rw [hp0]; simp; positivity
        · have hp_pos : 0 < p := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hp0)
          have hlog_eq : Real.log (1 / p) - Real.log (1 / W) - Real.log (1 / Q S) =
              Real.log (W * Q S / p) := by
            conv_rhs => rw [Real.log_div (by positivity) hp_pos.ne', Real.log_mul hW_pos.ne' hqS.ne']
            rw [Real.log_div one_ne_zero hp_pos.ne', Real.log_div one_ne_zero hW_pos.ne',
                Real.log_div one_ne_zero hqS.ne', Real.log_one]; ring
          have h1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hW_pos hqS) hp_pos)
          have h2 := mul_le_mul_of_nonneg_left h1 hp_pos.le
          rw [mul_sub, mul_one, mul_div_cancel₀ _ hp_pos.ne'] at h2
          calc p * Real.log (1 / p) - p * Real.log (1 / W) - p * Real.log (1 / Q S)
              = p * (Real.log (1 / p) - Real.log (1 / W) - Real.log (1 / Q S)) := by ring
            _ = p * Real.log (W * Q S / p) := by rw [hlog_eq]
            _ ≤ W * Q S - p := h2
      have hsum := Finset.sum_le_sum hpoint
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, ← Finset.mul_sum, hW_eq] at hsum
      have hWQ_le : W * ∑ S ∈ 𝒮, Q S ≤ W := by
        calc W * ∑ S ∈ 𝒮, Q S ≤ W * 1 := mul_le_mul_of_nonneg_left hQ_subprob hW_pos.le
          _ = W := mul_one W
      linarith
  -- Pointwise upper bound on log(1 / Q(S)) for every S ∈ 𝒮!
  have hlogQ_le : ∀ S ∈ 𝒮,
      Real.log (1 / Q S) ≤
      (S.card : ℝ) * max 0 (Real.log (2 * Real.exp 1 * (M : ℝ) / (S.card : ℝ))) +
      (Real.log (N : ℝ) + 1) * (clauseCoverNum C S : ℝ) +
      (S.card : ℝ) * Real.log (clauseCoverNum C S : ℝ) := by
    intro S hS
    have hmem := (Finset.mem_filter.mp hS).2
    set r := clauseCoverNum C S
    set d := S.card
    have hr1 : 1 ≤ r := clauseCoverNum_pos hmem.1 hmem.2
    have hd1 : 1 ≤ d := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hmem.1)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hinv_le : 1 / Q S ≤ (2 * (N : ℝ)) ^ r * (2 * Real.exp 1 * (r : ℝ) * (M : ℝ) / (d : ℝ)) ^ d := by
      dsimp only [Q]; rw [one_div, inv_inv]
      have hc1 : (Nat.choose N r : ℝ) ≤ (N : ℝ) ^ r := by
        have h := choose_le_pow_div_factorial N r
        have hfac1 : (1 : ℝ) ≤ (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
        have hdiv : (N : ℝ) ^ r / (Nat.factorial r : ℝ) ≤ (N : ℝ) ^ r :=
          div_le_self (by positivity) hfac1
        exact h.trans hdiv
      have hc2 : (Nat.choose (r * M) d : ℝ) ≤ (Real.exp 1 * ((r : ℝ) * (M : ℝ)) / (d : ℝ)) ^ d := by
        simpa [Nat.cast_mul] using choose_le_exp_ratio_pow (A := r * M) hd1
      have hprod := mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity)
      calc (2 : ℝ) ^ r * (2 : ℝ) ^ d * (Nat.choose N r : ℝ) * (Nat.choose (r * M) d : ℝ)
          = ((2 : ℝ) ^ r * (2 : ℝ) ^ d) * ((Nat.choose N r : ℝ) * (Nat.choose (r * M) d : ℝ)) := by ring
        _ ≤ ((2 : ℝ) ^ r * (2 : ℝ) ^ d) *
              ((N : ℝ) ^ r * (Real.exp 1 * ((r : ℝ) * (M : ℝ)) / (d : ℝ)) ^ d) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (2 * (N : ℝ)) ^ r * (2 * Real.exp 1 * (r : ℝ) * (M : ℝ) / (d : ℝ)) ^ d := by
            rw [mul_pow, show 2 * Real.exp 1 * (r : ℝ) * (M : ℝ) / (d : ℝ) =
              2 * (Real.exp 1 * ((r : ℝ) * (M : ℝ)) / (d : ℝ)) by ring, mul_pow]; ring
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hlog_bd : Real.log (1 / Q S) ≤
        (r : ℝ) * (Real.log 2 + Real.log (N : ℝ)) +
        (d : ℝ) * (Real.log (2 * Real.exp 1 * (M : ℝ) / (d : ℝ)) + Real.log (r : ℝ)) := by
      calc Real.log (1 / Q S)
          ≤ Real.log ((2 * (N : ℝ)) ^ r * (2 * Real.exp 1 * (r : ℝ) * (M : ℝ) / (d : ℝ)) ^ d) :=
            Real.log_le_log (one_div_pos.mpr (hQ_pos S hS)) hinv_le
        _ = Real.log ((2 * (N : ℝ)) ^ r) + Real.log ((2 * Real.exp 1 * (r : ℝ) * (M : ℝ) / (d : ℝ)) ^ d) :=
            Real.log_mul (by positivity) (by positivity)
        _ = (r : ℝ) * Real.log (2 * (N : ℝ)) + (d : ℝ) * Real.log (2 * Real.exp 1 * (r : ℝ) * (M : ℝ) / (d : ℝ)) := by
            rw [Real.log_pow, Real.log_pow]
        _ = (r : ℝ) * (Real.log 2 + Real.log (N : ℝ)) +
              (d : ℝ) * (Real.log (2 * Real.exp 1 * (M : ℝ) / (d : ℝ)) + Real.log (r : ℝ)) := by
            rw [Real.log_mul (by norm_num) hN_pos.ne']
            have hrew : 2 * Real.exp 1 * (r : ℝ) * (M : ℝ) / (d : ℝ) =
                (2 * Real.exp 1 * (M : ℝ) / (d : ℝ)) * (r : ℝ) := by ring
            rw [hrew, Real.log_mul (by positivity) hr_pos.ne']
    have hmax := le_max_right (0 : ℝ) (Real.log (2 * Real.exp 1 * (M : ℝ) / (d : ℝ)))
    nlinarith [hr_pos, hd_pos]
  have hsumQ :
      ∑ S ∈ 𝒮, (fourierCoeff f S) ^ 2 * Real.log (1 / Q S) ≤
      ∑ S ∈ 𝒮, (S.card : ℝ) * (fourierCoeff f S) ^ 2 *
        max 0 (Real.log (2 * Real.exp 1 * (M : ℝ) / (S.card : ℝ))) +
      (Real.log (N : ℝ) + 1) * ∑ S ∈ 𝒮, (clauseCoverNum C S : ℝ) * (fourierCoeff f S) ^ 2 +
      ∑ S ∈ 𝒮, (S.card : ℝ) * (fourierCoeff f S) ^ 2 * Real.log (clauseCoverNum C S : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S hS => ?_
    have h1 := mul_le_mul_of_nonneg_left (hlogQ_le S hS) (sq_nonneg (fourierCoeff f S))
    linarith
  linarith

/-- **Variance Boundary Bound:**
For `M ≥ 36`, `N ≥ 2`, `4 * t ≤ M`, `t % 2 = M % 2`, `|C ℓ| = M`:
`η(1 - W) + η(W) ≤ (1 + 3 λ) I(f) + 32 ∑_ℓ I_flip(h_ℓ)` and `W ≤ 4 λ`. -/
private lemma or_variance_boundary_bound {n N M t : ℕ}
    (C : Fin N → Finset (Fin n)) (hM : 36 ≤ M) (hN : 2 ≤ N)
    (ht_le : 4 * t ≤ M) (ht_par : t % 2 = M % 2) (h_card : ∀ ℓ : Fin N, (C ℓ).card = M) :
    let k0 := (M + t) / 2
    let f := pmOfBool (orClauses C k0)
    let W : ℝ := 1 - (fourierCoeff f ∅) ^ 2
    let lam : ℝ := (N : ℝ) * binomTailProb M k0
    W ≤ 4 * lam ∧
    (1 - W) * Real.log (1 / (1 - W)) + W * Real.log (1 / W) ≤
      (1 + 3 * lam) * totalInfluence f + 32 * ∑ ℓ : Fin N, totalFlipInfl (clauseGate (C ℓ) k0) := by
  intro k0 f W lam
  have hM2 : 2 ≤ M := by omega
  have h2k0 : 2 * k0 = M + t := by omega
  set q : ℝ := binomTailProb M k0
  have hq_pos : 0 < q := (lemma5_log_inv_q hM ht_le ht_par).1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlam_pos : 0 < lam := mul_pos hN_pos hq_pos
  set p : ℝ := expectation (indOfBool (orClauses C k0))
  -- Exact variance identity: W = 4 * p * (1 - p)
  have hW_4p : W = 4 * p * (1 - p) := by
    have hf0 : fourierCoeff f ∅ = 2 * p - 1 := by
      unfold fourierCoeff chi
      simp only [Finset.prod_empty, mul_one]
      have hpt : (f : Cube n → ℝ) = fun x => 2 * indOfBool (orClauses C k0) x - 1 := funext fun x => by
        dsimp only [f, pmOfBool, indOfBool]; cases orClauses C k0 x <;> norm_num
      rw [hpt, expectation_sub, expectation_const_mul, expectation_const]
    dsimp only [W]; rw [hf0]; ring
  have hp_nn : 0 ≤ p := expectation_nonneg fun _ => by unfold indOfBool; split_ifs <;> norm_num
  have hp_le1 : p ≤ 1 := by
    calc p ≤ expectation (fun _ : Cube n => (1 : ℝ)) :=
          expectation_mono fun _ => by unfold indOfBool; split_ifs <;> norm_num
      _ = 1 := expectation_const 1
  -- Union bound p ≤ λ and single-clause lower bound q ≤ p
  have hclause_prob : ∀ ℓ : Fin N, expectation (indOfBool (clauseGate (C ℓ) k0)) = q := by
    intro ℓ
    have h := expectation_clauseGate_cond (C ℓ) ∅ k0 (fun _ => false)
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.sdiff_empty, h_card ℓ,
      Finset.inter_empty, clauseWeight, Finset.filter_empty, Finset.card_empty, Nat.sub_zero] at h
    exact h
  have hp_le_lam : p ≤ lam := by
    have hpt : ∀ x : Cube n, indOfBool (orClauses C k0) x ≤ ∑ ℓ : Fin N, indOfBool (clauseGate (C ℓ) k0) x := by
      intro x; unfold indOfBool orClauses
      by_cases hex : ∃ ℓ : Fin N, clauseGate (C ℓ) k0 x = true
      · rw [if_pos (decide_eq_true hex)]
        rcases hex with ⟨ℓ₀, hℓ₀⟩
        calc (1 : ℝ) = if clauseGate (C ℓ₀) k0 x = true then (1 : ℝ) else 0 := (if_pos hℓ₀).symm
          _ ≤ ∑ ℓ : Fin N, if clauseGate (C ℓ) k0 x = true then (1 : ℝ) else 0 :=
              Finset.single_le_sum (f := fun ℓ => if clauseGate (C ℓ) k0 x = true then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ ℓ₀)
      · have hdf : decide (∃ ℓ : Fin N, clauseGate (C ℓ) k0 x = true) ≠ true := by simp [hex]
        rw [if_neg hdf]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    calc p ≤ expectation (fun x => ∑ ℓ : Fin N, indOfBool (clauseGate (C ℓ) k0) x) := expectation_mono hpt
      _ = ∑ ℓ : Fin N, expectation (indOfBool (clauseGate (C ℓ) k0)) := expectation_sum _ _
      _ = lam := by
          simp_rw [hclause_prob]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hW_le_4lam : W ≤ 4 * lam := by rw [hW_4p]; nlinarith
  refine ⟨hW_le_4lam, ?_⟩
  -- Lower bound W ≥ 4 * q * exp(-3 * lam) via Harris FKG + Paley–Zygmund!
  have hq_le_p : q ≤ p := by
    let ℓ0 : Fin N := ⟨0, by omega⟩
    rw [← hclause_prob ℓ0]
    refine expectation_mono fun x => ?_
    unfold indOfBool orClauses
    by_cases h0 : clauseGate (C ℓ0) k0 x = true
    · rw [if_pos h0, if_pos (decide_eq_true ⟨ℓ0, h0⟩)]
    · rw [if_neg h0]; split_ifs <;> norm_num
  have hq_le_29 : q ≤ 29 / 32 := by
    have h1mq : (3 / 32 : ℝ) ≤ 1 - q := by
      have htail := expectation_clauseGate_cond (n := M) Finset.univ ∅ k0 (fun _ => false)
      simp only [Finset.notMem_empty, ↓reduceIte, Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin,
        Finset.inter_empty, clauseWeight, Finset.filter_empty, Finset.card_empty, Nat.sub_zero] at htail
      have h_eq : 1 - q = expectation (n := M) (fun w =>
          if (∑ r : Fin M, if w r then (1 : ℝ) else -1) < (t : ℝ) then (1 : ℝ) else 0) := by
        dsimp only [q]; rw [← htail]
        conv_lhs => arg 1; rw [← expectation_const (n := M) 1]
        rw [← expectation_sub]; congr 1; funext w
        have hSw : (∑ r : Fin M, if w r then (1 : ℝ) else -1) = 2 * (clauseWeight Finset.univ w : ℝ) - (M : ℝ) := by
          unfold clauseWeight
          have h1 : ∀ r : Fin M, (if w r then (1 : ℝ) else -1) =
              2 * (if w r = true then (1 : ℝ) else 0) - 1 := fun r => by cases w r <;> norm_num
          simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have h2kR : 2 * (k0 : ℝ) = (M : ℝ) + (t : ℝ) := by exact_mod_cast h2k0
        unfold indOfBool clauseGate
        by_cases hact : k0 ≤ clauseWeight Finset.univ w
        · have hnot : ¬ (∑ r : Fin M, if w r then (1 : ℝ) else -1) < (t : ℝ) := by
            rw [hSw]; have : (k0 : ℝ) ≤ (clauseWeight Finset.univ w : ℝ) := by exact_mod_cast hact
            linarith
          rw [if_pos (decide_eq_true hact), if_neg hnot]; ring
        · have hlt : (∑ r : Fin M, if w r then (1 : ℝ) else -1) < (t : ℝ) := by
            rw [hSw]; have : (clauseWeight Finset.univ w : ℝ) < (k0 : ℝ) := by exact_mod_cast (by omega : clauseWeight Finset.univ w < k0)
            linarith
          have hdf : decide (k0 ≤ clauseWeight Finset.univ w) ≠ true := by simp [hact]
          rw [if_neg hdf, if_pos hlt]; ring
      rw [h_eq]
      refine (rademacher_paley_zygmund (by omega : 1 ≤ M)).trans (expectation_mono fun w => ?_)
      have hneg : -(1 / 2 : ℝ) * Real.sqrt (M : ℝ) ≤ (t : ℝ) := by
        linarith [Real.sqrt_nonneg (M : ℝ), Nat.cast_nonneg (α := ℝ) t]
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (lt_of_lt_of_le h1 hneg) h2
      · norm_num
      · exact le_rfl
    linarith
  have h1mp_ge : Real.exp (-3 * lam) ≤ 1 - p := by
    have h1mp_eq : 1 - p = expectation (fun x => ∏ ℓ : Fin N, (1 - indOfBool (clauseGate (C ℓ) k0) x)) := by
      dsimp only [p]; conv_lhs => arg 1; rw [← expectation_const (n := n) 1]
      rw [← expectation_sub]; congr 1; funext x
      unfold indOfBool orClauses
      by_cases hex : ∃ ℓ : Fin N, clauseGate (C ℓ) k0 x = true
      · rw [if_pos (decide_eq_true hex), sub_self]; symm
        rcases hex with ⟨ℓ₀, hℓ₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ ℓ₀) (by rw [if_pos hℓ₀, sub_self])
      · have hdf : decide (∃ ℓ : Fin N, clauseGate (C ℓ) k0 x = true) ≠ true := by simp [hex]
        rw [if_neg hdf, sub_zero]; symm
        exact Finset.prod_eq_one fun ℓ _ => by
          have hnot : clauseGate (C ℓ) k0 x ≠ true := fun h => hex ⟨ℓ, h⟩
          rw [if_neg hnot, sub_zero]
    rw [h1mp_eq]
    have hfkg := harris_fkg_prod_decreasing (Finset.univ : Finset (Fin N))
      (fun ℓ x => 1 - indOfBool (clauseGate (C ℓ) k0) x)
      (fun ℓ _ x => by unfold indOfBool; split_ifs <;> norm_num)
      (fun ℓ _ x y hxy => by
        have hmono : clauseWeight (C ℓ) x ≤ clauseWeight (C ℓ) y := Finset.card_le_card fun j hj => by
          rw [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hxy j hj.2⟩
        dsimp only; unfold indOfBool clauseGate
        by_cases h1 : k0 ≤ clauseWeight (C ℓ) x
        · rw [if_pos (decide_eq_true h1), if_pos (decide_eq_true (h1.trans hmono))]
        · have hdf : decide (k0 ≤ clauseWeight (C ℓ) x) ≠ true := by simp [h1]
          rw [if_neg hdf]; split_ifs <;> norm_num)
    have hfac : ∀ ℓ : Fin N, expectation (fun x => 1 - indOfBool (clauseGate (C ℓ) k0) x) = 1 - q := fun ℓ => by
      rw [expectation_sub, expectation_const, hclause_prob ℓ]
    rw [Finset.prod_congr rfl fun ℓ _ => hfac ℓ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hfkg
    have hexp_le : Real.exp (-3 * lam) ≤ (1 - q) ^ N := by
      have h1 : Real.exp (-3 * q) ≤ 1 - q := exp_neg_three_le_one_sub hq_pos.le hq_le_29
      calc Real.exp (-3 * lam) = (Real.exp (-3 * q)) ^ N := by rw [← Real.exp_nat_mul]; congr 1; dsimp only [lam]; ring
        _ ≤ (1 - q) ^ N := pow_le_pow_left₀ (Real.exp_pos _).le h1 N
    exact hexp_le.trans hfkg
  have hW_ge : 4 * q * Real.exp (-3 * lam) ≤ W := by rw [hW_4p]; nlinarith
  have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) hW_ge
  have hW_le_I : W ≤ totalInfluence f := by
    have hpars1 : ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 = 1 := by
      rw [← parseval]
      have h1 : (fun x : Cube n => (f x) ^ 2) = fun _ => 1 := funext fun x => by
        dsimp only [f, pmOfBool]; cases orClauses C k0 x <;> norm_num
      rw [h1, expectation_const]
    have hW_sum : W = ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, (fourierCoeff f S) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))] at hpars1
      dsimp only [W]; linarith
    rw [hW_sum]; unfold totalInfluence
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_le_sum fun S hS => ?_
    have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1)
    nlinarith [sq_nonneg (fourierCoeff f S)]
  -- Bound η(1 - W) ≤ W ≤ I(f)
  have hη1 : (1 - W) * Real.log (1 / (1 - W)) ≤ totalInfluence f := by
    have h1W_nn : 0 ≤ 1 - W := by dsimp only [W]; linarith [sq_nonneg (fourierCoeff f ∅)]
    by_cases h1W0 : 1 - W = 0
    · rw [h1W0, zero_mul]; exact hW_pos.le.trans hW_le_I
    · have h1W_pos : 0 < 1 - W := lt_of_le_of_ne h1W_nn (Ne.symm h1W0)
      have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1W_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog h1W_pos.le
      rw [mul_sub, mul_one_div_cancel h1W_pos.ne', mul_one] at hmul
      linarith
  -- Bound η(W) = W * log(1 / W) ≤ 3 λ I(f) + 32 ∑_ℓ I_flip(h_ℓ)
  have hη2 : W * Real.log (1 / W) ≤ 3 * lam * totalInfluence f +
      32 * ∑ ℓ : Fin N, totalFlipInfl (clauseGate (C ℓ) k0) := by
    have hlogW : Real.log (1 / W) ≤ Real.log (1 / q) + 3 * lam := by
      have hinv : 1 / W ≤ (1 / q) * Real.exp (3 * lam) := by
        rw [div_le_iff₀ hW_pos]
        have h1 := mul_le_mul_of_nonneg_left hW_ge (by positivity : (0 : ℝ) ≤ (1 / q) * Real.exp (3 * lam))
        have hL : (1 / q) * Real.exp (3 * lam) * (4 * q * Real.exp (-3 * lam)) = 4 := by
          have hex : Real.exp (3 * lam) * Real.exp (-3 * lam) = 1 := by
            rw [← Real.exp_add, show 3 * lam + -3 * lam = 0 by ring, Real.exp_zero]
          calc (1 / q) * Real.exp (3 * lam) * (4 * q * Real.exp (-3 * lam))
              = 4 * (q / q) * (Real.exp (3 * lam) * Real.exp (-3 * lam)) := by ring
            _ = 4 := by rw [div_self hq_pos.ne', hex]; ring
        linarith
      calc Real.log (1 / W) ≤ Real.log ((1 / q) * Real.exp (3 * lam)) := Real.log_le_log (one_div_pos.mpr hW_pos) hinv
        _ = Real.log (1 / q) + 3 * lam := by rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    have hlogq := (lemma5_log_inv_q hM ht_le ht_par).2
    have hlogq_nn : 0 ≤ Real.log (1 / q) := Real.log_nonneg (one_le_div hq_pos |>.mpr (by linarith))
    have hlam_logq : lam * Real.log (1 / q) ≤ 8 * ∑ ℓ : Fin N, totalFlipInfl (clauseGate (C ℓ) k0) := by
      have hper : ∀ ℓ : Fin N, q * Real.log (1 / q) ≤ 8 * totalFlipInfl (clauseGate (C ℓ) k0) := fun ℓ => by
        have hfl := (lemma5_influence_floor (h_card ℓ) hM2 ht_le ht_par).2
        nlinarith
      calc lam * Real.log (1 / q) = ∑ _ℓ : Fin N, (q * Real.log (1 / q)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ ∑ ℓ : Fin N, (8 * totalFlipInfl (clauseGate (C ℓ) k0)) := Finset.sum_le_sum fun ℓ _ => hper ℓ
        _ = 8 * ∑ ℓ : Fin N, totalFlipInfl (clauseGate (C ℓ) k0) := (Finset.mul_sum _ _ _).symm
    calc W * Real.log (1 / W)
        ≤ W * (Real.log (1 / q) + 3 * lam) := mul_le_mul_of_nonneg_left hlogW hW_pos.le
      _ = W * Real.log (1 / q) + 3 * lam * W := by ring
      _ ≤ (4 * lam) * Real.log (1 / q) + 3 * lam * totalInfluence f :=
          add_le_add (mul_le_mul_of_nonneg_right hW_le_4lam hlogq_nn)
            (mul_le_mul_of_nonneg_left hW_le_I (by positivity))
      _ ≤ 32 * ∑ ℓ : Fin N, totalFlipInfl (clauseGate (C ℓ) k0) + 3 * lam * totalInfluence f := by linarith
      _ = _ := add_comm _ _
  linarith

/-- Elementary bound: `Real.log r ≤ ∑_{m = 1}^{r - 1} 1 / m` for all `r ≥ 1`. -/
private lemma log_nat_le_harmonic (r : ℕ) (hr : 1 ≤ r) :
    Real.log (r : ℝ) ≤ ∑ m ∈ Finset.Ico 1 r, (1 / (m : ℝ)) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0; simp
    · have hr1 : 1 ≤ r := by omega
      have hih := ih hr1
      have hI : Finset.Ico 1 (r + 1) = insert r (Finset.Ico 1 r) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp)]
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
      have hstep : Real.log ((r + 1 : ℕ) : ℝ) - Real.log (r : ℝ) ≤ 1 / (r : ℝ) := by
        rw [← Real.log_div (by positivity) hr_pos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((r + 1 : ℕ) : ℝ)) hr_pos)
        have h2 : ((r + 1 : ℕ) : ℝ) / (r : ℝ) - 1 = 1 / (r : ℝ) := by
          push_cast; field_simp [hr_pos.ne']; ring
        linarith
      linarith

/-- Truncated sum representation for `r(S)` (`1 ≤ r(S) ≤ N`) at any cutoff `m_B ≥ 1`:
`r ≤ 1 + ∑_{m = 1}^{m_B - 1} 1_{m < r} + N * 1_{m_B < r}`. -/
private lemma nat_le_trunc_tail_sum {r N m_B : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N) :
    (r : ℝ) ≤ 1 + (∑ m ∈ Finset.Ico 1 m_B, if m < r then (1 : ℝ) else 0) +
      (N : ℝ) * (if m_B < r then (1 : ℝ) else 0) := by
  by_cases hle : r ≤ m_B
  · rw [if_neg (not_lt.mpr hle), mul_zero, add_zero]
    have hflt : (Finset.Ico 1 m_B).filter (fun m => m < r) = Finset.Ico 1 r := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [Finset.sum_boole, hflt, Nat.card_Ico]
    have : 1 + ((r - 1 : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast (show 1 + (r - 1) = r by omega)
    linarith
  · push Not at hle
    rw [if_pos hle, mul_one]
    have hnn : 0 ≤ ∑ m ∈ Finset.Ico 1 m_B, if m < r then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hRN : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast hrN
    linarith

/-- Truncated harmonic representation for `log r(S)` (`1 ≤ r(S) ≤ N`) at any cutoff `m_C ≥ 1`:
`log r ≤ ∑_{m = 1}^{m_C - 1} (1 / m) 1_{m < r} + log N * 1_{m_C < r}`. -/
private lemma log_le_trunc_harmonic_sum {r N m_C : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N) :
    Real.log (r : ℝ) ≤ (∑ m ∈ Finset.Ico 1 m_C, if m < r then (1 / (m : ℝ)) else 0) +
      Real.log (N : ℝ) * (if m_C < r then (1 : ℝ) else 0) := by
  by_cases hle : r ≤ m_C
  · rw [if_neg (not_lt.mpr hle), mul_zero, add_zero]
    have hflt : (Finset.Ico 1 m_C).filter (fun m => m < r) = Finset.Ico 1 r := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [← Finset.sum_filter, hflt]
    exact log_nat_le_harmonic r hr1
  · push Not at hle
    rw [if_pos hle, mul_one]
    have hnn : 0 ≤ ∑ m ∈ Finset.Ico 1 m_C, if m < r then (1 / (m : ℝ)) else 0 :=
      Finset.sum_nonneg fun m _ => by split_ifs <;> positivity
    have hlog_le : Real.log (r : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast hr1) (by exact_mod_cast hrN)
    linarith

/-- **Regime 1 (`λ ≤ exp(-4 K)`), Term B:** Truncated at `m = 1`, Term B is `≤ 31000 * ∑_ℓ I_flip(h_ℓ)`. -/
private lemma termB_regime1 {n N M t d_int : ℕ}
    (C : Fin N → Finset (Fin n))
    (hM : 36 ≤ M) (hN : 2 ≤ N) (ht_le : 4 * t ≤ M) (ht_par : t % 2 = M % 2)
    (h_card : ∀ ℓ : Fin N, (C ℓ).card = M)
    (h_int : ∀ a b : Fin N, a ≠ b → (C a ∩ C b).card ≤ d_int)
    (hρ : (d_int : ℝ) / (M : ℝ) ≤
      1 / (1500000 * Real.log (N : ℝ) * (Real.log (N : ℝ) + (N : ℝ) * binomTailProb M ((M + t) / 2))))
    (hreg1 : (N : ℝ) * binomTailProb M ((M + t) / 2) ≤ Real.exp (-4 * Real.log (N : ℝ))) :
    open Classical in
    let k0 := (M + t) / 2
    let f := pmOfBool (orClauses C k0)
    let 𝒮 : Finset (Finset (Fin n)) :=
      Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅ ∧ CoveredBy C N S)
    (Real.log (N : ℝ) + 1) * ∑ S ∈ 𝒮, (clauseCoverNum C S : ℝ) * (fourierCoeff f S) ^ 2 ≤
      31000 * ∑ ℓ : Fin N, totalFlipInfl (clauseGate (C ℓ) k0) := by
  classical
  intro k0 f 𝒮
  have hM2 : 2 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set q : ℝ := binomTailProb M k0
  set lam : ℝ := (N : ℝ) * q
  set K : ℝ := Real.log (N : ℝ)
  set ρ : ℝ := (d_int : ℝ) / (M : ℝ)
  set Θ : ℝ := ((t : ℝ) + Real.sqrt (M : ℝ)) ^ 2 / (M : ℝ)
  set sumI : ℝ := ∑ ℓ : Fin N, totalFlipInfl (clauseGate (C ℓ) k0)
  have hq_pos : 0 < q := (lemma5_log_inv_q hM ht_le ht_par).1
  have hlam_pos : 0 < lam := mul_pos hN_pos hq_pos
  have hK_ge : (1 / 2 : ℝ) ≤ K :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hρ_small : ρ ≤ 1 / 375000 :=
    hρ.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  have h8d_le_M : 8 * d_int ≤ M := by
    have h1 : (d_int : ℝ) ≤ (M : ℝ) / 375000 := by
      have := (div_le_iff₀ hM_pos).mp hρ_small; linarith
    exact_mod_cast (show (8 * d_int : ℝ) ≤ (M : ℝ) by linarith)
  have hlogq_ge : 5 * K ≤ Real.log (1 / q) := by
    have h1 : Real.log lam ≤ -4 * K := by
      calc Real.log lam ≤ Real.log (Real.exp (-4 * K)) := Real.log_le_log hlam_pos hreg1
        _ = -4 * K := Real.log_exp _
    dsimp only [lam] at h1
    rw [Real.log_mul hN_pos.ne' hq_pos.ne'] at h1
    rw [Real.log_div one_ne_zero hq_pos.ne', Real.log_one, zero_sub]
    linarith
  have hlam_le_16 : lam ≤ 1 / 16 := by
    have hK_log2 : Real.log 2 ≤ K := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    calc lam ≤ Real.exp (-4 * K) := hreg1
      _ ≤ Real.exp (-4 * Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = ((2 : ℝ) ^ 4)⁻¹ := by
          rw [show -4 * Real.log 2 = -((4 : ℕ) * Real.log 2) by push_cast; ring,
              Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
      _ = 1 / 16 := by norm_num
  have h192_exp : Real.exp (192 * Θ * ρ) ≤ 2 * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q)) := by
    have hΘ_bd := lemma5_theta_le_log_inv_q hM2 ht_le ht_par
    have hρ_nn : 0 ≤ ρ := div_nonneg (Nat.cast_nonneg _) hM_pos.le
    have h1 : 192 * Θ * ρ ≤ 192 * (4 * Real.log (1 / q) + 2) * (1 / 375000) := by
      have h2 : 192 * Θ ≤ 192 * (4 * Real.log (1 / q) + 2) := by dsimp only [Θ]; linarith
      calc 192 * Θ * ρ ≤ 192 * (4 * Real.log (1 / q) + 2) * ρ := mul_le_mul_of_nonneg_right h2 hρ_nn
        _ ≤ 192 * (4 * Real.log (1 / q) + 2) * (1 / 375000) :=
            mul_le_mul_of_nonneg_left hρ_small (by linarith)
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2 : 192 * Θ * ρ ≤ Real.log 2 + (1 / 4 : ℝ) * Real.log (1 / q) := by linarith
    calc Real.exp (192 * Θ * ρ)
        ≤ Real.exp (Real.log 2 + (1 / 4 : ℝ) * Real.log (1 / q)) := Real.exp_le_exp.mpr h2
      _ = 2 * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q)) := by rw [Real.exp_add, Real.exp_log (by norm_num)]
  have hsumI_nn : 0 ≤ sumI := Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun i _ =>
    expectation_nonneg fun _ => by split_ifs <;> norm_num
  have hKlam_le_sumI : (K + 1) * lam ≤ 5 * sumI := by
    have hlogq := (lemma5_log_inv_q hM ht_le ht_par).2
    have hlam_logq : lam * Real.log (1 / q) ≤ 8 * sumI := by
      have hper : ∀ ℓ : Fin N, q * Real.log (1 / q) ≤ 8 * totalFlipInfl (clauseGate (C ℓ) k0) := fun ℓ => by
        have hfl := (lemma5_influence_floor (h_card ℓ) hM2 ht_le ht_par).2
        nlinarith
      calc lam * Real.log (1 / q) = ∑ _ℓ : Fin N, (q * Real.log (1 / q)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp only [lam]; ring
        _ ≤ ∑ ℓ : Fin N, (8 * totalFlipInfl (clauseGate (C ℓ) k0)) := Finset.sum_le_sum fun ℓ _ => hper ℓ
        _ = 8 * sumI := (Finset.mul_sum _ _ _).symm
    have hK1 : K + 1 ≤ 3 * K := by linarith
    have h1 : (K + 1) * lam ≤ (3 / 5 : ℝ) * (lam * Real.log (1 / q)) := by nlinarith
    linarith
  have hNlam_le1 : (N : ℝ) * lam * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q)) ≤ 1 := by
    have hlog : Real.log ((N : ℝ) * lam * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q))) ≤ 0 := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
          Real.log_mul hN_pos.ne' hlam_pos.ne']
      dsimp only [lam]
      rw [Real.log_mul hN_pos.ne' hq_pos.ne', Real.log_div one_ne_zero hq_pos.ne', Real.log_one, zero_sub]
      have hq5 : 5 * K ≤ -Real.log q := by
        have := hlogq_ge; rwa [Real.log_div one_ne_zero hq_pos.ne', Real.log_one, zero_sub] at this
      linarith
    have hpos : 0 < (N : ℝ) * lam * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q)) := by positivity
    exact (Real.log_nonpos_iff hpos.le).mp hlog
  have hsum_r : ∑ S ∈ 𝒮, (clauseCoverNum C S : ℝ) * (fourierCoeff f S) ^ 2 ≤
      (1 - (fourierCoeff f ∅) ^ 2) + (N : ℝ) * ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C 1 S), (fourierCoeff f S) ^ 2 := by
    have hpt : ∀ S ∈ 𝒮, (clauseCoverNum C S : ℝ) * (fourierCoeff f S) ^ 2 ≤
        (fourierCoeff f S) ^ 2 + (N : ℝ) * (if 1 < clauseCoverNum C S then (fourierCoeff f S) ^ 2 else 0) := by
      intro S hS
      have hmem := (Finset.mem_filter.mp hS).2
      have htr := nat_le_trunc_tail_sum (m_B := 1) (clauseCoverNum_pos hmem.1 hmem.2) (clauseCoverNum_spec hmem.2).2.1
      simp only [Finset.Ico_self, Finset.sum_empty, add_zero] at htr
      have hmul := mul_le_mul_of_nonneg_right htr (sq_nonneg (fourierCoeff f S))
      split_ifs at hmul ⊢ <;> linarith
    calc ∑ S ∈ 𝒮, (clauseCoverNum C S : ℝ) * (fourierCoeff f S) ^ 2
        ≤ ∑ S ∈ 𝒮, (fourierCoeff f S) ^ 2 +
            (N : ℝ) * ∑ S ∈ 𝒮, (if 1 < clauseCoverNum C S then (fourierCoeff f S) ^ 2 else 0) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum hpt
      _ ≤ (1 - (fourierCoeff f ∅) ^ 2) +
            (N : ℝ) * ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C 1 S), (fourierCoeff f S) ^ 2 := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hN_pos.le)
          · have hpars1 : ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 = 1 := by
              rw [← parseval]
              have h1 : (fun x : Cube n => (f x) ^ 2) = fun _ => 1 := funext fun x => by
                dsimp only [f, pmOfBool]; cases orClauses C k0 x <;> norm_num
              rw [h1, expectation_const]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))] at hpars1
            have hsub : 𝒮 ⊆ (Finset.univ : Finset (Finset (Fin n))).erase ∅ := fun S hS =>
              Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hS).2.1, Finset.mem_univ _⟩
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun S => (fourierCoeff f S) ^ 2) hsub fun _ _ _ => sq_nonneg _
            linarith
          · rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun _ _ _ => sq_nonneg _
            rw [Finset.mem_filter] at hS ⊢
            exact ⟨Finset.mem_univ _, ((clauseCoverNum_spec (Finset.mem_filter.mp hS.1).2.2).2.2 1).mp hS.2⟩
  have hW_le := (or_variance_boundary_bound C hM hN ht_le ht_par h_card).1
  have htail1 : ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C 1 S), (fourierCoeff f S) ^ 2 ≤
      6144 * lam ^ 2 * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q)) := by
    have hL1 := lemma1_func_bonferroni_tail C k0 1
    have hper_s : ∀ s ∈ Finset.Icc 2 4,
        (4 : ℝ) ^ s * expectation (fun x => (Nat.choose (activeCount C k0 x) s : ℝ)) ≤
        512 * lam ^ 2 * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q)) := by
      intro s hs
      have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
      have hs4 : s ≤ 4 := (Finset.mem_Icc.mp hs).2
      have hsd : 2 * s * d_int ≤ M := by
        have : 2 * s * d_int ≤ 8 * d_int := Nat.mul_le_mul_right d_int (by omega)
        omega
      have hL4 := lemma4_unweighted_moment C hM2 ht_le ht_par h_card h_int (by omega) hsd
      dsimp only at hL4
      have h16s : 16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * Θ * ρ ≤ 192 * Θ * ρ := by
        have h1 : 16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) ≤ 192 := by
          have : s * (s - 1) ≤ 12 := by interval_cases s <;> norm_num
          have hR : (s : ℝ) * ((s - 1 : ℕ) : ℝ) ≤ 12 := by exact_mod_cast this
          linarith
        have hΘρ : 0 ≤ Θ * ρ := by positivity
        calc 16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * Θ * ρ
            = (16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ)) * (Θ * ρ) := by ring
          _ ≤ 192 * (Θ * ρ) := mul_le_mul_of_nonneg_right h1 hΘρ
          _ = 192 * Θ * ρ := by ring
      have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial s : ℝ) := by exact_mod_cast Nat.factorial_pos s
      have hpow_le : (16 * lam) ^ s ≤ 256 * lam ^ 2 := by
        have h16lam : 16 * lam ≤ 1 := by linarith
        calc (16 * lam) ^ s = (16 * lam) ^ 2 * (16 * lam) ^ (s - 2) := by
              rw [← pow_add]; congr 1; omega
          _ ≤ (16 * lam) ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) h16lam) (by positivity)
          _ = 256 * lam ^ 2 := by ring
      calc (4 : ℝ) ^ s * expectation (fun x => (Nat.choose (activeCount C k0 x) s : ℝ))
          ≤ (4 : ℝ) ^ s * (((4 * lam) ^ s / (Nat.factorial s : ℝ)) *
              Real.exp (16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * Θ * ρ)) :=
            mul_le_mul_of_nonneg_left hL4 (by positivity)
        _ = ((16 * lam) ^ s / (Nat.factorial s : ℝ)) *
              Real.exp (16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * Θ * ρ) := by
            have h16 : (4 : ℝ) ^ s * (4 * lam) ^ s = (16 * lam) ^ s := by rw [← mul_pow]; congr 1; ring
            rw [← h16]; ring
        _ ≤ (256 * lam ^ 2) * (2 * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q))) :=
            mul_le_mul ((div_le_self (by positivity) hfac_ge1).trans hpow_le)
              ((Real.exp_le_exp.mpr h16s).trans h192_exp) (Real.exp_pos _).le (by positivity)
        _ = 512 * lam ^ 2 * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q)) := by ring
    calc ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C 1 S), (fourierCoeff f S) ^ 2
        ≤ 4 * ∑ s ∈ Finset.Icc 2 4, (4 : ℝ) ^ s * expectation (fun x => (Nat.choose (activeCount C k0 x) s : ℝ)) := by
          simpa using hL1
      _ ≤ 4 * ∑ _s ∈ Finset.Icc 2 4, (512 * lam ^ 2 * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_s) (by norm_num)
      _ = 6144 * lam ^ 2 * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; norm_num; ring
  have htailN : (N : ℝ) * ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C 1 S), (fourierCoeff f S) ^ 2 ≤ 6144 * lam := by
    calc (N : ℝ) * ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C 1 S), (fourierCoeff f S) ^ 2
        ≤ (N : ℝ) * (6144 * lam ^ 2 * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q))) :=
          mul_le_mul_of_nonneg_left htail1 hN_pos.le
      _ = 6144 * lam * ((N : ℝ) * lam * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q))) := by ring
      _ ≤ 6144 * lam * 1 := mul_le_mul_of_nonneg_left hNlam_le1 (by positivity)
      _ = 6144 * lam := mul_one _
  calc (K + 1) * ∑ S ∈ 𝒮, (clauseCoverNum C S : ℝ) * (fourierCoeff f S) ^ 2
      ≤ (K + 1) * (4 * lam + 6144 * lam) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = 6148 * ((K + 1) * lam) := by ring
    _ ≤ 6148 * (5 * sumI) := mul_le_mul_of_nonneg_left hKlam_le_sumI (by norm_num)
    _ ≤ 31000 * sumI := by linarith

/-- **Regime 1 (`λ ≤ exp(-4 K)`), Term C:** Truncated at `m = 1`, Term C is `≤ 5000 * ∑_ℓ I_flip(h_ℓ)`. -/
private lemma termC_regime1 {n N M t d_int : ℕ}
    (C : Fin N → Finset (Fin n))
    (hM : 36 ≤ M) (hN : 2 ≤ N) (ht_le : 4 * t ≤ M) (ht_par : t % 2 = M % 2)
    (h_card : ∀ ℓ : Fin N, (C ℓ).card = M)
    (h_int : ∀ a b : Fin N, a ≠ b → (C a ∩ C b).card ≤ d_int)
    (hρ : (d_int : ℝ) / (M : ℝ) ≤
      1 / (1500000 * Real.log (N : ℝ) * (Real.log (N : ℝ) + (N : ℝ) * binomTailProb M ((M + t) / 2))))
    (hreg1 : (N : ℝ) * binomTailProb M ((M + t) / 2) ≤ Real.exp (-4 * Real.log (N : ℝ))) :
    open Classical in
    let k0 := (M + t) / 2
    let f := pmOfBool (orClauses C k0)
    let 𝒮 : Finset (Finset (Fin n)) :=
      Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅ ∧ CoveredBy C N S)
    ∑ S ∈ 𝒮, (S.card : ℝ) * (fourierCoeff f S) ^ 2 * Real.log (clauseCoverNum C S : ℝ) ≤
      5000 * ∑ ℓ : Fin N, totalFlipInfl (clauseGate (C ℓ) k0) := by
  classical
  intro k0 f 𝒮
  have hM2 : 2 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set q : ℝ := binomTailProb M k0
  set lam : ℝ := (N : ℝ) * q
  set K : ℝ := Real.log (N : ℝ)
  set ρ : ℝ := (d_int : ℝ) / (M : ℝ)
  set Θ : ℝ := ((t : ℝ) + Real.sqrt (M : ℝ)) ^ 2 / (M : ℝ)
  set u : ℝ := 4 * ((t : ℝ) + Real.sqrt (M : ℝ)) / (M : ℝ)
  set sumI : ℝ := ∑ ℓ : Fin N, totalFlipInfl (clauseGate (C ℓ) k0)
  have hq_pos : 0 < q := (lemma5_log_inv_q hM ht_le ht_par).1
  have hlam_pos : 0 < lam := mul_pos hN_pos hq_pos
  have hK_ge : (1 / 2 : ℝ) ≤ K :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hρ_small : ρ ≤ 1 / 375000 :=
    hρ.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  have h8d_le_M : 8 * d_int ≤ M := by
    have h1 : (d_int : ℝ) ≤ (M : ℝ) / 375000 := by
      have := (div_le_iff₀ hM_pos).mp hρ_small; linarith
    exact_mod_cast (show (8 * d_int : ℝ) ≤ (M : ℝ) by linarith)
  have hlogq_ge : 5 * K ≤ Real.log (1 / q) := by
    have h1 : Real.log lam ≤ -4 * K := by
      calc Real.log lam ≤ Real.log (Real.exp (-4 * K)) := Real.log_le_log hlam_pos hreg1
        _ = -4 * K := Real.log_exp _
    dsimp only [lam] at h1
    rw [Real.log_mul hN_pos.ne' hq_pos.ne'] at h1
    rw [Real.log_div one_ne_zero hq_pos.ne', Real.log_one, zero_sub]
    linarith
  have hlam_le_16 : lam ≤ 1 / 16 := by
    have hK_log2 : Real.log 2 ≤ K := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    calc lam ≤ Real.exp (-4 * K) := hreg1
      _ ≤ Real.exp (-4 * Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = ((2 : ℝ) ^ 4)⁻¹ := by
          rw [show -4 * Real.log 2 = -((4 : ℕ) * Real.log 2) by push_cast; ring,
              Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
      _ = 1 / 16 := by norm_num
  have h192_exp : Real.exp (192 * Θ * ρ) ≤ 2 * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q)) := by
    have hΘ_bd := lemma5_theta_le_log_inv_q hM2 ht_le ht_par
    have hρ_nn : 0 ≤ ρ := div_nonneg (Nat.cast_nonneg _) hM_pos.le
    have h1 : 192 * Θ * ρ ≤ 192 * (4 * Real.log (1 / q) + 2) * (1 / 375000) := by
      have h2 : 192 * Θ ≤ 192 * (4 * Real.log (1 / q) + 2) := by dsimp only [Θ]; linarith
      calc 192 * Θ * ρ ≤ 192 * (4 * Real.log (1 / q) + 2) * ρ := mul_le_mul_of_nonneg_right h2 hρ_nn
        _ ≤ 192 * (4 * Real.log (1 / q) + 2) * (1 / 375000) :=
            mul_le_mul_of_nonneg_left hρ_small (by linarith)
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2 : 192 * Θ * ρ ≤ Real.log 2 + (1 / 4 : ℝ) * Real.log (1 / q) := by linarith
    calc Real.exp (192 * Θ * ρ)
        ≤ Real.exp (Real.log 2 + (1 / 4 : ℝ) * Real.log (1 / q)) := Real.exp_le_exp.mpr h2
      _ = 2 * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q)) := by rw [Real.exp_add, Real.exp_log (by norm_num)]
  have hsumI_nn : 0 ≤ sumI := Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun i _ =>
    expectation_nonneg fun _ => by split_ifs <;> norm_num
  have hNlam_le1 : (N : ℝ) * lam * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q)) ≤ 1 := by
    have hlog : Real.log ((N : ℝ) * lam * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q))) ≤ 0 := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
          Real.log_mul hN_pos.ne' hlam_pos.ne']
      dsimp only [lam]
      rw [Real.log_mul hN_pos.ne' hq_pos.ne', Real.log_div one_ne_zero hq_pos.ne', Real.log_one, zero_sub]
      have hq5 : 5 * K ≤ -Real.log q := by
        have := hlogq_ge; rwa [Real.log_div one_ne_zero hq_pos.ne', Real.log_one, zero_sub] at this
      linarith
    have hpos : 0 < (N : ℝ) * lam * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q)) := by positivity
    exact (Real.log_nonpos_iff hpos.le).mp hlog
  have hKlam_q_le1 : K * lam * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q)) ≤ 1 := by
    have hK_le_N : K ≤ (N : ℝ) := (Real.log_le_sub_one_of_pos hN_pos).trans (by linarith)
    calc K * lam * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q))
        ≤ (N : ℝ) * lam * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_le_N hlam_pos.le) (Real.exp_pos _).le
      _ ≤ 1 := hNlam_le1
  have hsum_log : ∑ S ∈ 𝒮, (S.card : ℝ) * (fourierCoeff f S) ^ 2 * Real.log (clauseCoverNum C S : ℝ) ≤
      K * ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C 1 S), (S.card : ℝ) * (fourierCoeff f S) ^ 2 := by
    have hpt : ∀ S ∈ 𝒮, (S.card : ℝ) * (fourierCoeff f S) ^ 2 * Real.log (clauseCoverNum C S : ℝ) ≤
        K * (if 1 < clauseCoverNum C S then (S.card : ℝ) * (fourierCoeff f S) ^ 2 else 0) := by
      intro S hS
      have hmem := (Finset.mem_filter.mp hS).2
      have htr := log_le_trunc_harmonic_sum (m_C := 1) (clauseCoverNum_pos hmem.1 hmem.2) (clauseCoverNum_spec hmem.2).2.1
      simp only [Finset.Ico_self, Finset.sum_empty, zero_add] at htr
      have hmul := mul_le_mul_of_nonneg_left htr (mul_nonneg (Nat.cast_nonneg S.card) (sq_nonneg (fourierCoeff f S)))
      split_ifs at hmul ⊢ <;> linarith
    calc ∑ S ∈ 𝒮, (S.card : ℝ) * (fourierCoeff f S) ^ 2 * Real.log (clauseCoverNum C S : ℝ)
        ≤ K * ∑ S ∈ 𝒮, (if 1 < clauseCoverNum C S then (S.card : ℝ) * (fourierCoeff f S) ^ 2 else 0) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
      _ ≤ K * ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C 1 S), (S.card : ℝ) * (fourierCoeff f S) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun _ _ _ => by positivity
          rw [Finset.mem_filter] at hS ⊢
          exact ⟨Finset.mem_univ _, ((clauseCoverNum_spec (Finset.mem_filter.mp hS.1).2.2).2.2 1).mp hS.2⟩
  have hu_le : u ≤ 5 / 3 := by
    dsimp only [u]
    have hsqrtM : (6 : ℝ) ≤ Real.sqrt (M : ℝ) := by
      have : (6 : ℝ) ^ 2 ≤ (M : ℝ) := by norm_num; exact_mod_cast hM
      calc (6 : ℝ) = Real.sqrt ((6 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt this
    have htM4 : 4 * (t : ℝ) ≤ (M : ℝ) := by exact_mod_cast ht_le
    have h4s : 4 * Real.sqrt (M : ℝ) / (M : ℝ) ≤ 2 / 3 := by
      rw [div_le_iff₀ hM_pos]; nlinarith [Real.sq_sqrt hM_pos.le]
    have h4t : 4 * (t : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr htM4
    have heq : 4 * ((t : ℝ) + Real.sqrt (M : ℝ)) / (M : ℝ) =
        4 * (t : ℝ) / (M : ℝ) + 4 * Real.sqrt (M : ℝ) / (M : ℝ) := by ring
    linarith
  have hexpu_lt6 : Real.exp u ≤ 6 := by
    have he1 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
    have h53 : Real.exp (5 / 3 : ℝ) ≤ 6 := by
      have h3 : (Real.exp (5 / 3 : ℝ)) ^ 3 ≤ 6 ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
        have he5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [he5]
        have hpow : (Real.exp 1) ^ 5 ≤ (2.8 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 5
        linarith [show (2.8 : ℝ) ^ 5 ≤ 6 ^ 3 by norm_num]
      have hnn : 0 ≤ Real.exp (5 / 3 : ℝ) := (Real.exp_pos _).le
      nlinarith [sq_nonneg (Real.exp (5 / 3 : ℝ))]
    exact (Real.exp_le_exp.mpr hu_le).trans h53
  have htail2 :
      ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C 1 S), (S.card : ℝ) * (fourierCoeff f S) ^ 2 ≤
      4608 * lam * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q)) * sumI := by
    have hL1 := lemma1_deriv_bonferroni_tail C k0 1 le_rfl
    have hper_ℓi : ∀ ℓ : Fin N, ∀ i ∈ C ℓ,
        ∑ s ∈ Finset.Icc 1 2, (4 : ℝ) ^ s * expectation (fun x =>
          clauseDeriv (C ℓ) k0 i x * (Nat.choose (activeCountExcept C k0 ℓ (Function.update x i true)) s : ℝ)) ≤
        2304 * lam * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q)) * coordFlipInfl (clauseGate (C ℓ) k0) i := by
      intro ℓ i hi
      have hI_nn : 0 ≤ coordFlipInfl (clauseGate (C ℓ) k0) i :=
        expectation_nonneg fun _ => by split_ifs <;> norm_num
      have hper_s : ∀ s ∈ Finset.Icc 1 2,
          (4 : ℝ) ^ s * expectation (fun x =>
            clauseDeriv (C ℓ) k0 i x * (Nat.choose (activeCountExcept C k0 ℓ (Function.update x i true)) s : ℝ)) ≤
          1152 * lam * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q)) * coordFlipInfl (clauseGate (C ℓ) k0) i := by
        intro s hs
        have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
        have hs2 : s ≤ 2 := (Finset.mem_Icc.mp hs).2
        have hsd : 2 * s * d_int ≤ M := by
          have : 2 * s * d_int ≤ 8 * d_int := Nat.mul_le_mul_right d_int (by omega)
          omega
        have hL4 := lemma4_deriv_moment C hM2 ht_le ht_par h_card h_int hs1 hsd ℓ hi
        dsimp only at hL4
        have h104 : (4 * (s : ℝ) + 24 * (s : ℝ) ^ 2) * Θ * ρ ≤ 192 * Θ * ρ := by
          have h1 : 4 * (s : ℝ) + 24 * (s : ℝ) ^ 2 ≤ 192 := by
            have : s ≤ 2 := hs2
            interval_cases s <;> norm_num
          have hΘρ : 0 ≤ Θ * ρ := by positivity
          calc (4 * (s : ℝ) + 24 * (s : ℝ) ^ 2) * Θ * ρ
              = (4 * (s : ℝ) + 24 * (s : ℝ) ^ 2) * (Θ * ρ) := by ring
            _ ≤ 192 * (Θ * ρ) := mul_le_mul_of_nonneg_right h1 hΘρ
            _ = 192 * Θ * ρ := by ring
        have hpow_le : (16 * Real.exp u * lam) ^ s ≤ 576 * lam := by
          have h1 : 16 * Real.exp u * lam ≤ 96 * lam := by nlinarith
          have h2 : (96 * lam) ^ s ≤ 576 * lam := by
            interval_cases s
            · simp; linarith
            · nlinarith
          exact (pow_le_pow_left₀ (by positivity) h1 s).trans h2
        have hfac1 : (1 : ℝ) ≤ (Nat.factorial s : ℝ) := by exact_mod_cast Nat.factorial_pos s
        calc (4 : ℝ) ^ s * expectation (fun x =>
              clauseDeriv (C ℓ) k0 i x * (Nat.choose (activeCountExcept C k0 ℓ (Function.update x i true)) s : ℝ))
            ≤ (4 : ℝ) ^ s * (coordFlipInfl (clauseGate (C ℓ) k0) i *
                ((4 * Real.exp u * lam) ^ s / (Nat.factorial s : ℝ)) *
                Real.exp ((4 * (s : ℝ) + 24 * (s : ℝ) ^ 2) * Θ * ρ)) :=
              mul_le_mul_of_nonneg_left hL4 (by positivity)
          _ = coordFlipInfl (clauseGate (C ℓ) k0) i *
                ((16 * Real.exp u * lam) ^ s / (Nat.factorial s : ℝ)) *
                Real.exp ((4 * (s : ℝ) + 24 * (s : ℝ) ^ 2) * Θ * ρ) := by
              have h16 : (4 : ℝ) ^ s * (4 * Real.exp u * lam) ^ s = (16 * Real.exp u * lam) ^ s := by
                rw [← mul_pow]; congr 1; ring
              rw [← h16]; ring
          _ ≤ coordFlipInfl (clauseGate (C ℓ) k0) i * (576 * lam) *
                (2 * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left ((div_le_self (by positivity) hfac1).trans hpow_le) hI_nn)
                ((Real.exp_le_exp.mpr h104).trans h192_exp) (Real.exp_pos _).le (by positivity)
          _ = 1152 * lam * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q)) * coordFlipInfl (clauseGate (C ℓ) k0) i := by ring
      calc ∑ s ∈ Finset.Icc 1 2, (4 : ℝ) ^ s * expectation (fun x =>
            clauseDeriv (C ℓ) k0 i x * (Nat.choose (activeCountExcept C k0 ℓ (Function.update x i true)) s : ℝ))
          ≤ ∑ _s ∈ Finset.Icc 1 2, (1152 * lam * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q)) *
              coordFlipInfl (clauseGate (C ℓ) k0) i) := Finset.sum_le_sum hper_s
        _ = 2304 * lam * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q)) * coordFlipInfl (clauseGate (C ℓ) k0) i := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; norm_num; ring
    have hsum_I : ∑ ℓ : Fin N, ∑ i ∈ C ℓ, coordFlipInfl (clauseGate (C ℓ) k0) i = sumI := by
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      unfold totalFlipInfl
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      unfold coordFlipInfl expectation
      have h0 : ∀ x : Cube n, (if clauseGate (C ℓ) k0 x ≠ clauseGate (C ℓ) k0 (flipCoord x i) then (1 : ℝ) else 0) = 0 := by
        intro x; apply if_neg; rw [not_not]
        have hcw : clauseWeight (C ℓ) x = clauseWeight (C ℓ) (flipCoord x i) := by
          unfold clauseWeight; congr 1; ext j; simp only [Finset.mem_filter]
          have hne : j ∈ C ℓ → j ≠ i := fun hj h => hi (h ▸ hj)
          exact ⟨fun ⟨hj, hx⟩ => ⟨hj, by simpa [flipCoord, Function.update_of_ne (hne hj)] using hx⟩,
                 fun ⟨hj, hx⟩ => ⟨hj, by simpa [flipCoord, Function.update_of_ne (hne hj)] using hx⟩⟩
        unfold clauseGate; rw [hcw]
      rw [Finset.sum_eq_zero (fun x _ => h0 x), mul_zero]
    calc ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C 1 S), (S.card : ℝ) * (fourierCoeff f S) ^ 2
        ≤ 2 * ∑ ℓ : Fin N, ∑ i ∈ C ℓ, ∑ s ∈ Finset.Icc 1 2, (4 : ℝ) ^ s * expectation (fun x =>
            clauseDeriv (C ℓ) k0 i x * (Nat.choose (activeCountExcept C k0 ℓ (Function.update x i true)) s : ℝ)) := by
          simpa using hL1
      _ ≤ 2 * ∑ ℓ : Fin N, ∑ i ∈ C ℓ,
            (2304 * lam * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q)) * coordFlipInfl (clauseGate (C ℓ) k0) i) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun i hi => hper_ℓi ℓ i hi) (by norm_num)
      _ = 4608 * lam * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q)) * sumI := by
          simp_rw [← Finset.mul_sum]; rw [hsum_I]; ring
  calc ∑ S ∈ 𝒮, (S.card : ℝ) * (fourierCoeff f S) ^ 2 * Real.log (clauseCoverNum C S : ℝ)
      ≤ K * (4608 * lam * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q)) * sumI) :=
        hsum_log.trans (mul_le_mul_of_nonneg_left htail2 (by linarith))
    _ = 4608 * (K * lam * Real.exp ((1 / 4 : ℝ) * Real.log (1 / q))) * sumI := by ring
    _ ≤ 4608 * 1 * sumI := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKlam_q_le1 (by norm_num)) hsumI_nn
    _ ≤ 5000 * sumI := by linarith

/-- Factorial bound `x^s / s! ≤ (e * x / s)^s` for `s ≥ 1`, `x ≥ 0`. -/
private lemma pow_div_factorial_le {x : ℝ} {s : ℕ} (hx : 0 ≤ x) (hs : 1 ≤ s) :
    x ^ s / (Nat.factorial s : ℝ) ≤ (Real.exp 1 * x / (s : ℝ)) ^ s := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hss : (s : ℝ) ^ s / (Nat.factorial s : ℝ) ≤ (Real.exp 1) ^ s := by
    rw [← Real.exp_nat_mul, mul_one]
    exact (Finset.single_le_sum (f := fun k => (s : ℝ) ^ k / (Nat.factorial k : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self s))).trans
      (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) s) (s + 1))
  have hinv : ((Nat.factorial s : ℝ))⁻¹ ≤ (Real.exp 1 / (s : ℝ)) ^ s := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    rwa [div_eq_mul_inv, mul_comm] at hss
  calc x ^ s / (Nat.factorial s : ℝ) = x ^ s * ((Nat.factorial s : ℝ))⁻¹ := div_eq_mul_inv _ _
    _ ≤ x ^ s * (Real.exp 1 / (s : ℝ)) ^ s := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (Real.exp 1 * x / (s : ℝ)) ^ s := by rw [← mul_pow]; congr 1; ring

/-- Geometric tail sum `∑_{s ∈ Icc a b} (1/2)^s ≤ 2 * (1/2)^a`. -/
private lemma geom_half_Icc_sum_le (a b : ℕ) :
    ∑ s ∈ Finset.Icc a b, ((1 / 2 : ℝ)) ^ s ≤ 2 * ((1 / 2 : ℝ)) ^ a := by
  by_cases hab : a ≤ b
  · have hreidx : ∑ s ∈ Finset.Icc a b, ((1 / 2 : ℝ)) ^ s =
        ((1 / 2 : ℝ)) ^ a * ∑ j ∈ Finset.range (b - a + 1), ((1 / 2 : ℝ)) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun s _ => s - a) ?_ ?_ ?_ ?_
      · intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
      · intro s₁ hs₁ s₂ hs₂ h; rw [Finset.mem_Icc] at hs₁ hs₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨a + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro s hs; rw [Finset.mem_Icc] at hs; rw [← pow_add, show a + (s - a) = s by omega]
    rw [hreidx]
    have hsum_le2 : ∑ j ∈ Finset.range (b - a + 1), ((1 / 2 : ℝ)) ^ j ≤ 2 := by
      have h := geom_sum_mul ((1 / 2 : ℝ)) (b - a + 1)
      linarith [show (0 : ℝ) ≤ ((1 / 2 : ℝ)) ^ (b - a + 1) by positivity]
    have := mul_le_mul_of_nonneg_left hsum_le2 (by positivity : (0 : ℝ) ≤ ((1 / 2 : ℝ)) ^ a)
    linarith
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty]; positivity

/-- Per-level unweighted tail bound for Regime 2, Term B (`m ∈ [1, m_B]`). -/
private lemma termB_regime2_tail_m {n N M t d_int m : ℕ}
    (C : Fin N → Finset (Fin n))
    (hM : 36 ≤ M) (hN : 2 ≤ N) (ht_le : 4 * t ≤ M) (ht_par : t % 2 = M % 2)
    (h_card : ∀ ℓ : Fin N, (C ℓ).card = M)
    (h_int : ∀ a b : Fin N, a ≠ b → (C a ∩ C b).card ≤ d_int)
    (hρ : (d_int : ℝ) / (M : ℝ) ≤
      1 / (1500000 * Real.log (N : ℝ) * (Real.log (N : ℝ) + (N : ℝ) * binomTailProb M ((M + t) / 2))))
    (hreg2_lo : Real.exp (-4 * Real.log (N : ℝ)) < (N : ℝ) * binomTailProb M ((M + t) / 2))
    (hmmB : m ≤ Nat.ceil (max (10 * Real.log (N : ℝ)) (32 * Real.exp 2 * ((N : ℝ) * binomTailProb M ((M + t) / 2))))) :
    open Classical in
    let k0 := (M + t) / 2
    let f := pmOfBool (orClauses C k0)
    let lam := (N : ℝ) * binomTailProb M k0
    ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C m S), (fourierCoeff f S) ^ 2 ≤
      4 * ∑ s ∈ Finset.Icc (m + 1) (2 * m + 2), (16 * Real.exp 1 * lam) ^ s / (Nat.factorial s : ℝ) := by
  classical
  intro k0 f lam
  have hM2 : 2 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set q : ℝ := binomTailProb M k0
  set K : ℝ := Real.log (N : ℝ)
  set ρ : ℝ := (d_int : ℝ) / (M : ℝ)
  set Θ : ℝ := ((t : ℝ) + Real.sqrt (M : ℝ)) ^ 2 / (M : ℝ)
  set m_B : ℕ := Nat.ceil (max (10 * K) (32 * Real.exp 2 * lam))
  have hq_pos : 0 < q := (lemma5_log_inv_q hM ht_le ht_par).1
  have hlam_pos : 0 < lam := mul_pos hN_pos hq_pos
  have hK_ge_69 : (0.693 : ℝ) ≤ K :=
    (by linarith [Real.log_two_gt_d9] : (0.693 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hK_pos : 0 < K := by linarith
  have hΘ_le_23K : Θ ≤ 23 * K := by
    have hlogq_lt : Real.log (1 / q) < 5 * K := by
      have h1 : -4 * K < Real.log lam := by
        calc -4 * K = Real.log (Real.exp (-4 * K)) := (Real.log_exp _).symm
          _ < Real.log lam := Real.log_lt_log (Real.exp_pos _) hreg2_lo
      dsimp only [lam] at h1
      rw [Real.log_mul hN_pos.ne' hq_pos.ne'] at h1
      rw [Real.log_div one_ne_zero hq_pos.ne', Real.log_one, zero_sub]
      linarith
    have hΘ_bd := lemma5_theta_le_log_inv_q hM2 ht_le ht_par
    dsimp only [Θ] at *; linarith
  have hexp2_lt8 : Real.exp 2 < 8 := by
    have he1 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  have hmB_le : (m_B : ℝ) ≤ 256 * (K + lam) := by
    have hceil := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ max (10 * K) (32 * Real.exp 2 * lam) by positivity)
    have hmax : max (10 * K) (32 * Real.exp 2 * lam) ≤ 10 * K + 256 * lam :=
      max_le (by linarith) (by nlinarith)
    linarith
  have hL1 := lemma1_func_bonferroni_tail C k0 m
  refine hL1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs => ?_) (by norm_num))
  have hs1 : 1 ≤ s := by have := (Finset.mem_Icc.mp hs).1; omega
  have hs_hi : (s : ℝ) ≤ 600 * (K + lam) := by
    have h1 : (s : ℝ) ≤ 2 * (m_B : ℝ) + 2 := by exact_mod_cast (by have := (Finset.mem_Icc.mp hs).2; omega : s ≤ 2 * m_B + 2)
    linarith
  have hsd : 2 * s * d_int ≤ M := by
    have hden : 0 < 1500000 * K * (K + lam) := by positivity
    have h1 : 2 * (s : ℝ) * ρ ≤ 1 := by
      have h2 : 2 * (s : ℝ) * (1 / (1500000 * K * (K + lam))) ≤ 1 := by
        rw [mul_one_div, div_le_one hden]; nlinarith
      exact (mul_le_mul_of_nonneg_left hρ (by positivity)).trans h2
    have h2 : (2 * s * d_int : ℝ) ≤ (M : ℝ) := by
      dsimp only [ρ] at h1
      have := mul_le_mul_of_nonneg_right h1 hM_pos.le
      have hL : 2 * (s : ℝ) * ((d_int : ℝ) / (M : ℝ)) * (M : ℝ) = (2 * s * d_int : ℝ) := by
        rw [mul_assoc, div_mul_cancel₀ _ hM_pos.ne']
      linarith
    exact_mod_cast h2
  have hL4 := lemma4_unweighted_moment C hM2 ht_le ht_par h_card h_int hs1 hsd
  dsimp only at hL4
  have hexp_s : 16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * Θ * ρ ≤ (s : ℝ) := by
    have h16 : 16 * ((s - 1 : ℕ) : ℝ) * Θ * ρ ≤ 1 := by
      have hs1_le : ((s - 1 : ℕ) : ℝ) ≤ 600 * (K + lam) :=
        (show ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) by exact_mod_cast Nat.sub_le s 1).trans hs_hi
      have hρ_nn : 0 ≤ ρ := div_nonneg (Nat.cast_nonneg _) hM_pos.le
      have hden : 0 < 1500000 * K * (K + lam) := by positivity
      calc 16 * ((s - 1 : ℕ) : ℝ) * Θ * ρ
          ≤ 16 * (600 * (K + lam)) * (23 * K) * ρ := by
            have hA : 16 * ((s - 1 : ℕ) : ℝ) * Θ ≤ 16 * (600 * (K + lam)) * (23 * K) := by
              have hΘ_nn : 0 ≤ Θ := by positivity
              nlinarith
            exact mul_le_mul_of_nonneg_right hA hρ_nn
        _ ≤ 16 * (600 * (K + lam)) * (23 * K) * (1 / (1500000 * K * (K + lam))) :=
            mul_le_mul_of_nonneg_left hρ (by positivity)
        _ ≤ 1 := by rw [mul_one_div, div_le_one hden]; nlinarith
    have := mul_le_mul_of_nonneg_left h16 (Nat.cast_nonneg (α := ℝ) s)
    linarith
  calc (4 : ℝ) ^ s * expectation (fun x => (Nat.choose (activeCount C k0 x) s : ℝ))
      ≤ (4 : ℝ) ^ s * (((4 * lam) ^ s / (Nat.factorial s : ℝ)) *
          Real.exp (16 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * Θ * ρ)) :=
        mul_le_mul_of_nonneg_left hL4 (by positivity)
    _ ≤ (4 : ℝ) ^ s * (((4 * lam) ^ s / (Nat.factorial s : ℝ)) * Real.exp (s : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_s) (by positivity)) (by positivity)
    _ = (16 * Real.exp 1 * lam) ^ s / (Nat.factorial s : ℝ) := by
        have he : Real.exp (s : ℝ) = (Real.exp 1) ^ s := by rw [← Real.exp_nat_mul, mul_one]
        have h16 : (4 : ℝ) ^ s * (4 * lam) ^ s * (Real.exp 1) ^ s = (16 * Real.exp 1 * lam) ^ s := by
          rw [← mul_pow, ← mul_pow]; congr 1; ring
        rw [he, ← h16]; ring

/-- **Regime 2 (`exp(-4 K) < λ ≤ Λ₀`), Term B:** Bounded-cutoff Term B estimate. -/
private lemma termB_regime2 {n N M t d_int : ℕ} {Λ₀ : ℝ}
    (C : Fin N → Finset (Fin n))
    (hM : 36 ≤ M) (hN : 2 ≤ N) (ht_le : 4 * t ≤ M) (ht_par : t % 2 = M % 2)
    (h_card : ∀ ℓ : Fin N, (C ℓ).card = M)
    (h_int : ∀ a b : Fin N, a ≠ b → (C a ∩ C b).card ≤ d_int)
    (hρ : (d_int : ℝ) / (M : ℝ) ≤
      1 / (1500000 * Real.log (N : ℝ) * (Real.log (N : ℝ) + (N : ℝ) * binomTailProb M ((M + t) / 2))))
    (hreg2_lo : Real.exp (-4 * Real.log (N : ℝ)) < (N : ℝ) * binomTailProb M ((M + t) / 2))
    (hreg2_hi : (N : ℝ) * binomTailProb M ((M + t) / 2) ≤ Λ₀) :
    open Classical in
    let k0 := (M + t) / 2
    let f := pmOfBool (orClauses C k0)
    let 𝒮 : Finset (Finset (Fin n)) :=
      Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅ ∧ CoveredBy C N S)
    (Real.log (N : ℝ) + 1) * ∑ S ∈ 𝒮, (clauseCoverNum C S : ℝ) * (fourierCoeff f S) ^ 2 ≤
      (Λ₀ + 9) * (8 + 64 * Real.exp 1 * Real.exp (16 * Real.exp 1 * Λ₀)) *
        ∑ ℓ : Fin N, totalFlipInfl (clauseGate (C ℓ) k0) := by
  classical
  intro k0 f 𝒮
  have hM2 : 2 ≤ M := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set q : ℝ := binomTailProb M k0
  set lam : ℝ := (N : ℝ) * q
  set K : ℝ := Real.log (N : ℝ)
  set sumI : ℝ := ∑ ℓ : Fin N, totalFlipInfl (clauseGate (C ℓ) k0)
  have hq_pos : 0 < q := (lemma5_log_inv_q hM ht_le ht_par).1
  have hlam_pos : 0 < lam := mul_pos hN_pos hq_pos
  have hK_ge_69 : (0.693 : ℝ) ≤ K :=
    (by linarith [Real.log_two_gt_d9] : (0.693 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hK_pos : 0 < K := by linarith
  have hlam_le_sumI : lam ≤ sumI := by
    have hsqrtM : (6 : ℝ) ≤ Real.sqrt (M : ℝ) := by
      have : (6 : ℝ) ^ 2 ≤ (M : ℝ) := by norm_num; exact_mod_cast hM
      calc (6 : ℝ) = Real.sqrt ((6 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt this
    have hper : ∀ ℓ : Fin N, q ≤ totalFlipInfl (clauseGate (C ℓ) k0) := fun ℓ => by
      have hfl := (lemma5_influence_floor (h_card ℓ) hM2 ht_le ht_par).2
      nlinarith [Nat.cast_nonneg (α := ℝ) t]
    calc lam = ∑ _ℓ : Fin N, q := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ ℓ : Fin N, totalFlipInfl (clauseGate (C ℓ) k0) := Finset.sum_le_sum fun ℓ _ => hper ℓ
  have hKlam_le : (K + 1) * lam ≤ (Λ₀ + 9) * sumI := by
    have hlogq := (lemma5_log_inv_q hM ht_le ht_par).2
    have hlam_logq : lam * Real.log (1 / q) ≤ 8 * sumI := by
      have hper : ∀ ℓ : Fin N, q * Real.log (1 / q) ≤ 8 * totalFlipInfl (clauseGate (C ℓ) k0) := fun ℓ => by
        have hfl := (lemma5_influence_floor (h_card ℓ) hM2 ht_le ht_par).2
        nlinarith
      calc lam * Real.log (1 / q) = ∑ _ℓ : Fin N, (q * Real.log (1 / q)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp only [lam]; ring
        _ ≤ ∑ ℓ : Fin N, (8 * totalFlipInfl (clauseGate (C ℓ) k0)) := Finset.sum_le_sum fun ℓ _ => hper ℓ
        _ = 8 * sumI := (Finset.mul_sum _ _ _).symm
    have hK_eq : K = Real.log lam + Real.log (1 / q) := by
      dsimp only [lam, K]
      rw [Real.log_mul hN_pos.ne' hq_pos.ne', Real.log_div one_ne_zero hq_pos.ne', Real.log_one, zero_sub]; ring
    have hloglam : Real.log lam ≤ lam - 1 := Real.log_le_sub_one_of_pos hlam_pos
    have h1 : (K + 1) * lam ≤ lam * lam + lam * Real.log (1 / q) := by
      rw [hK_eq]; nlinarith
    have h2 : lam * lam ≤ Λ₀ * sumI := by nlinarith
    linarith
  set m_B : ℕ := Nat.ceil (max (10 * K) (32 * Real.exp 2 * lam))
  have hmB_ge_10K : 10 * K ≤ (m_B : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hmB_ge_lam : 32 * Real.exp 2 * lam ≤ (m_B : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
  have hmB_pos : 1 ≤ m_B := by
    have : (1 : ℝ) ≤ (m_B : ℝ) := by linarith
    exact_mod_cast this
  have htail_m : ∀ m : ℕ, 1 ≤ m → m ≤ m_B →
      ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C m S), (fourierCoeff f S) ^ 2 ≤
      4 * ∑ s ∈ Finset.Icc (m + 1) (2 * m + 2), (16 * Real.exp 1 * lam) ^ s / (Nat.factorial s : ℝ) := fun m _ hmmB =>
    termB_regime2_tail_m C hM hN ht_le ht_par h_card h_int hρ hreg2_lo hmmB
  have hbulk : ∑ m ∈ Finset.Ico 1 m_B,
      ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C m S), (fourierCoeff f S) ^ 2 ≤
      64 * Real.exp 1 * lam * Real.exp (16 * Real.exp 1 * lam) := by
    have h1 : ∑ m ∈ Finset.Ico 1 m_B,
        ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C m S), (fourierCoeff f S) ^ 2 ≤
        4 * ∑ m ∈ Finset.Ico 1 m_B, ∑ s ∈ Finset.Icc (m + 1) (2 * m + 2),
          (16 * Real.exp 1 * lam) ^ s / (Nat.factorial s : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => htail_m m (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2.le
    have hswap : ∑ m ∈ Finset.Ico 1 m_B, ∑ s ∈ Finset.Icc (m + 1) (2 * m + 2),
        (16 * Real.exp 1 * lam) ^ s / (Nat.factorial s : ℝ) ≤
        ∑ s ∈ Finset.Icc 1 (2 * m_B), (s : ℝ) * ((16 * Real.exp 1 * lam) ^ s / (Nat.factorial s : ℝ)) := by
      have hpad : ∀ m ∈ Finset.Ico 1 m_B,
          ∑ s ∈ Finset.Icc (m + 1) (2 * m + 2), (16 * Real.exp 1 * lam) ^ s / (Nat.factorial s : ℝ) ≤
          ∑ s ∈ Finset.Icc 1 (2 * m_B), if m < s then (16 * Real.exp 1 * lam) ^ s / (Nat.factorial s : ℝ) else 0 := by
        intro m hm
        have hsub : Finset.Icc (m + 1) (2 * m + 2) ⊆ (Finset.Icc 1 (2 * m_B)).filter (fun s => m < s) := fun s hs => by
          rw [Finset.mem_Icc] at hs; rw [Finset.mem_Ico] at hm
          rw [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      calc ∑ m ∈ Finset.Ico 1 m_B, ∑ s ∈ Finset.Icc (m + 1) (2 * m + 2),
            (16 * Real.exp 1 * lam) ^ s / (Nat.factorial s : ℝ)
          ≤ ∑ m ∈ Finset.Ico 1 m_B, ∑ s ∈ Finset.Icc 1 (2 * m_B),
              if m < s then (16 * Real.exp 1 * lam) ^ s / (Nat.factorial s : ℝ) else 0 := Finset.sum_le_sum hpad
        _ = ∑ s ∈ Finset.Icc 1 (2 * m_B), ∑ m ∈ Finset.Ico 1 m_B,
              if m < s then (16 * Real.exp 1 * lam) ^ s / (Nat.factorial s : ℝ) else 0 := Finset.sum_comm
        _ ≤ ∑ s ∈ Finset.Icc 1 (2 * m_B), (s : ℝ) * ((16 * Real.exp 1 * lam) ^ s / (Nat.factorial s : ℝ)) := by
            refine Finset.sum_le_sum fun s _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle : ((Finset.Ico 1 m_B).filter (fun m => m < s)).card ≤ s := by
              have hsub : (Finset.Ico 1 m_B).filter (fun m => m < s) ⊆ Finset.range s := fun m hm =>
                Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
              exact (Finset.card_le_card hsub).trans (by simp)
            exact_mod_cast hle
    have hexp_ser : ∑ s ∈ Finset.Icc 1 (2 * m_B),
        (s : ℝ) * ((16 * Real.exp 1 * lam) ^ s / (Nat.factorial s : ℝ)) ≤
        (16 * Real.exp 1 * lam) * Real.exp (16 * Real.exp 1 * lam) := by
      set x := 16 * Real.exp 1 * lam
      have hshift : ∑ s ∈ Finset.Icc 1 (2 * m_B), (s : ℝ) * (x ^ s / (Nat.factorial s : ℝ)) =
          x * ∑ k ∈ Finset.range (2 * m_B), x ^ k / (Nat.factorial k : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun s _ => s - 1) ?_ ?_ ?_ ?_
        · intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
        · intro s₁ hs₁ s₂ hs₂ h; rw [Finset.mem_Icc] at hs₁ hs₂; omega
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro s hs; rw [Finset.mem_Icc] at hs
          have hs1 : s = (s - 1) + 1 := by omega
          have hfac : (Nat.factorial s : ℝ) = (s : ℝ) * (Nat.factorial (s - 1) : ℝ) := by
            have hnat : Nat.factorial s = s * Nat.factorial (s - 1) := by
              conv_lhs => rw [hs1, Nat.factorial_succ]
              rw [← hs1]
            exact_mod_cast hnat
          have hpow : x ^ s = x * x ^ (s - 1) := by conv_lhs => rw [hs1, pow_succ']
          have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
          rw [hfac, hpow]; field_simp [hs_ne]
      rw [hshift]
      exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) (2 * m_B)) (by positivity)
    have hcomb := h1.trans (mul_le_mul_of_nonneg_left (hswap.trans hexp_ser) (by norm_num))
    linarith
  have htail_cut : (N : ℝ) * ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C m_B S), (fourierCoeff f S) ^ 2 ≤ 4 * lam := by
    have ht := htail_m m_B hmB_pos le_rfl
    have hterm : ∀ s ∈ Finset.Icc (m_B + 1) (2 * m_B + 2),
        (16 * Real.exp 1 * lam) ^ s / (Nat.factorial s : ℝ) ≤ ((1 / 2 : ℝ)) ^ s := by
      intro s hs
      have hs1 : 1 ≤ s := by have := (Finset.mem_Icc.mp hs).1; omega
      have hsmB : (m_B : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hs).1; omega : m_B ≤ s)
      refine (pow_div_factorial_le (by positivity) hs1).trans (pow_le_pow_left₀ (by positivity) ?_ s)
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
      rw [div_le_iff₀ hs_pos]
      have he2 : Real.exp 1 * (16 * Real.exp 1 * lam) = 16 * Real.exp 2 * lam := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; ring
      linarith
    have hsum_le : ∑ s ∈ Finset.Icc (m_B + 1) (2 * m_B + 2),
        (16 * Real.exp 1 * lam) ^ s / (Nat.factorial s : ℝ) ≤ ((1 / 2 : ℝ)) ^ m_B := by
      calc _ ≤ ∑ s ∈ Finset.Icc (m_B + 1) (2 * m_B + 2), ((1 / 2 : ℝ)) ^ s := Finset.sum_le_sum hterm
        _ ≤ 2 * ((1 / 2 : ℝ)) ^ (m_B + 1) := geom_half_Icc_sum_le (m_B + 1) (2 * m_B + 2)
        _ = ((1 / 2 : ℝ)) ^ m_B := by rw [pow_succ]; ring
    have hN_half : (N : ℝ) * ((1 / 2 : ℝ)) ^ m_B ≤ lam := by
      have h1 : (N : ℝ) * ((1 / 2 : ℝ)) ^ m_B = Real.exp (K - (m_B : ℝ) * Real.log 2) := by
        rw [Real.exp_sub, Real.exp_log hN_pos, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
            one_div, inv_pow, div_eq_mul_inv]
      rw [h1]
      have hlog2 : (0.693 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hexp : K - (m_B : ℝ) * Real.log 2 ≤ -4 * K := by nlinarith
      exact (Real.exp_le_exp.mpr hexp).trans hreg2_lo.le
    calc (N : ℝ) * ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C m_B S), (fourierCoeff f S) ^ 2
        ≤ (N : ℝ) * (4 * ((1 / 2 : ℝ)) ^ m_B) := mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hsum_le (by norm_num))) hN_pos.le
      _ = 4 * ((N : ℝ) * ((1 / 2 : ℝ)) ^ m_B) := by ring
      _ ≤ 4 * lam := mul_le_mul_of_nonneg_left hN_half (by norm_num)
  have hsum_r : ∑ S ∈ 𝒮, (clauseCoverNum C S : ℝ) * (fourierCoeff f S) ^ 2 ≤
      (1 - (fourierCoeff f ∅) ^ 2) +
      (∑ m ∈ Finset.Ico 1 m_B, ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C m S), (fourierCoeff f S) ^ 2) +
      (N : ℝ) * ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C m_B S), (fourierCoeff f S) ^ 2 := by
    have hpt : ∀ S ∈ 𝒮, (clauseCoverNum C S : ℝ) * (fourierCoeff f S) ^ 2 ≤
        (fourierCoeff f S) ^ 2 +
        (∑ m ∈ Finset.Ico 1 m_B, if m < clauseCoverNum C S then (fourierCoeff f S) ^ 2 else 0) +
        (N : ℝ) * (if m_B < clauseCoverNum C S then (fourierCoeff f S) ^ 2 else 0) := by
      intro S hS
      have hmem := (Finset.mem_filter.mp hS).2
      have htr := nat_le_trunc_tail_sum (m_B := m_B) (clauseCoverNum_pos hmem.1 hmem.2) (clauseCoverNum_spec hmem.2).2.1
      have hmul := mul_le_mul_of_nonneg_right htr (sq_nonneg (fourierCoeff f S))
      have h1 : (∑ m ∈ Finset.Ico 1 m_B, if m < clauseCoverNum C S then (1 : ℝ) else 0) * (fourierCoeff f S) ^ 2 =
          ∑ m ∈ Finset.Ico 1 m_B, if m < clauseCoverNum C S then (fourierCoeff f S) ^ 2 else 0 := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      have h2 : (N : ℝ) * (if m_B < clauseCoverNum C S then (1 : ℝ) else 0) * (fourierCoeff f S) ^ 2 =
          (N : ℝ) * (if m_B < clauseCoverNum C S then (fourierCoeff f S) ^ 2 else 0) := by split_ifs <;> ring
      linarith
    calc ∑ S ∈ 𝒮, (clauseCoverNum C S : ℝ) * (fourierCoeff f S) ^ 2
        ≤ ∑ S ∈ 𝒮, (fourierCoeff f S) ^ 2 +
          (∑ m ∈ Finset.Ico 1 m_B, ∑ S ∈ 𝒮, if m < clauseCoverNum C S then (fourierCoeff f S) ^ 2 else 0) +
          (N : ℝ) * ∑ S ∈ 𝒮, if m_B < clauseCoverNum C S then (fourierCoeff f S) ^ 2 else 0 := by
          rw [Finset.sum_comm (s := Finset.Ico 1 m_B), Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum hpt
      _ ≤ _ := by
          refine add_le_add (add_le_add ?_ (Finset.sum_le_sum fun m _ => ?_)) (mul_le_mul_of_nonneg_left ?_ hN_pos.le)
          · have hpars1 : ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 = 1 := by
              rw [← parseval]
              have h1 : (fun x : Cube n => (f x) ^ 2) = fun _ => 1 := funext fun x => by
                dsimp only [f, pmOfBool]; cases orClauses C k0 x <;> norm_num
              rw [h1, expectation_const]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))] at hpars1
            have hsub : 𝒮 ⊆ (Finset.univ : Finset (Finset (Fin n))).erase ∅ := fun S hS =>
              Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hS).2.1, Finset.mem_univ _⟩
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun S => (fourierCoeff f S) ^ 2) hsub fun _ _ _ => sq_nonneg _
            linarith
          · rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun _ _ _ => sq_nonneg _
            rw [Finset.mem_filter] at hS ⊢
            exact ⟨Finset.mem_univ _, ((clauseCoverNum_spec (Finset.mem_filter.mp hS.1).2.2).2.2 m).mp hS.2⟩
          · rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun _ _ _ => sq_nonneg _
            rw [Finset.mem_filter] at hS ⊢
            exact ⟨Finset.mem_univ _, ((clauseCoverNum_spec (Finset.mem_filter.mp hS.1).2.2).2.2 m_B).mp hS.2⟩
  have hW_le := (or_variance_boundary_bound C hM hN ht_le ht_par h_card).1
  have hexp_mono : Real.exp (16 * Real.exp 1 * lam) ≤ Real.exp (16 * Real.exp 1 * Λ₀) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.exp_pos 1])
  have h64_mono : 64 * Real.exp 1 * lam * Real.exp (16 * Real.exp 1 * lam) ≤
      64 * Real.exp 1 * lam * Real.exp (16 * Real.exp 1 * Λ₀) :=
    mul_le_mul_of_nonneg_left hexp_mono (by positivity)
  calc (K + 1) * ∑ S ∈ 𝒮, (clauseCoverNum C S : ℝ) * (fourierCoeff f S) ^ 2
      ≤ (K + 1) * (4 * lam + 64 * Real.exp 1 * lam * Real.exp (16 * Real.exp 1 * lam) + 4 * lam) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ ≤ (K + 1) * (lam * (8 + 64 * Real.exp 1 * Real.exp (16 * Real.exp 1 * Λ₀))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = ((K + 1) * lam) * (8 + 64 * Real.exp 1 * Real.exp (16 * Real.exp 1 * Λ₀)) := by ring
    _ ≤ ((Λ₀ + 9) * sumI) * (8 + 64 * Real.exp 1 * Real.exp (16 * Real.exp 1 * Λ₀)) :=
        mul_le_mul_of_nonneg_right hKlam_le (by positivity)
    _ = (Λ₀ + 9) * (8 + 64 * Real.exp 1 * Real.exp (16 * Real.exp 1 * Λ₀)) * sumI := by ring

/-- Per-level derivative tail bound for Regime 2, Term C (`m ∈ [1, m_C]`). -/
private lemma termC_regime2_tail_m {n N M t d_int m : ℕ}
    (C : Fin N → Finset (Fin n))
    (hM : 36 ≤ M) (hN : 2 ≤ N) (ht_le : 4 * t ≤ M) (ht_par : t % 2 = M % 2)
    (h_card : ∀ ℓ : Fin N, (C ℓ).card = M)
    (h_int : ∀ a b : Fin N, a ≠ b → (C a ∩ C b).card ≤ d_int)
    (hρ : (d_int : ℝ) / (M : ℝ) ≤
      1 / (1500000 * Real.log (N : ℝ) * (Real.log (N : ℝ) + (N : ℝ) * binomTailProb M ((M + t) / 2))))
    (hreg2_lo : Real.exp (-4 * Real.log (N : ℝ)) < (N : ℝ) * binomTailProb M ((M + t) / 2))
    (hm1 : 1 ≤ m)
    (hmmC : m ≤ Nat.ceil (max (4 * Real.log (N : ℝ)) (1253 * ((N : ℝ) * binomTailProb M ((M + t) / 2))))) :
    open Classical in
    let k0 := (M + t) / 2
    let f := pmOfBool (orClauses C k0)
    let lam := (N : ℝ) * binomTailProb M k0
    ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C m S), (S.card : ℝ) * (fourierCoeff f S) ^ 2 ≤
      2 * (m : ℝ) * (∑ s ∈ Finset.Icc m (2 * m), ((230.4 : ℝ) * lam) ^ s / (Nat.factorial s : ℝ)) *
        ∑ ℓ : Fin N, totalFlipInfl (clauseGate (C ℓ) k0) := by
  classical
  intro k0 f lam
  have hM2 : 2 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set q : ℝ := binomTailProb M k0
  set K : ℝ := Real.log (N : ℝ)
  set ρ : ℝ := (d_int : ℝ) / (M : ℝ)
  set Θ : ℝ := ((t : ℝ) + Real.sqrt (M : ℝ)) ^ 2 / (M : ℝ)
  set u : ℝ := 4 * ((t : ℝ) + Real.sqrt (M : ℝ)) / (M : ℝ)
  set sumI : ℝ := ∑ ℓ : Fin N, totalFlipInfl (clauseGate (C ℓ) k0)
  set A0 : ℝ := 230.4
  set m_C : ℕ := Nat.ceil (max (4 * K) (1253 * lam))
  have hq_pos : 0 < q := (lemma5_log_inv_q hM ht_le ht_par).1
  have hlam_pos : 0 < lam := mul_pos hN_pos hq_pos
  have hK_ge_69 : (0.693 : ℝ) ≤ K :=
    (by linarith [Real.log_two_gt_d9] : (0.693 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hK_pos : 0 < K := by linarith
  have hΘ_le_23K : Θ ≤ 23 * K := by
    have hlogq_lt : Real.log (1 / q) < 5 * K := by
      have h1 : -4 * K < Real.log lam := by
        calc -4 * K = Real.log (Real.exp (-4 * K)) := (Real.log_exp _).symm
          _ < Real.log lam := Real.log_lt_log (Real.exp_pos _) hreg2_lo
      dsimp only [lam] at h1
      rw [Real.log_mul hN_pos.ne' hq_pos.ne'] at h1
      rw [Real.log_div one_ne_zero hq_pos.ne', Real.log_one, zero_sub]
      linarith
    have hΘ_bd := lemma5_theta_le_log_inv_q hM2 ht_le ht_par
    dsimp only [Θ] at *; linarith
  have hu_le : u ≤ 5 / 3 := by
    dsimp only [u]
    have hsqrtM : (6 : ℝ) ≤ Real.sqrt (M : ℝ) := by
      have : (6 : ℝ) ^ 2 ≤ (M : ℝ) := by norm_num; exact_mod_cast hM
      calc (6 : ℝ) = Real.sqrt ((6 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt this
    have htM4 : 4 * (t : ℝ) ≤ (M : ℝ) := by exact_mod_cast ht_le
    have h4s : 4 * Real.sqrt (M : ℝ) / (M : ℝ) ≤ 2 / 3 := by
      rw [div_le_iff₀ hM_pos]; nlinarith [Real.sq_sqrt hM_pos.le]
    have h4t : 4 * (t : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr htM4
    have heq : 4 * ((t : ℝ) + Real.sqrt (M : ℝ)) / (M : ℝ) =
        4 * (t : ℝ) / (M : ℝ) + 4 * Real.sqrt (M : ℝ) / (M : ℝ) := by ring
    linarith
  have hexp83 : Real.exp (8 / 3 : ℝ) ≤ 14.4 := by
    have he1 : Real.exp 1 < 2.7183 := by linarith [Real.exp_one_lt_d9]
    have hcube : (Real.exp (8 / 3 : ℝ)) ^ 3 ≤ (14.4 : ℝ) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
      have he8 : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      rw [he8]
      have hpow : (Real.exp 1) ^ 8 ≤ (2.7183 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 8
      linarith [show (2.7183 : ℝ) ^ 8 ≤ (14.4 : ℝ) ^ 3 by norm_num]
    have hnn : 0 ≤ Real.exp (8 / 3 : ℝ) := (Real.exp_pos _).le
    nlinarith [sq_nonneg (Real.exp (8 / 3 : ℝ))]
  have hA0_le : 16 * Real.exp (u + 1) ≤ A0 := by
    have h1 : Real.exp (u + 1) ≤ Real.exp (8 / 3 : ℝ) := Real.exp_le_exp.mpr (by linarith)
    dsimp only [A0]; linarith
  have hmC_le : (m_C : ℝ) ≤ 1253 * (K + lam) := by
    have hceil := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ max (4 * K) (1253 * lam) by positivity)
    have hmax : max (4 * K) (1253 * lam) ≤ 4 * K + 1253 * lam := max_le (by linarith) (by linarith)
    linarith
  have hsum_I : ∑ ℓ : Fin N, ∑ i ∈ C ℓ, coordFlipInfl (clauseGate (C ℓ) k0) i = sumI := by
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    unfold totalFlipInfl
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    unfold coordFlipInfl expectation
    have h0 : ∀ x : Cube n, (if clauseGate (C ℓ) k0 x ≠ clauseGate (C ℓ) k0 (flipCoord x i) then (1 : ℝ) else 0) = 0 := by
      intro x; apply if_neg; rw [not_not]
      have hcw : clauseWeight (C ℓ) x = clauseWeight (C ℓ) (flipCoord x i) := by
        unfold clauseWeight; congr 1; ext j; simp only [Finset.mem_filter]
        have hne : j ∈ C ℓ → j ≠ i := fun hj h => hi (h ▸ hj)
        exact ⟨fun ⟨hj, hx⟩ => ⟨hj, by simpa [flipCoord, Function.update_of_ne (hne hj)] using hx⟩,
               fun ⟨hj, hx⟩ => ⟨hj, by simpa [flipCoord, Function.update_of_ne (hne hj)] using hx⟩⟩
      unfold clauseGate; rw [hcw]
    rw [Finset.sum_eq_zero (fun x _ => h0 x), mul_zero]
  have hL1 := lemma1_deriv_bonferroni_tail C k0 m hm1
  have hper_ℓi : ∀ ℓ : Fin N, ∀ i ∈ C ℓ,
      ∑ s ∈ Finset.Icc m (2 * m), (4 : ℝ) ^ s * expectation (fun x =>
        clauseDeriv (C ℓ) k0 i x * (Nat.choose (activeCountExcept C k0 ℓ (Function.update x i true)) s : ℝ)) ≤
      coordFlipInfl (clauseGate (C ℓ) k0) i *
        ∑ s ∈ Finset.Icc m (2 * m), (A0 * lam) ^ s / (Nat.factorial s : ℝ) := by
    intro ℓ i hi
    have hI_nn : 0 ≤ coordFlipInfl (clauseGate (C ℓ) k0) i :=
      expectation_nonneg fun _ => by split_ifs <;> norm_num
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    have hs1 : 1 ≤ s := by have := (Finset.mem_Icc.mp hs).1; omega
    have hs_hi : (s : ℝ) ≤ 2 * (m_C : ℝ) := by
      exact_mod_cast (by have := (Finset.mem_Icc.mp hs).2; omega : s ≤ 2 * m_C)
    have hsd : 2 * s * d_int ≤ M := by
      have hden : 0 < 1500000 * K * (K + lam) := by positivity
      have h1 : 2 * (s : ℝ) * ρ ≤ 1 := by
        have h2 : 2 * (s : ℝ) * (1 / (1500000 * K * (K + lam))) ≤ 1 := by
          rw [mul_one_div, div_le_one hden]; nlinarith
        exact (mul_le_mul_of_nonneg_left hρ (by positivity)).trans h2
      have h2 : (2 * s * d_int : ℝ) ≤ (M : ℝ) := by
        dsimp only [ρ] at h1
        have := mul_le_mul_of_nonneg_right h1 hM_pos.le
        have hL : 2 * (s : ℝ) * ((d_int : ℝ) / (M : ℝ)) * (M : ℝ) = (2 * s * d_int : ℝ) := by
          rw [mul_assoc, div_mul_cancel₀ _ hM_pos.ne']
        linarith
      exact_mod_cast h2
    have hL4 := lemma4_deriv_moment C hM2 ht_le ht_par h_card h_int hs1 hsd ℓ hi
    dsimp only at hL4
    have hexp_s : (4 * (s : ℝ) + 24 * (s : ℝ) ^ 2) * Θ * ρ ≤ (s : ℝ) := by
      have h48 : (4 + 24 * (s : ℝ)) * Θ * ρ ≤ 1 := by
        have h1 : 4 + 24 * (s : ℝ) ≤ 60152 * (K + lam) := by linarith
        have hρ_nn : 0 ≤ ρ := div_nonneg (Nat.cast_nonneg _) hM_pos.le
        have hden : 0 < 1500000 * K * (K + lam) := by positivity
        have hA : (4 + 24 * (s : ℝ)) * Θ ≤ 60152 * (K + lam) * (23 * K) := by
          have hΘ_nn : 0 ≤ Θ := by positivity
          nlinarith
        calc (4 + 24 * (s : ℝ)) * Θ * ρ
            ≤ 60152 * (K + lam) * (23 * K) * ρ := mul_le_mul_of_nonneg_right hA hρ_nn
          _ ≤ 60152 * (K + lam) * (23 * K) * (1 / (1500000 * K * (K + lam))) :=
              mul_le_mul_of_nonneg_left hρ (by positivity)
          _ ≤ 1 := by rw [mul_one_div, div_le_one hden]; nlinarith
      have := mul_le_mul_of_nonneg_left h48 (Nat.cast_nonneg (α := ℝ) s)
      linarith
    have hbase_le : 16 * Real.exp u * Real.exp 1 * lam ≤ A0 * lam := by
      have h1 : 16 * Real.exp u * Real.exp 1 = 16 * Real.exp (u + 1) := by rw [Real.exp_add]; ring
      rw [h1]; exact mul_le_mul_of_nonneg_right hA0_le hlam_pos.le
    calc (4 : ℝ) ^ s * expectation (fun x =>
          clauseDeriv (C ℓ) k0 i x * (Nat.choose (activeCountExcept C k0 ℓ (Function.update x i true)) s : ℝ))
        ≤ (4 : ℝ) ^ s * (coordFlipInfl (clauseGate (C ℓ) k0) i *
            ((4 * Real.exp u * lam) ^ s / (Nat.factorial s : ℝ)) *
            Real.exp ((4 * (s : ℝ) + 24 * (s : ℝ) ^ 2) * Θ * ρ)) :=
          mul_le_mul_of_nonneg_left hL4 (by positivity)
      _ ≤ (4 : ℝ) ^ s * (coordFlipInfl (clauseGate (C ℓ) k0) i *
            ((4 * Real.exp u * lam) ^ s / (Nat.factorial s : ℝ)) * Real.exp (s : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_s) (by positivity)) (by positivity)
      _ = coordFlipInfl (clauseGate (C ℓ) k0) i *
            ((16 * Real.exp u * Real.exp 1 * lam) ^ s / (Nat.factorial s : ℝ)) := by
          have he : Real.exp (s : ℝ) = (Real.exp 1) ^ s := by rw [← Real.exp_nat_mul, mul_one]
          have h16 : (4 : ℝ) ^ s * (4 * Real.exp u * lam) ^ s * (Real.exp 1) ^ s =
              (16 * Real.exp u * Real.exp 1 * lam) ^ s := by rw [← mul_pow, ← mul_pow]; congr 1; ring
          rw [he, ← h16]; ring
      _ ≤ coordFlipInfl (clauseGate (C ℓ) k0) i * ((A0 * lam) ^ s / (Nat.factorial s : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase_le s) (by positivity)) hI_nn
  calc ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C m S), (S.card : ℝ) * (fourierCoeff f S) ^ 2
      ≤ 2 * (m : ℝ) * ∑ ℓ : Fin N, ∑ i ∈ C ℓ,
          (coordFlipInfl (clauseGate (C ℓ) k0) i *
            ∑ s ∈ Finset.Icc m (2 * m), (A0 * lam) ^ s / (Nat.factorial s : ℝ)) :=
        hL1.trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun i hi => hper_ℓi ℓ i hi) (by positivity))
    _ = 2 * (m : ℝ) * (∑ s ∈ Finset.Icc m (2 * m), (A0 * lam) ^ s / (Nat.factorial s : ℝ)) * sumI := by
        simp_rw [← Finset.sum_mul]; rw [hsum_I]; ring

/-- **Regime 2 (`exp(-4 K) < λ ≤ Λ₀`), Term C:** Bounded-cutoff Term C estimate. -/
private lemma termC_regime2 {n N M t d_int : ℕ} {Λ₀ : ℝ}
    (C : Fin N → Finset (Fin n))
    (hM : 36 ≤ M) (hN : 2 ≤ N) (ht_le : 4 * t ≤ M) (ht_par : t % 2 = M % 2)
    (h_card : ∀ ℓ : Fin N, (C ℓ).card = M)
    (h_int : ∀ a b : Fin N, a ≠ b → (C a ∩ C b).card ≤ d_int)
    (hρ : (d_int : ℝ) / (M : ℝ) ≤
      1 / (1500000 * Real.log (N : ℝ) * (Real.log (N : ℝ) + (N : ℝ) * binomTailProb M ((M + t) / 2))))
    (hreg2_lo : Real.exp (-4 * Real.log (N : ℝ)) < (N : ℝ) * binomTailProb M ((M + t) / 2))
    (hreg2_hi : (N : ℝ) * binomTailProb M ((M + t) / 2) ≤ Λ₀) :
    open Classical in
    let k0 := (M + t) / 2
    let f := pmOfBool (orClauses C k0)
    let 𝒮 : Finset (Finset (Fin n)) :=
      Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅ ∧ CoveredBy C N S)
    ∑ S ∈ 𝒮, (S.card : ℝ) * (fourierCoeff f S) ^ 2 * Real.log (clauseCoverNum C S : ℝ) ≤
      (462 * Λ₀ * Real.exp (231 * Λ₀) + 12) *
        ∑ ℓ : Fin N, totalFlipInfl (clauseGate (C ℓ) k0) := by
  classical
  intro k0 f 𝒮
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set q : ℝ := binomTailProb M k0
  set lam : ℝ := (N : ℝ) * q
  set K : ℝ := Real.log (N : ℝ)
  set sumI : ℝ := ∑ ℓ : Fin N, totalFlipInfl (clauseGate (C ℓ) k0)
  set A0 : ℝ := 230.4
  set m_C : ℕ := Nat.ceil (max (4 * K) (1253 * lam))
  have hq_pos : 0 < q := (lemma5_log_inv_q hM ht_le ht_par).1
  have hlam_pos : 0 < lam := mul_pos hN_pos hq_pos
  have hΛ_pos : 0 < Λ₀ := lt_of_lt_of_le hlam_pos hreg2_hi
  have hK_ge_69 : (0.693 : ℝ) ≤ K :=
    (by linarith [Real.log_two_gt_d9] : (0.693 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hK_pos : 0 < K := by linarith
  have hsumI_nn : 0 ≤ sumI := Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun i _ =>
    expectation_nonneg fun _ => by split_ifs <;> norm_num
  have hmC_ge_4K : 4 * K ≤ (m_C : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hmC_ge_lam : 1253 * lam ≤ (m_C : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
  have hmC_pos : 1 ≤ m_C := by
    have : (1 : ℝ) ≤ (m_C : ℝ) := by linarith
    exact_mod_cast this
  have htail_m : ∀ m : ℕ, 1 ≤ m → m ≤ m_C →
      ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C m S), (S.card : ℝ) * (fourierCoeff f S) ^ 2 ≤
      2 * (m : ℝ) * (∑ s ∈ Finset.Icc m (2 * m), (A0 * lam) ^ s / (Nat.factorial s : ℝ)) * sumI := fun m hm1 hmmC =>
    termC_regime2_tail_m C hM hN ht_le ht_par h_card h_int hρ hreg2_lo hm1 hmmC
  have hbulkC : ∑ m ∈ Finset.Ico 1 m_C,
      (1 / (m : ℝ)) * ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C m S), (S.card : ℝ) * (fourierCoeff f S) ^ 2 ≤
      462 * Λ₀ * Real.exp (231 * Λ₀) * sumI := by
    have h1 : ∑ m ∈ Finset.Ico 1 m_C,
        (1 / (m : ℝ)) * ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C m S), (S.card : ℝ) * (fourierCoeff f S) ^ 2 ≤
        2 * (∑ m ∈ Finset.Ico 1 m_C, ∑ s ∈ Finset.Icc m (2 * m), (A0 * lam) ^ s / (Nat.factorial s : ℝ)) * sumI := by
      calc ∑ m ∈ Finset.Ico 1 m_C,
            (1 / (m : ℝ)) * ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C m S), (S.card : ℝ) * (fourierCoeff f S) ^ 2
          ≤ ∑ m ∈ Finset.Ico 1 m_C,
              (2 * (∑ s ∈ Finset.Icc m (2 * m), (A0 * lam) ^ s / (Nat.factorial s : ℝ)) * sumI) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
            have ht := htail_m m hm1 (Finset.mem_Ico.mp hm).2.le
            have hmul := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
            have hsimp : (1 / (m : ℝ)) * (2 * (m : ℝ) * (∑ s ∈ Finset.Icc m (2 * m), (A0 * lam) ^ s / (Nat.factorial s : ℝ)) * sumI) =
                2 * (∑ s ∈ Finset.Icc m (2 * m), (A0 * lam) ^ s / (Nat.factorial s : ℝ)) * sumI := by
              field_simp [hm_pos.ne']
            linarith
        _ = 2 * (∑ m ∈ Finset.Ico 1 m_C, ∑ s ∈ Finset.Icc m (2 * m), (A0 * lam) ^ s / (Nat.factorial s : ℝ)) * sumI := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hswap : ∑ m ∈ Finset.Ico 1 m_C, ∑ s ∈ Finset.Icc m (2 * m), (A0 * lam) ^ s / (Nat.factorial s : ℝ) ≤
        ∑ s ∈ Finset.Icc 1 (2 * m_C), (s : ℝ) * ((A0 * lam) ^ s / (Nat.factorial s : ℝ)) := by
      have hpad : ∀ m ∈ Finset.Ico 1 m_C,
          ∑ s ∈ Finset.Icc m (2 * m), (A0 * lam) ^ s / (Nat.factorial s : ℝ) ≤
          ∑ s ∈ Finset.Icc 1 (2 * m_C), if m ≤ s then (A0 * lam) ^ s / (Nat.factorial s : ℝ) else 0 := by
        intro m hm
        have hsub : Finset.Icc m (2 * m) ⊆ (Finset.Icc 1 (2 * m_C)).filter (fun s => m ≤ s) := fun s hs => by
          rw [Finset.mem_Icc] at hs; rw [Finset.mem_Ico] at hm
          rw [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      calc ∑ m ∈ Finset.Ico 1 m_C, ∑ s ∈ Finset.Icc m (2 * m), (A0 * lam) ^ s / (Nat.factorial s : ℝ)
          ≤ ∑ m ∈ Finset.Ico 1 m_C, ∑ s ∈ Finset.Icc 1 (2 * m_C),
              if m ≤ s then (A0 * lam) ^ s / (Nat.factorial s : ℝ) else 0 := Finset.sum_le_sum hpad
        _ = ∑ s ∈ Finset.Icc 1 (2 * m_C), ∑ m ∈ Finset.Ico 1 m_C,
              if m ≤ s then (A0 * lam) ^ s / (Nat.factorial s : ℝ) else 0 := Finset.sum_comm
        _ ≤ ∑ s ∈ Finset.Icc 1 (2 * m_C), (s : ℝ) * ((A0 * lam) ^ s / (Nat.factorial s : ℝ)) := by
            refine Finset.sum_le_sum fun s _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle : ((Finset.Ico 1 m_C).filter (fun m => m ≤ s)).card ≤ s := by
              have hsub : (Finset.Ico 1 m_C).filter (fun m => m ≤ s) ⊆ Finset.Icc 1 s := fun m hm => by
                rw [Finset.mem_filter, Finset.mem_Ico] at hm; rw [Finset.mem_Icc]; omega
              exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
            exact_mod_cast hle
    have hexp_ser : ∑ s ∈ Finset.Icc 1 (2 * m_C), (s : ℝ) * ((A0 * lam) ^ s / (Nat.factorial s : ℝ)) ≤
        (A0 * lam) * Real.exp (A0 * lam) := by
      set x := A0 * lam
      have hshift : ∑ s ∈ Finset.Icc 1 (2 * m_C), (s : ℝ) * (x ^ s / (Nat.factorial s : ℝ)) =
          x * ∑ k ∈ Finset.range (2 * m_C), x ^ k / (Nat.factorial k : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun s _ => s - 1) ?_ ?_ ?_ ?_
        · intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
        · intro s₁ hs₁ s₂ hs₂ h; rw [Finset.mem_Icc] at hs₁ hs₂; omega
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro s hs; rw [Finset.mem_Icc] at hs
          have hs1 : s = (s - 1) + 1 := by omega
          have hfac : (Nat.factorial s : ℝ) = (s : ℝ) * (Nat.factorial (s - 1) : ℝ) := by
            have hnat : Nat.factorial s = s * Nat.factorial (s - 1) := by
              conv_lhs => rw [hs1, Nat.factorial_succ]
              rw [← hs1]
            exact_mod_cast hnat
          have hpow : x ^ s = x * x ^ (s - 1) := by conv_lhs => rw [hs1, pow_succ']
          have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
          rw [hfac, hpow]; field_simp [hs_ne]
      rw [hshift]
      exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) (2 * m_C)) (by positivity)
    have h2A0 : 2 * ((A0 * lam) * Real.exp (A0 * lam)) ≤ 462 * Λ₀ * Real.exp (231 * Λ₀) := by
      have h1 : A0 * lam ≤ 231 * Λ₀ := by dsimp only [A0]; nlinarith
      have h2 : Real.exp (A0 * lam) ≤ Real.exp (231 * Λ₀) := Real.exp_le_exp.mpr h1
      have h3 : 2 * (A0 * lam) ≤ 462 * Λ₀ := by dsimp only [A0]; nlinarith
      have hmul := mul_le_mul h3 h2 (Real.exp_pos _).le (by positivity)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (hswap.trans hexp_ser) (by norm_num)).trans h2A0) hsumI_nn)
  have htail_cutC : K * ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C m_C S),
      (S.card : ℝ) * (fourierCoeff f S) ^ 2 ≤ 12 * sumI := by
    have ht := htail_m m_C hmC_pos le_rfl
    have hterm : ∀ s ∈ Finset.Icc m_C (2 * m_C),
        (A0 * lam) ^ s / (Nat.factorial s : ℝ) ≤ ((1 / 2 : ℝ)) ^ s := by
      intro s hs
      have hs1 : 1 ≤ s := by have := (Finset.mem_Icc.mp hs).1; omega
      have hsmC : (m_C : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hs).1
      refine (pow_div_factorial_le (by positivity) hs1).trans (pow_le_pow_left₀ (by positivity) ?_ s)
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
      rw [div_le_iff₀ hs_pos]
      have he1 : Real.exp 1 < 2.7183 := by linarith [Real.exp_one_lt_d9]
      have h2eA0 : 2 * Real.exp 1 * A0 ≤ 1253 := by dsimp only [A0]; linarith
      nlinarith
    have hsum_le : ∑ s ∈ Finset.Icc m_C (2 * m_C), (A0 * lam) ^ s / (Nat.factorial s : ℝ) ≤ 2 * ((1 / 2 : ℝ)) ^ m_C :=
      (Finset.sum_le_sum hterm).trans (geom_half_Icc_sum_le m_C (2 * m_C))
    have hconst_12 : K * (2 * (m_C : ℝ) * (2 * ((1 / 2 : ℝ)) ^ m_C)) ≤ 12 := by
      have hhalf : ((1 / 2 : ℝ)) ^ m_C = Real.exp (-((m_C : ℝ) * Real.log 2)) := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
            one_div, inv_pow]
      have hlog2 : (0.693 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hexp_split : Real.exp (-((m_C : ℝ) * Real.log 2)) ≤
          Real.exp (-0.345 * (m_C : ℝ)) * Real.exp (-1.38 * K) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
      have hm_bd : (m_C : ℝ) * Real.exp (-0.345 * (m_C : ℝ)) ≤ 3 := by
        have h1 : 0.345 * (m_C : ℝ) ≤ Real.exp (0.345 * (m_C : ℝ)) := by
          linarith [Real.add_one_le_exp (0.345 * (m_C : ℝ))]
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-0.345 * (m_C : ℝ))).le
        rw [← Real.exp_add, show 0.345 * (m_C : ℝ) + -0.345 * (m_C : ℝ) = 0 by ring, Real.exp_zero] at h2
        linarith
      have hK_bd : K * Real.exp (-1.38 * K) ≤ 1 := by
        have h1 : 1.38 * K ≤ Real.exp (1.38 * K) := by linarith [Real.add_one_le_exp (1.38 * K)]
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-1.38 * K)).le
        rw [← Real.exp_add, show 1.38 * K + -1.38 * K = 0 by ring, Real.exp_zero] at h2
        linarith
      calc K * (2 * (m_C : ℝ) * (2 * ((1 / 2 : ℝ)) ^ m_C))
          = 4 * (K * (m_C : ℝ) * Real.exp (-((m_C : ℝ) * Real.log 2))) := by rw [hhalf]; ring
        _ ≤ 4 * (K * (m_C : ℝ) * (Real.exp (-0.345 * (m_C : ℝ)) * Real.exp (-1.38 * K))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_split (by positivity)) (by norm_num)
        _ = 4 * (((m_C : ℝ) * Real.exp (-0.345 * (m_C : ℝ))) * (K * Real.exp (-1.38 * K))) := by ring
        _ ≤ 4 * (3 * 1) := mul_le_mul_of_nonneg_left (mul_le_mul hm_bd hK_bd (by positivity) (by norm_num)) (by norm_num)
        _ = 12 := by norm_num
    calc K * ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C m_C S), (S.card : ℝ) * (fourierCoeff f S) ^ 2
        ≤ K * (2 * (m_C : ℝ) * (2 * ((1 / 2 : ℝ)) ^ m_C) * sumI) :=
          mul_le_mul_of_nonneg_left
            (ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by positivity)) hsumI_nn)) hK_pos.le
      _ = (K * (2 * (m_C : ℝ) * (2 * ((1 / 2 : ℝ)) ^ m_C))) * sumI := by ring
      _ ≤ 12 * sumI := mul_le_mul_of_nonneg_right hconst_12 hsumI_nn
  have hsum_log : ∑ S ∈ 𝒮, (S.card : ℝ) * (fourierCoeff f S) ^ 2 * Real.log (clauseCoverNum C S : ℝ) ≤
      (∑ m ∈ Finset.Ico 1 m_C, (1 / (m : ℝ)) *
        ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C m S), (S.card : ℝ) * (fourierCoeff f S) ^ 2) +
      K * ∑ S ∈ Finset.univ.filter (fun S => ¬ CoveredBy C m_C S), (S.card : ℝ) * (fourierCoeff f S) ^ 2 := by
    have hpt : ∀ S ∈ 𝒮, (S.card : ℝ) * (fourierCoeff f S) ^ 2 * Real.log (clauseCoverNum C S : ℝ) ≤
        (∑ m ∈ Finset.Ico 1 m_C, (1 / (m : ℝ)) *
          (if m < clauseCoverNum C S then (S.card : ℝ) * (fourierCoeff f S) ^ 2 else 0)) +
        K * (if m_C < clauseCoverNum C S then (S.card : ℝ) * (fourierCoeff f S) ^ 2 else 0) := by
      intro S hS
      have hmem := (Finset.mem_filter.mp hS).2
      have htr := log_le_trunc_harmonic_sum (m_C := m_C) (clauseCoverNum_pos hmem.1 hmem.2) (clauseCoverNum_spec hmem.2).2.1
      have hmul := mul_le_mul_of_nonneg_left htr (mul_nonneg (Nat.cast_nonneg S.card) (sq_nonneg (fourierCoeff f S)))
      have h1 : (S.card : ℝ) * (fourierCoeff f S) ^ 2 *
          (∑ m ∈ Finset.Ico 1 m_C, if m < clauseCoverNum C S then (1 / (m : ℝ)) else 0) =
          ∑ m ∈ Finset.Ico 1 m_C, (1 / (m : ℝ)) *
            (if m < clauseCoverNum C S then (S.card : ℝ) * (fourierCoeff f S) ^ 2 else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      have h2 : (S.card : ℝ) * (fourierCoeff f S) ^ 2 * (K * if m_C < clauseCoverNum C S then (1 : ℝ) else 0) =
          K * (if m_C < clauseCoverNum C S then (S.card : ℝ) * (fourierCoeff f S) ^ 2 else 0) := by
        split_ifs <;> ring
      linarith
    calc ∑ S ∈ 𝒮, (S.card : ℝ) * (fourierCoeff f S) ^ 2 * Real.log (clauseCoverNum C S : ℝ)
        ≤ (∑ m ∈ Finset.Ico 1 m_C, (1 / (m : ℝ)) *
            ∑ S ∈ 𝒮, if m < clauseCoverNum C S then (S.card : ℝ) * (fourierCoeff f S) ^ 2 else 0) +
          K * ∑ S ∈ 𝒮, if m_C < clauseCoverNum C S then (S.card : ℝ) * (fourierCoeff f S) ^ 2 else 0 := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm (s := Finset.Ico 1 m_C), ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum hpt
      _ ≤ _ := by
          refine add_le_add (Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (by positivity))
            (mul_le_mul_of_nonneg_left ?_ hK_pos.le)
          · rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun _ _ _ => by positivity
            rw [Finset.mem_filter] at hS ⊢
            exact ⟨Finset.mem_univ _, ((clauseCoverNum_spec (Finset.mem_filter.mp hS.1).2.2).2.2 m).mp hS.2⟩
          · rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun _ _ _ => by positivity
            rw [Finset.mem_filter] at hS ⊢
            exact ⟨Finset.mem_univ _, ((clauseCoverNum_spec (Finset.mem_filter.mp hS.1).2.2).2.2 m_C).mp hS.2⟩
  linarith

/-- Explicit dimension-free constant `C(Λ₀)` for the Linear-Overlap `OR_N(BiasedMaj_M)` FEI Theorem,
completely independent of `n, N, M, t, d_int, k_var`. -/
noncomputable def linearOverlapFEIConst (Λ₀ : ℝ) : ℝ :=
  (1 + 3 * Λ₀) +
  2 * Real.exp (940 * Λ₀ + 24) *
    (36214 + (Λ₀ + 9) * (8 + 64 * Real.exp 1 * Real.exp (16 * Real.exp 1 * Λ₀)) +
      462 * Λ₀ * Real.exp (231 * Λ₀))

/-- **Main Theorem (Linear-Overlap `OR_N(BiasedMaj_M)` Uniform `O(I(f))` FEI):**
Let `N ≥ 2` (`K := log N`), `M ≥ 36`, `t ≤ M / 4` with `t % 2 = M % 2` (`k0 := (M + t) / 2`),
and clauses `C : Fin N → Finset (Fin n)` of uniform size `|C ℓ| = M` with pairwise intersection
`|C a ∩ C b| ≤ d_int` (`a ≠ b`) and **unrestricted** per-variable clause read `k_var`.
Assume the **linear-in-`M` pairwise overlap condition**
```
d_int / M ≤ 1 / (1.5e6 * K * (K + λ)),   where λ := N * binomTailProb M k0.
```
Then for every `Λ₀ > 0` with `λ ≤ Λ₀`, the Boolean function `f := pmOfBool (orClauses C k0)` satisfies
```
fourierEntropy f ≤ linearOverlapFEIConst Λ₀ * totalInfluence f,
```
with `0` external hypotheses and an explicit constant `linearOverlapFEIConst Λ₀` completely
independent of `n, N, M, t, d_int, k_var`. -/
theorem linear_overlap_OR_FEI {n N M t d_int : ℕ} {Λ₀ : ℝ}
    (C : Fin N → Finset (Fin n))
    (hM : 36 ≤ M) (hN : 2 ≤ N) (ht_le : 4 * t ≤ M) (ht_par : t % 2 = M % 2)
    (h_card : ∀ ℓ : Fin N, (C ℓ).card = M)
    (h_int : ∀ a b : Fin N, a ≠ b → (C a ∩ C b).card ≤ d_int)
    (hρ : (d_int : ℝ) / (M : ℝ) ≤
      1 / (1500000 * Real.log (N : ℝ) * (Real.log (N : ℝ) + (N : ℝ) * binomTailProb M ((M + t) / 2))))
    (hlam_le : (N : ℝ) * binomTailProb M ((M + t) / 2) ≤ Λ₀) :
    let k0 := (M + t) / 2
    let f := pmOfBool (orClauses C k0)
    fourierEntropy f ≤ linearOverlapFEIConst Λ₀ * totalInfluence f := by
  classical
  intro k0 f
  set lam : ℝ := (N : ℝ) * binomTailProb M k0
  set sumI : ℝ := ∑ ℓ : Fin N, totalFlipInfl (clauseGate (C ℓ) k0)
  set 𝒮 : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅ ∧ CoveredBy C N S)
  have hq_pos : 0 < binomTailProb M k0 := (lemma5_log_inv_q hM ht_le ht_par).1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlam_pos : 0 < lam := mul_pos hN_pos hq_pos
  have hΛ_pos : 0 < Λ₀ := lt_of_lt_of_le hlam_pos hlam_le
  have hsumI_nn : 0 ≤ sumI := Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun i _ =>
    expectation_nonneg fun _ => by split_ifs <;> norm_num
  have hI_nn : 0 ≤ totalInfluence f := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  -- 1. Clause-Covering Gibbs Decomposition
  have hgibbs := clause_gibbs_entropy_decomp C (by omega) (by omega) h_card (k0 := k0)
  dsimp only at hgibbs
  -- 2. Variance Boundary Bound
  have hvar := (or_variance_boundary_bound C hM hN ht_le ht_par h_card).2
  -- 3. Term A via Biased Peres Lemma + Dyadic Scale Summation
  have hTermA :
      ∑ S ∈ 𝒮, (S.card : ℝ) * (fourierCoeff f S) ^ 2 *
        max 0 (Real.log (2 * Real.exp 1 * (M : ℝ) / (S.card : ℝ))) ≤ 170 * sumI := by
    have hperes := or_peres_log_degree_bound C (by omega) h_card (k0 := k0)
    dsimp only at hperes
    have hsub : 𝒮 ⊆ (Finset.univ : Finset (Finset (Fin n))).erase ∅ := fun S hS =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hS).2.1, Finset.mem_univ _⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun S _ _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (le_max_left _ _)).trans hperes
  -- 4. Term B + Term C (Regime 1 vs Regime 2)
  have hTermBC :
      (Real.log (N : ℝ) + 1) * ∑ S ∈ 𝒮, (clauseCoverNum C S : ℝ) * (fourierCoeff f S) ^ 2 +
        ∑ S ∈ 𝒮, (S.card : ℝ) * (fourierCoeff f S) ^ 2 * Real.log (clauseCoverNum C S : ℝ) ≤
      (36012 + (Λ₀ + 9) * (8 + 64 * Real.exp 1 * Real.exp (16 * Real.exp 1 * Λ₀)) +
        462 * Λ₀ * Real.exp (231 * Λ₀)) * sumI := by
    by_cases hreg1 : lam ≤ Real.exp (-4 * Real.log (N : ℝ))
    · have h1B := termB_regime1 C hM hN ht_le ht_par h_card h_int hρ hreg1
      have h1C := termC_regime1 C hM hN ht_le ht_par h_card h_int hρ hreg1
      dsimp only at h1B h1C
      have hpos_extra : 0 ≤ (12 + (Λ₀ + 9) * (8 + 64 * Real.exp 1 * Real.exp (16 * Real.exp 1 * Λ₀)) +
          462 * Λ₀ * Real.exp (231 * Λ₀)) * sumI := by positivity
      linarith
    · push Not at hreg1
      have h2B := termB_regime2 C hM hN ht_le ht_par h_card h_int hρ hreg1 hlam_le
      have h2C := termC_regime2 C hM hN ht_le ht_par h_card h_int hρ hreg1 hlam_le
      dsimp only at h2B h2C
      have hpos_extra : 0 ≤ 36000 * sumI := by positivity
      linarith
  -- 5. Influence Comparison via Lemma 5(2): sumI ≤ 2 * exp(940 * Λ₀ + 24) * I(f)
  have hsumI_le_I : sumI ≤ 2 * Real.exp (940 * Λ₀ + 24) * totalInfluence f := by
    have hL5 := lemma5_harris_fkg_influence C hM hN ht_le ht_par h_card h_int hρ
    dsimp only at hL5
    have h1 := mul_le_mul_of_nonneg_left hL5 (show (0 : ℝ) ≤ 2 * Real.exp (940 * lam + 24) by positivity)
    have hL : 2 * Real.exp (940 * lam + 24) * ((1 / 2 : ℝ) * Real.exp (-940 * lam - 24) * sumI) = sumI := by
      have hex : Real.exp (940 * lam + 24) * Real.exp (-940 * lam - 24) = 1 := by
        rw [← Real.exp_add, show 940 * lam + 24 + (-940 * lam - 24) = 0 by ring, Real.exp_zero]
      calc _ = (Real.exp (940 * lam + 24) * Real.exp (-940 * lam - 24)) * sumI := by ring
        _ = sumI := by rw [hex, one_mul]
    have hmono : 2 * Real.exp (940 * lam + 24) ≤ 2 * Real.exp (940 * Λ₀ + 24) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    exact (hL ▸ h1).trans (mul_le_mul_of_nonneg_right hmono hI_nn)
  -- 6. Final Assembly!
  have hsum_all : fourierEntropy f ≤
      (1 + 3 * Λ₀) * totalInfluence f +
      (36214 + (Λ₀ + 9) * (8 + 64 * Real.exp 1 * Real.exp (16 * Real.exp 1 * Λ₀)) +
        462 * Λ₀ * Real.exp (231 * Λ₀)) * sumI := by
    have hlamI : (1 + 3 * lam) * totalInfluence f ≤ (1 + 3 * Λ₀) * totalInfluence f :=
      mul_le_mul_of_nonneg_right (by linarith) hI_nn
    linarith
  have hC_nn : 0 ≤ 36214 + (Λ₀ + 9) * (8 + 64 * Real.exp 1 * Real.exp (16 * Real.exp 1 * Λ₀)) +
      462 * Λ₀ * Real.exp (231 * Λ₀) := by positivity
  have hmul_I := mul_le_mul_of_nonneg_left hsumI_le_I hC_nn
  unfold linearOverlapFEIConst
  linarith

#print axioms harris_fkg_decreasing
#print axioms harris_fkg_prod_decreasing
#print axioms lemma1_func_bonferroni_tail
#print axioms lemma1_deriv_bonferroni_tail
#print axioms lemma2_excess_identity
#print axioms lemma2_hazard_bound
#print axioms lemma2_tail_shift
#print axioms hoeffding_bernoulli_mgf
#print axioms lemma3_slice_mgf_dominance
#print axioms lemma4_unweighted_moment
#print axioms lemma4_deriv_moment
#print axioms lemma5_influence_floor
#print axioms lemma5_log_inv_q
#print axioms lemma5_theta_le_log_inv_q
#print axioms lemma5_harris_fkg_influence
#print axioms linear_overlap_OR_FEI

end Standalone.LinearOverlapOR
