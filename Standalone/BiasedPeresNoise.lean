import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Biased Symmetric-Threshold Peres Noise-Sensitivity Lemma

This file gives a complete, self-contained formalization (zero external hypotheses, standard
axioms only) of the **Biased Symmetric-Threshold Peres Noise-Sensitivity Lemma**:

For every `M ≥ 1`, every threshold `k : ℕ`, and every noise rate `δ ∈ [0, 1/2]`, the
monotone symmetric threshold function `h(x) = 1{|x|_+ ≥ k}` on `Bool^M` satisfies
```
NS_δ(h) ≤ 3 * Real.sqrt (2 * δ / M) * I_flip(h),
```
where `NS_δ(h) = Pr_{X ~ Unif, Y ~ N_{1 - 2δ}(X)}[h(X) ≠ h(Y)]` and
`I_flip(h) = ∑_{i=1}^M Pr_X[h(X) ≠ h(X^{⊕i})]` is the total flip-influence.

## Proof Architecture (5-Line Subcube Resampling + Elementary Binomial Tail Bound)
1. **Resampling Coupling (`noiseSensitivity_eq_resampling`):** Expanding
   `∏_j ((1 - 2δ) 1_{y_j = x_j} + (2δ)(1/2))` over subsets `R ⊆ Fin M` expresses `NS_δ(h)`
   as `∑_R (2δ)^|R| (1 - 2δ)^{M - |R|} E_{z ∈ Bool^{Rᶜ}}[2 q_{R,z} (1 - q_{R,z})]`.
2. **Fiberwise Binomial Ratio Induction (`binom_lower_tail_ratio`):** For `0 ≤ d ≤ k' ≤ (r-1)/2`,
   elementary induction on `d` gives `(1 + 2 d (d + 1) / r) * C(r, k' - d) ≤ C(r, k')`.
3. **Telescoping Tail Sum (`symThreshold_var_le_influence`):** Splitting at
   `m = ⌊√(r/2) + 1/2⌋` and telescoping `1/(d(d+1)) = 1/d - 1/(d+1)` bounds
   `∑_{d=0}^{k'} C(r, k' - d) / C(r, k') ≤ m + r/(2m) ≤ √(2r) + 1/4 ≤ (3/2)(r+1)/√r`,
   yielding `2 q(1 - q) ≤ (3 / √r) I_flip(h_{r, k})` uniformly for all `r ≥ 1` and all `k`.
4. **Fiber Averaging + Cauchy–Schwarz (`biased_peres_noise_sensitivity`):** Averaging over
   `z ∈ Bool^{Rᶜ}` gives `E_z[I_flip(h_{R,z})] = (|R|/M) I_flip(h)` by symmetry, and
   Cauchy–Schwarz on the `Bin(M, 2δ)` weights gives `E[√|R|] ≤ √(2δ M)`.
-/

namespace Standalone.BiasedPeresNoise

open scoped BigOperators
open Finset

/-! ### Core Definitions on the Boolean Cube `Fin M → Bool` -/

/-- Hamming weight `|x|_+ = #{j : x j = true}` on `Fin M → Bool`. -/
def hammingWeight {M : ℕ} (x : Fin M → Bool) : ℕ :=
  (Finset.univ.filter (fun j => x j = true)).card

/-- Monotone symmetric threshold function `h_{M,k}(x) = decide (k ≤ |x|_+)`. -/
def symThreshold (M k : ℕ) (x : Fin M → Bool) : Bool :=
  decide (k ≤ hammingWeight x)

/-- Flip coordinate `i` of `x : Fin M → Bool`. -/
def flipCoord {M : ℕ} (x : Fin M → Bool) (i : Fin M) : Fin M → Bool :=
  Function.update x i (!x i)

/-- Coordinate flip-influence `I_i(h) = Pr_x[h(x) ≠ h(x^{⊕i})]`. -/
noncomputable def coordInfluence {M : ℕ} (h : (Fin M → Bool) → Bool) (i : Fin M) : ℝ :=
  ((2 : ℝ) ^ M)⁻¹ * ∑ x : Fin M → Bool, if h x ≠ h (flipCoord x i) then (1 : ℝ) else 0

/-- Total flip-influence `I_flip(h) = ∑_{i : Fin M} I_i(h)`. -/
noncomputable def totalInfluence {M : ℕ} (h : (Fin M → Bool) → Bool) : ℝ :=
  ∑ i : Fin M, coordInfluence h i

/-- Noise sensitivity `NS_δ(h) = Pr_{X ~ Unif, Y ~ N_{1-2δ}(X)}[h(X) ≠ h(Y)]`. -/
noncomputable def noiseSensitivity {M : ℕ} (δ : ℝ) (h : (Fin M → Bool) → Bool) : ℝ :=
  ((2 : ℝ) ^ M)⁻¹ *
    ∑ x : Fin M → Bool, ∑ y : Fin M → Bool,
      (∏ j : Fin M, if y j = x j then (1 - δ) else δ) *
        (if h x ≠ h y then (1 : ℝ) else 0)

/-! ### Part 1: Elementary Binomial Tail Bound for Symmetric Thresholds -/

/-- For `0 ≤ d ≤ k'` with `2 * k' + 1 ≤ r`,
`(1 + 2 d (d + 1) / r) * C(r, k' - d) ≤ C(r, k')`. -/
private lemma binom_lower_tail_ratio {r k' : ℕ} (hr : 1 ≤ r) (hk' : 2 * k' + 1 ≤ r) :
    ∀ d : ℕ, d ≤ k' →
      (1 + (2 * (d : ℝ) * ((d : ℝ) + 1)) / (r : ℝ)) * ((Nat.choose r (k' - d) : ℕ) : ℝ) ≤
        ((Nat.choose r k' : ℕ) : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  intro d
  induction d with
  | zero =>
    intro _
    simp
  | succ d ih =>
    intro hd
    have hd_le : d ≤ k' := by omega
    have hih := ih hd_le
    -- Step ratio: C(r, a) * a = C(r, a - 1) * (r - a + 1) for a = k' - d ≥ 1
    set a := k' - d with ha_def
    have ha_pos : 1 ≤ a := by omega
    have ha_le_k' : a ≤ k' := by omega
    have hsub : k' - (d + 1) = a - 1 := by omega
    have hchoose_nat : Nat.choose r a * a = Nat.choose r (a - 1) * (r - a + 1) := by
      have h1 := Nat.choose_succ_right_eq r (a - 1)
      have h2 : a - 1 + 1 = a := by omega
      have h3 : r - (a - 1) = r - a + 1 := by omega
      rw [h2, h3] at h1
      linarith
    have hchoose_real :
        ((Nat.choose r a : ℕ) : ℝ) * (a : ℝ) =
          ((Nat.choose r (a - 1) : ℕ) : ℝ) * ((r - a + 1 : ℕ) : ℝ) := by
      exact_mod_cast hchoose_nat
    have ha_real_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    -- Show (1 + 4(d + 1)/r) * C(r, a - 1) ≤ C(r, a)
    have hstep :
        (1 + (4 * ((d : ℝ) + 1)) / (r : ℝ)) * ((Nat.choose r (a - 1) : ℕ) : ℝ) ≤
          ((Nat.choose r a : ℕ) : ℝ) := by
      have hle_ra : ((r - a + 1 : ℕ) : ℝ) = (r : ℝ) - (a : ℝ) + 1 := by
        have har : a ≤ r := by omega
        rw [Nat.cast_add, Nat.cast_sub har, Nat.cast_one]
      have hgap : (a : ℝ) * (1 + (4 * ((d : ℝ) + 1)) / (r : ℝ)) ≤ (r : ℝ) - (a : ℝ) + 1 := by
        -- Since 2 * a ≤ r - 1 - 2 * d and 2 * a ≤ r:
        -- a * 4(d+1) / r ≤ 2(d+1) ≤ r - 2a + 1
        have h2a_le_r : 2 * (a : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 * a ≤ r)
        have h2a_gap : 2 * (a : ℝ) + 2 * (d : ℝ) + 1 ≤ (r : ℝ) := by
          exact_mod_cast (by omega : 2 * a + 2 * d + 1 ≤ r)
        have hmul : (a : ℝ) * (4 * ((d : ℝ) + 1)) ≤ (r : ℝ) * (2 * ((d : ℝ) + 1)) := by nlinarith
        have hdiv : (a : ℝ) * (4 * ((d : ℝ) + 1)) / (r : ℝ) ≤ 2 * ((d : ℝ) + 1) :=
          (div_le_iff₀ hr_pos).mpr (by linarith)
        have hrew : (a : ℝ) * (1 + (4 * ((d : ℝ) + 1)) / (r : ℝ)) =
            (a : ℝ) + (a : ℝ) * (4 * ((d : ℝ) + 1)) / (r : ℝ) := by ring
        linarith
      have hprod_le :
          ((Nat.choose r (a - 1) : ℕ) : ℝ) * ((a : ℝ) * (1 + (4 * ((d : ℝ) + 1)) / (r : ℝ))) ≤
            ((Nat.choose r (a - 1) : ℕ) : ℝ) * ((r - a + 1 : ℕ) : ℝ) := by
        rw [hle_ra]
        exact mul_le_mul_of_nonneg_left hgap (by positivity)
      rw [← hchoose_real] at hprod_le
      nlinarith
    -- Combine hstep and hih
    have hcoeff :
        1 + (2 * (((d + 1 : ℕ) : ℝ)) * ((((d + 1 : ℕ) : ℝ)) + 1)) / (r : ℝ) ≤
          (1 + (2 * (d : ℝ) * ((d : ℝ) + 1)) / (r : ℝ)) * (1 + (4 * ((d : ℝ) + 1)) / (r : ℝ)) := by
      push_cast
      have hnn : 0 ≤ (2 * (d : ℝ) * ((d : ℝ) + 1)) / (r : ℝ) * ((4 * ((d : ℝ) + 1)) / (r : ℝ)) := by
        positivity
      have hexp :
          (1 + (2 * (d : ℝ) * ((d : ℝ) + 1)) / (r : ℝ)) * (1 + (4 * ((d : ℝ) + 1)) / (r : ℝ)) =
            1 + (2 * ((d : ℝ) + 1) * ((d : ℝ) + 1 + 1)) / (r : ℝ) +
              (2 * (d : ℝ) * ((d : ℝ) + 1)) / (r : ℝ) * ((4 * ((d : ℝ) + 1)) / (r : ℝ)) := by
        field_simp [hr_pos.ne']
        ring
      linarith
    rw [hsub]
    calc (1 + (2 * ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) + 1)) / (r : ℝ)) *
            ((Nat.choose r (a - 1) : ℕ) : ℝ)
        ≤ (1 + (2 * (d : ℝ) * ((d : ℝ) + 1)) / (r : ℝ)) *
            ((1 + (4 * ((d : ℝ) + 1)) / (r : ℝ)) * ((Nat.choose r (a - 1) : ℕ) : ℝ)) := by
            have := mul_le_mul_of_nonneg_right hcoeff (by positivity : (0 : ℝ) ≤ (Nat.choose r (a - 1) : ℝ))
            linarith
      _ ≤ (1 + (2 * (d : ℝ) * ((d : ℝ) + 1)) / (r : ℝ)) * ((Nat.choose r a : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
      _ ≤ ((Nat.choose r k' : ℕ) : ℝ) := hih

/-- Telescoping bound on the sum of reciprocals `r / (r + 2 d (d + 1))` for any split `m ≥ 1`. -/
private lemma sum_reciprocal_quadratic_le {r k' m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    ∑ d ∈ Finset.range (k' + 1), (r : ℝ) / ((r : ℝ) + 2 * (d : ℝ) * ((d : ℝ) + 1)) ≤
      (m : ℝ) + (r : ℝ) / (2 * (m : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  by_cases hkm : k' + 1 ≤ m
  · calc ∑ d ∈ Finset.range (k' + 1), (r : ℝ) / ((r : ℝ) + 2 * (d : ℝ) * ((d : ℝ) + 1))
        ≤ ∑ _d ∈ Finset.range (k' + 1), (1 : ℝ) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [div_le_one (by positivity)]
          nlinarith
      _ = ((k' + 1 : ℕ) : ℝ) := by simp
      _ ≤ (m : ℝ) := by exact_mod_cast hkm
      _ ≤ (m : ℝ) + (r : ℝ) / (2 * (m : ℝ)) := by linarith [div_nonneg hr_pos.le (by positivity : (0 : ℝ) ≤ 2 * m)]
  · push Not at hkm
    -- Split range (k' + 1) at m
    have hsplit :
        ∑ d ∈ Finset.range (k' + 1), (r : ℝ) / ((r : ℝ) + 2 * (d : ℝ) * ((d : ℝ) + 1)) =
        ∑ d ∈ Finset.range m, (r : ℝ) / ((r : ℝ) + 2 * (d : ℝ) * ((d : ℝ) + 1)) +
        ∑ j ∈ Finset.range (k' + 1 - m),
          (r : ℝ) / ((r : ℝ) + 2 * ((m + j : ℕ) : ℝ) * (((m + j : ℕ) : ℝ) + 1)) := by
      have hlen : m + (k' + 1 - m) = k' + 1 := by omega
      conv_lhs => rw [← hlen, Finset.sum_range_add]
    rw [hsplit]
    have hpart1 :
        ∑ d ∈ Finset.range m, (r : ℝ) / ((r : ℝ) + 2 * (d : ℝ) * ((d : ℝ) + 1)) ≤ (m : ℝ) := by
      calc ∑ d ∈ Finset.range m, (r : ℝ) / ((r : ℝ) + 2 * (d : ℝ) * ((d : ℝ) + 1))
          ≤ ∑ _d ∈ Finset.range m, (1 : ℝ) := by
            refine Finset.sum_le_sum fun d _ => ?_
            rw [div_le_one (by positivity)]
            nlinarith
        _ = (m : ℝ) := by simp
    have hpart2 :
        ∑ j ∈ Finset.range (k' + 1 - m),
          (r : ℝ) / ((r : ℝ) + 2 * ((m + j : ℕ) : ℝ) * (((m + j : ℕ) : ℝ) + 1)) ≤
          (r : ℝ) / (2 * (m : ℝ)) := by
      have hle_tel :
          ∑ j ∈ Finset.range (k' + 1 - m),
            (r : ℝ) / ((r : ℝ) + 2 * ((m + j : ℕ) : ℝ) * (((m + j : ℕ) : ℝ) + 1)) ≤
          ∑ j ∈ Finset.range (k' + 1 - m),
            ((r : ℝ) / 2) * (1 / ((m + j : ℕ) : ℝ) - 1 / ((m + j + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hmj_pos : (0 : ℝ) < ((m + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + j)
        have hmj1_pos : (0 : ℝ) < ((m + j + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < m + j + 1)
        have hdiff :
            ((r : ℝ) / 2) * (1 / ((m + j : ℕ) : ℝ) - 1 / ((m + j + 1 : ℕ) : ℝ)) =
              (r : ℝ) / (2 * ((m + j : ℕ) : ℝ) * (((m + j : ℕ) : ℝ) + 1)) := by
          have hcast : ((m + j + 1 : ℕ) : ℝ) = ((m + j : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          field_simp [hmj_pos.ne']
          ring
        rw [hdiff]
        exact div_le_div_of_nonneg_left hr_pos.le (by positivity) (by linarith)
      have htel :
          ∑ j ∈ Finset.range (k' + 1 - m),
            ((r : ℝ) / 2) * (1 / ((m + j : ℕ) : ℝ) - 1 / ((m + j + 1 : ℕ) : ℝ)) =
            ((r : ℝ) / 2) * (1 / (m : ℝ) - 1 / ((m + (k' + 1 - m) : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum]
        congr 1
        have := Finset.sum_range_sub' (fun j : ℕ => (1 : ℝ) / ((m + j : ℕ) : ℝ)) (k' + 1 - m)
        simpa [Nat.add_assoc] using this
      have hsub_le : 1 / (m : ℝ) - 1 / ((m + (k' + 1 - m) : ℕ) : ℝ) ≤ 1 / (m : ℝ) := by
        have : (0 : ℝ) ≤ 1 / ((m + (k' + 1 - m) : ℕ) : ℝ) := by positivity
        linarith
      calc _ ≤ ((r : ℝ) / 2) * (1 / (m : ℝ) - 1 / ((m + (k' + 1 - m) : ℕ) : ℝ)) := by
            linarith [hle_tel, htel]
        _ ≤ ((r : ℝ) / 2) * (1 / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hsub_le (by positivity)
        _ = (r : ℝ) / (2 * (m : ℝ)) := by ring
    linarith

/-- For every `r ≥ 1`, choosing `m = ⌊√(r/2) + 1/2⌋` gives
`m + r / (2m) ≤ (3 / 2) * (r + 1) / √r`. -/
private lemma optimal_split_bound {r : ℕ} (hr : 1 ≤ r) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) + (r : ℝ) / (2 * (m : ℝ)) ≤ (3 / 2 : ℝ) * ((r : ℝ) + 1) / Real.sqrt r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hsqrt_r_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  set x : ℝ := Real.sqrt ((r : ℝ) / 2) with hx_def
  have hx_ge : (1 / 2 : ℝ) < x := by
    have h1 : (1 / 4 : ℝ) < (r : ℝ) / 2 := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have h2 : Real.sqrt (1 / 4 : ℝ) < Real.sqrt ((r : ℝ) / 2) :=
      Real.sqrt_lt_sqrt (by norm_num) h1
    have h3 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  set m : ℕ := Nat.floor (x + 1 / 2) with hm_def
  have hm_ge1 : 1 ≤ m := by
    exact Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hlt := Nat.lt_floor_add_one (x + 1 / 2)
      rw [← hm_def, h0] at hlt
      norm_num at hlt
      linarith)
  refine ⟨m, hm_ge1, ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge1_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
  have hm_le : (m : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by linarith)
  have hm_gt : x + 1 / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one (x + 1 / 2)
  have hdiff_sq : ((m : ℝ) - x) ^ 2 ≤ 1 / 4 := by nlinarith
  have hx_sq : x ^ 2 = (r : ℝ) / 2 := Real.sq_sqrt (by positivity)
  -- Identity: m + r/(2m) = 2x + (m - x)^2 / m
  have hid : (m : ℝ) + (r : ℝ) / (2 * (m : ℝ)) = 2 * x + ((m : ℝ) - x) ^ 2 / (m : ℝ) := by
    field_simp [hm_pos.ne']
    nlinarith [hx_sq]
  have herr : ((m : ℝ) - x) ^ 2 / (m : ℝ) ≤ 1 / 4 := by
    calc ((m : ℝ) - x) ^ 2 / (m : ℝ) ≤ (1 / 4) / (m : ℝ) :=
          div_le_div_of_nonneg_right hdiff_sq hm_pos.le
      _ ≤ (1 / 4) / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one hm_ge1_real
      _ = 1 / 4 := by ring
  -- Bound 2x = √(2r) ≤ (17/12) √r
  have h2x_eq : 2 * x = Real.sqrt 2 * Real.sqrt r := by
    have h1 : (2 * x) ^ 2 = (Real.sqrt 2 * Real.sqrt r) ^ 2 := by
      rw [mul_pow, mul_pow, hx_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hr_pos.le]
      ring
    have hnn : 0 ≤ Real.sqrt 2 * Real.sqrt r := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [hx_ge]
  have hsqrt2_le : Real.sqrt 2 ≤ 17 / 12 := by
    have : (2 : ℝ) ≤ (17 / 12 : ℝ) ^ 2 := by norm_num
    calc Real.sqrt 2 ≤ Real.sqrt ((17 / 12 : ℝ) ^ 2) := Real.sqrt_le_sqrt this
      _ = 17 / 12 := Real.sqrt_sq (by norm_num)
  have hfinal_mul : (2 * x + 1 / 4) * Real.sqrt r ≤ (3 / 2 : ℝ) * ((r : ℝ) + 1) := by
    rw [h2x_eq]
    have hmul1 : Real.sqrt 2 * Real.sqrt r * Real.sqrt r = Real.sqrt 2 * (r : ℝ) := by
      rw [mul_assoc, Real.mul_self_sqrt hr_pos.le]
    have hquad : (1 / 4 : ℝ) * Real.sqrt r ≤ (1 / 12 : ℝ) * (r : ℝ) + 3 / 2 := by
      have hsq : ((1 / 4 : ℝ) * Real.sqrt r) ^ 2 ≤ ((1 / 12 : ℝ) * (r : ℝ) + 3 / 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hr_pos.le]
        nlinarith
      nlinarith [Real.sqrt_nonneg (r : ℝ)]
    have h2 : Real.sqrt 2 * (r : ℝ) ≤ (17 / 12 : ℝ) * (r : ℝ) :=
      mul_le_mul_of_nonneg_right hsqrt2_le hr_pos.le
    nlinarith
  rw [hid]
  exact (le_div_iff₀ hsqrt_r_pos).mpr (by nlinarith)

/-- Core binomial tail inequality: for every `r ≥ 1` and `0 ≤ k' ≤ (r - 1) / 2`,
```
∑_{j = 0}^{k'} C(r, j) ≤ (3 / 2) * ((r + 1) / √r) * C(r, k').
``` -/
private lemma binom_lower_tail_sum_le {r k' : ℕ} (hr : 1 ≤ r) (hk' : 2 * k' + 1 ≤ r) :
    (∑ j ∈ Finset.range (k' + 1), ((Nat.choose r j : ℕ) : ℝ)) ≤
      (3 / 2 : ℝ) * ((r : ℝ) + 1) / Real.sqrt r * ((Nat.choose r k' : ℕ) : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  -- Re-index j = k' - d
  have hreindex :
      ∑ j ∈ Finset.range (k' + 1), ((Nat.choose r j : ℕ) : ℝ) =
      ∑ d ∈ Finset.range (k' + 1), ((Nat.choose r (k' - d) : ℕ) : ℝ) := by
    refine Finset.sum_nbij' (fun j => k' - j) (fun d => k' - d) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_range] at hj ⊢; omega
    · intro d hd; rw [mem_range] at hd ⊢; omega
    · intro j hj; rw [mem_range] at hj; omega
    · intro d hd; rw [mem_range] at hd; omega
    · intro j hj; rw [mem_range] at hj; congr 2; omega
  rw [hreindex]
  have hterm :
      ∑ d ∈ Finset.range (k' + 1), ((Nat.choose r (k' - d) : ℕ) : ℝ) ≤
      (∑ d ∈ Finset.range (k' + 1), (r : ℝ) / ((r : ℝ) + 2 * (d : ℝ) * ((d : ℝ) + 1))) *
        ((Nat.choose r k' : ℕ) : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_le : d ≤ k' := by rw [mem_range] at hd; omega
    have hrat := binom_lower_tail_ratio hr hk' d hd_le
    have hden_pos : 0 < (r : ℝ) + 2 * (d : ℝ) * ((d : ℝ) + 1) := by positivity
    have hcoeff_eq :
        1 + (2 * (d : ℝ) * ((d : ℝ) + 1)) / (r : ℝ) =
          ((r : ℝ) + 2 * (d : ℝ) * ((d : ℝ) + 1)) / (r : ℝ) := by
      field_simp [hr_pos.ne']
    rw [hcoeff_eq] at hrat
    have := mul_le_mul_of_nonneg_left hrat (div_nonneg hr_pos.le hden_pos.le)
    have hcancel :
        (r : ℝ) / ((r : ℝ) + 2 * (d : ℝ) * ((d : ℝ) + 1)) *
          (((r : ℝ) + 2 * (d : ℝ) * ((d : ℝ) + 1)) / (r : ℝ) * ((Nat.choose r (k' - d) : ℕ) : ℝ)) =
          ((Nat.choose r (k' - d) : ℕ) : ℝ) := by
      field_simp [hr_pos.ne', hden_pos.ne']
    linarith
  obtain ⟨m, hm1, hopt⟩ := optimal_split_bound hr
  have hsum := sum_reciprocal_quadratic_le (k' := k') hr hm1
  have hcomb :
      ∑ d ∈ Finset.range (k' + 1), (r : ℝ) / ((r : ℝ) + 2 * (d : ℝ) * ((d : ℝ) + 1)) ≤
        (3 / 2 : ℝ) * ((r : ℝ) + 1) / Real.sqrt r :=
    hsum.trans hopt
  exact hterm.trans (mul_le_mul_of_nonneg_right hcomb (by positivity))

/-! ### Part 2: Exact Counting Formulas for `symThreshold` -/

/-- The number of vectors in `Fin r → Bool` with Hamming weight `j` is `Nat.choose r j`. -/
private lemma card_hammingWeight_eq (r j : ℕ) :
    (Finset.univ.filter (fun x : Fin r → Bool => hammingWeight x = j)).card = Nat.choose r j := by
  have hbij :
      (Finset.univ.filter (fun x : Fin r → Bool => hammingWeight x = j)).card =
      ((Finset.univ : Finset (Fin r)).powersetCard j).card := by
    refine Finset.card_bij
      (fun x _ => Finset.univ.filter (fun i => x i = true)) ?_ ?_ ?_
    · intro x hx
      rw [mem_filter] at hx
      rw [mem_powersetCard]
      exact ⟨subset_univ _, hx.2⟩
    · intro x₁ _ x₂ _ heq
      funext i
      have hiff : x₁ i = true ↔ x₂ i = true := by
        simpa [Finset.ext_iff] using congrArg (fun S => i ∈ S) heq
      cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all
    · intro S hS
      refine ⟨fun i => decide (i ∈ S), ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        unfold hammingWeight
        have : Finset.univ.filter (fun i => decide (i ∈ S) = true) = S := by
          ext i; simp
        rw [this, (mem_powersetCard.mp hS).2]
      · ext i; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_fin]

/-- Exact formula for coordinate influence of `symThreshold r k` for `1 ≤ k ≤ r`. -/
private lemma coordInfluence_symThreshold {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) (i : Fin r) :
    coordInfluence (symThreshold r k) i =
      ((Nat.choose (r - 1) (k - 1) : ℕ) : ℝ) / (2 : ℝ) ^ (r - 1) := by
  unfold coordInfluence
  -- Count x where symThreshold r k x ≠ symThreshold r k (flipCoord x i)
  have hiff : ∀ x : Fin r → Bool,
      (symThreshold r k x ≠ symThreshold r k (flipCoord x i)) ↔
        ((Finset.univ.erase i).filter (fun j => x j = true)).card = k - 1 := by
    intro x
    set rest := (Finset.univ.erase i).filter (fun j => x j = true) with hrest_def
    have hw_split : ∀ y : Fin r → Bool,
        hammingWeight y = ((Finset.univ.erase i).filter (fun j => y j = true)).card +
          if y i = true then 1 else 0 := by
      intro y
      unfold hammingWeight
      have h1 : (Finset.univ : Finset (Fin r)) = insert i (Finset.univ.erase i) :=
        (insert_erase (mem_univ i)).symm
      conv_lhs => rw [h1, Finset.filter_insert]
      split_ifs with hy
      · rw [Finset.card_insert_of_notMem (fun h => notMem_erase i Finset.univ (mem_filter.mp h).1)]
      · rfl
    have hrest_flip :
        (Finset.univ.erase i).filter (fun j => flipCoord x i j = true) = rest := by
      rw [hrest_def]
      refine Finset.filter_congr fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [flipCoord, Function.update_of_ne hne]
    have hw_x := hw_split x
    rw [← hrest_def] at hw_x
    have hw_fx := hw_split (flipCoord x i)
    rw [hrest_flip] at hw_fx
    have hfi : flipCoord x i i = !x i := by
      unfold flipCoord; exact Function.update_self i (!x i) x
    rw [hfi] at hw_fx
    unfold symThreshold
    cases hxi : x i <;> simp only [hxi, Bool.not_false, Bool.not_true, ↓reduceIte,
      Bool.false_eq_true, add_zero] at hw_x hw_fx <;>
      simp only [hw_x, hw_fx, ne_eq, decide_eq_decide] <;> omega
  have hsum_card :
      (∑ x : Fin r → Bool, if symThreshold r k x ≠ symThreshold r k (flipCoord x i) then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun x : Fin r → Bool =>
          ((Finset.univ.erase i).filter (fun j => x j = true)).card = k - 1)).card : ℝ) := by
    rw [Finset.sum_boole]
    congr 2
    ext x
    simp [hiff x]
  rw [hsum_card]
  -- Count vectors x whose restriction to univ.erase i has weight k - 1: equals 2 * C(r - 1, k - 1)
  have hcard :
      (Finset.univ.filter (fun x : Fin r → Bool =>
        ((Finset.univ.erase i).filter (fun j => x j = true)).card = k - 1)).card =
        2 * Nat.choose (r - 1) (k - 1) := by
    have hprod :
        (Finset.univ.filter (fun x : Fin r → Bool =>
          ((Finset.univ.erase i).filter (fun j => x j = true)).card = k - 1)).card =
        ((Finset.univ : Finset Bool) ×ˢ ((Finset.univ.erase i).powersetCard (k - 1))).card := by
      refine Finset.card_bij
        (fun x _ => (x i, (Finset.univ.erase i).filter (fun j => x j = true))) ?_ ?_ ?_
      · intro x hx
        rw [mem_filter] at hx
        rw [mem_product, mem_powersetCard]
        exact ⟨mem_univ _, filter_subset _ _, hx.2⟩
      · intro x₁ _ x₂ _ heq
        have h1 : x₁ i = x₂ i := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        funext j
        by_cases hji : j = i
        · subst hji; exact h1
        · have hiff2 : x₁ j = true ↔ x₂ j = true := by
            have := congrArg (fun S => j ∈ S) h2
            simpa [mem_filter, mem_erase, hji] using this
          cases hx1 : x₁ j <;> cases hx2 : x₂ j <;> simp_all
      · intro p hp
        rw [mem_product, mem_powersetCard] at hp
        rcases hp with ⟨_, hSsub, hScard⟩
        refine ⟨fun j => if j = i then p.1 else decide (j ∈ p.2), ?_, ?_⟩
        · rw [mem_filter]
          refine ⟨mem_univ _, ?_⟩
          have heq : (Finset.univ.erase i).filter (fun j => (if j = i then p.1 else decide (j ∈ p.2)) = true) = p.2 := by
            ext j
            simp only [mem_filter, mem_erase]
            constructor
            · rintro ⟨⟨hne, _⟩, hj⟩
              simp [hne] at hj
              exact hj
            · intro hj
              have hne : j ≠ i := (mem_erase.mp (hSsub hj)).1
              exact ⟨⟨hne, mem_univ j⟩, by simp [hne, hj]⟩
          rw [heq, hScard]
        · ext
          · simp
          · simp only [mem_filter, mem_erase]
            constructor
            · rintro ⟨⟨hne, _⟩, hj⟩
              simp [hne] at hj
              exact hj
            · intro hj
              have hne : _ ≠ i := (mem_erase.mp (hSsub hj)).1
              exact ⟨⟨hne, mem_univ _⟩, by simp [hne, hj]⟩
    rw [hprod, card_product, card_powersetCard, card_erase_of_mem (mem_univ i), card_fin]
    simp
  rw [hcard]
  have h2pow : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
    have : r = (r - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  push_cast
  rw [h2pow]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (r - 1) := by positivity
  field_simp [h2pos.ne']

/-- Exact formula for total flip-influence of `symThreshold r k` for `1 ≤ k ≤ r`. -/
private lemma totalInfluence_symThreshold {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    totalInfluence (symThreshold r k) =
      (r : ℝ) * ((Nat.choose (r - 1) (k - 1) : ℕ) : ℝ) / (2 : ℝ) ^ (r - 1) := by
  unfold totalInfluence
  have : ∀ i : Fin r, coordInfluence (symThreshold r k) i =
      ((Nat.choose (r - 1) (k - 1) : ℕ) : ℝ) / (2 : ℝ) ^ (r - 1) :=
    fun i => coordInfluence_symThreshold hk1 hkr i
  simp [this, mul_div_assoc]

/-- Fiberwise variance-to-influence bound on `Bool^r` (`r ≥ 1`, any `k : ℕ`):
```
2 * q * (1 - q) ≤ (3 / Real.sqrt r) * I_flip(symThreshold r k)
```
where `q = Pr_{u ~ Unif(Bool^r)}[symThreshold r k u = true]`. -/
theorem symThreshold_var_le_influence {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    let q : ℝ := ((2 : ℝ) ^ r)⁻¹ * ∑ u : Fin r → Bool, if symThreshold r k u = true then 1 else 0
    2 * q * (1 - q) ≤ (3 / Real.sqrt r) * totalInfluence (symThreshold r k) := by
  intro q
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < r))
  have hI_nn : 0 ≤ totalInfluence (symThreshold r k) := by
    unfold totalInfluence coordInfluence
    refine Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => ?_)
    split_ifs <;> norm_num
  -- Degenerate cases: k = 0 (q = 1) or k > r (q = 0)
  by_cases hk0 : k = 0
  · subst hk0
    have hq1 : q = 1 := by
      dsimp only [q, symThreshold]
      simp [Fintype.card_bool, Fintype.card_fin]
    rw [hq1]
    have : 2 * (1 : ℝ) * (1 - 1) = 0 := by ring
    rw [this]
    positivity
  by_cases hkr : r < k
  · have hq0 : q = 0 := by
      dsimp only [q, symThreshold]
      have hnone : ∀ u : Fin r → Bool, ¬ (k ≤ hammingWeight u) := fun u => by
        have hle : hammingWeight u ≤ r := by
          unfold hammingWeight
          calc (Finset.univ.filter (fun j => u j = true)).card
              ≤ (Finset.univ : Finset (Fin r)).card := card_filter_le _ _
            _ = r := card_fin r
        omega
      simp [hnone]
    rw [hq0]
    have : 2 * (0 : ℝ) * (1 - 0) = 0 := by ring
    rw [this]
    positivity
  -- Nontrivial case: 1 ≤ k ≤ r
  have hk1 : 1 ≤ k := by omega
  have hkr' : k ≤ r := by omega
  set k' := k - 1 with hk'_def
  -- Compute 1 - q = (∑_{j=0}^{k'} C(r, j)) / 2^r and q = (∑_{j=k}^{r} C(r, j)) / 2^r
  have h1mq : 1 - q = ((2 : ℝ) ^ r)⁻¹ * ∑ j ∈ Finset.range (k' + 1), ((Nat.choose r j : ℕ) : ℝ) := by
    have hsum_all : (∑ u : Fin r → Bool, (1 : ℝ)) = (2 : ℝ) ^ r := by
      simp [Fintype.card_bool, Fintype.card_fin]
    have hcomp :
        (2 : ℝ) ^ r - ∑ u : Fin r → Bool, (if symThreshold r k u = true then (1 : ℝ) else 0) =
        ∑ u : Fin r → Bool, (if hammingWeight u < k then (1 : ℝ) else 0) := by
      rw [← hsum_all, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold symThreshold
      by_cases h : k ≤ hammingWeight u
      · have hnot : ¬ hammingWeight u < k := by omega
        simp [h, hnot]
      · have hlt : hammingWeight u < k := by omega
        simp [h, hlt]
    have hcount :
        ∑ u : Fin r → Bool, (if hammingWeight u < k then (1 : ℝ) else 0) =
          ∑ j ∈ Finset.range (k' + 1), ((Nat.choose r j : ℕ) : ℝ) := by
      have hk_eq : k' + 1 = k := by omega
      rw [hk_eq]
      have hcard_lt :
          (Finset.univ.filter (fun u : Fin r → Bool => hammingWeight u < k)).card =
          ∑ j ∈ Finset.range k, (Finset.univ.filter (fun u : Fin r → Bool => hammingWeight u = j)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext u; simp
        · intro i _ j _ hij
          rw [Function.onFun, Finset.disjoint_left]
          intro u hu1 hu2
          exact hij ((mem_filter.mp hu1).2.symm.trans (mem_filter.mp hu2).2)
      rw [Finset.sum_boole]
      exact_mod_cast (by
        rw [hcard_lt]
        refine Finset.sum_congr rfl fun j _ => card_hammingWeight_eq r j)
    dsimp only [q]
    have h1 : (1 : ℝ) - ((2 : ℝ) ^ r)⁻¹ *
        ∑ u : Fin r → Bool, (if symThreshold r k u = true then (1 : ℝ) else 0) =
      ((2 : ℝ) ^ r)⁻¹ *
        ((2 : ℝ) ^ r - ∑ u : Fin r → Bool, (if symThreshold r k u = true then (1 : ℝ) else 0)) := by
      field_simp [h2r_pos.ne']
    rw [h1, hcomp, hcount]
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => by split_ifs <;> norm_num)
  have hq_le1 : q ≤ 1 := by
    have : 0 ≤ 1 - q := by
      rw [h1mq]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    linarith
  have hI_eq := totalInfluence_symThreshold hk1 hkr'
  have h2pow : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
    have : r = (r - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  -- Helper identity: r * C(r - 1, a) = (r - a) * C(r, a) for a < r
  have hchoose_mul_id : ∀ a : ℕ, a < r → r * Nat.choose (r - 1) a = (r - a) * Nat.choose r a := by
    intro a ha
    cases a with
    | zero => simp
    | succ m =>
      have hr_eq : r = (r - 1) + 1 := by omega
      have hpas : Nat.choose r (m + 1) = Nat.choose (r - 1) m + Nat.choose (r - 1) (m + 1) := by
        conv_lhs => rw [hr_eq, Nat.choose_succ_succ]
      have hsucc := Nat.choose_succ_right_eq (r - 1) m
      have hsub : r - (m + 1) = r - 1 - m := by omega
      rw [hsub, hpas, mul_add]
      have hmul_comm : (r - 1 - m) * Nat.choose (r - 1) m = (m + 1) * Nat.choose (r - 1) (m + 1) := by
        linarith
      rw [hmul_comm]
      have hadd : m + 1 + (r - 1 - m) = r := by omega
      calc r * Nat.choose (r - 1) (m + 1)
          = (m + 1 + (r - 1 - m)) * Nat.choose (r - 1) (m + 1) := by rw [hadd]
        _ = (m + 1) * Nat.choose (r - 1) (m + 1) + (r - 1 - m) * Nat.choose (r - 1) (m + 1) := by ring
  -- Split into 2 * k' + 1 ≤ r vs 2 * k' + 1 > r (symmetry)
  by_cases hhalf : 2 * k' + 1 ≤ r
  · -- Lower half: bound 2 q (1 - q) ≤ 2 (1 - q)
    have hbin_id : r * Nat.choose (r - 1) k' = (r - k') * Nat.choose r k' :=
      hchoose_mul_id k' (by omega)
    have hI_lower : ((r : ℝ) + 1) * ((Nat.choose r k' : ℕ) : ℝ) / (2 : ℝ) ^ r ≤
        totalInfluence (symThreshold r k) := by
      rw [hI_eq, ← hk'_def]
      have hbin_real : (r : ℝ) * ((Nat.choose (r - 1) k' : ℕ) : ℝ) =
          ((r - k' : ℕ) : ℝ) * ((Nat.choose r k' : ℕ) : ℝ) := by exact_mod_cast hbin_id
      have hge : (r : ℝ) + 1 ≤ 2 * ((r - k' : ℕ) : ℝ) := by
        have : r + 1 ≤ 2 * (r - k') := by omega
        exact_mod_cast this
      rw [h2pow]
      have h2rm1_pos : (0 : ℝ) < (2 : ℝ) ^ (r - 1) := by positivity
      have heq : (r : ℝ) * ((Nat.choose (r - 1) k' : ℕ) : ℝ) / (2 : ℝ) ^ (r - 1) =
          2 * ((r - k' : ℕ) : ℝ) * ((Nat.choose r k' : ℕ) : ℝ) / (2 * (2 : ℝ) ^ (r - 1)) := by
        rw [hbin_real]; field_simp [h2rm1_pos.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hge (by positivity)) (by positivity)
    have htail := binom_lower_tail_sum_le hr hhalf
    calc 2 * q * (1 - q)
        ≤ 2 * 1 * (1 - q) := by nlinarith [h1mq, hq_le1, show 0 ≤ 1 - q by linarith]
      _ = 2 * ((2 : ℝ) ^ r)⁻¹ * ∑ j ∈ Finset.range (k' + 1), ((Nat.choose r j : ℕ) : ℝ) := by
          rw [h1mq]; ring
      _ ≤ 2 * ((2 : ℝ) ^ r)⁻¹ * ((3 / 2 : ℝ) * ((r : ℝ) + 1) / Real.sqrt r * ((Nat.choose r k' : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ = (3 / Real.sqrt r) * (((r : ℝ) + 1) * ((Nat.choose r k' : ℕ) : ℝ) / (2 : ℝ) ^ r) := by ring
      _ ≤ (3 / Real.sqrt r) * totalInfluence (symThreshold r k) :=
          mul_le_mul_of_nonneg_left hI_lower (by positivity)
  · -- Upper half: 2 * k' + 1 > r; set l' = r - 1 - k', so 2 * l' + 1 ≤ r
    set l' := r - 1 - k' with hl'_def
    have hl'_half : 2 * l' + 1 ≤ r := by omega
    -- Show q = (∑_{j=0}^{l'} C(r, j)) / 2^r via C(r, r - j) = C(r, j)
    have hq_tail : q = ((2 : ℝ) ^ r)⁻¹ * ∑ j ∈ Finset.range (l' + 1), ((Nat.choose r j : ℕ) : ℝ) := by
      have hsum_binom : ∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℕ) : ℝ) = (2 : ℝ) ^ r := by
        exact_mod_cast Nat.sum_range_choose r
      have hsplit_r :
          ∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℕ) : ℝ) =
          ∑ j ∈ Finset.range (k' + 1), ((Nat.choose r j : ℕ) : ℝ) +
          ∑ j ∈ Finset.range (l' + 1), ((Nat.choose r j : ℕ) : ℝ) := by
        have hlen : (k' + 1) + (l' + 1) = r + 1 := by omega
        conv_lhs => rw [← hlen, Finset.sum_range_add]
        congr 1
        refine Finset.sum_nbij' (fun j => l' - j) (fun j => l' - j) ?_ ?_ ?_ ?_ ?_
        · intro j hj; rw [mem_range] at hj ⊢; omega
        · intro j hj; rw [mem_range] at hj ⊢; omega
        · intro j hj; rw [mem_range] at hj; omega
        · intro j hj; rw [mem_range] at hj; omega
        · intro j hj
          rw [mem_range] at hj
          have heq_idx : k' + 1 + j = r - (l' - j) := by omega
          rw [heq_idx, Nat.choose_symm (by omega : l' - j ≤ r)]
      have h1 : q = 1 - (1 - q) := by ring
      rw [h1, h1mq]
      have h2 : (1 : ℝ) - ((2 : ℝ) ^ r)⁻¹ * ∑ j ∈ Finset.range (k' + 1), ((Nat.choose r j : ℕ) : ℝ) =
          ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ r - ∑ j ∈ Finset.range (k' + 1), ((Nat.choose r j : ℕ) : ℝ)) := by
        field_simp [h2r_pos.ne']
      rw [h2, ← hsum_binom, hsplit_r]
      ring
    -- Also C(r - 1, k') = C(r - 1, l')
    have hchoose_sym : Nat.choose (r - 1) k' = Nat.choose (r - 1) l' := by
      have : r - 1 - k' = l' := rfl
      rw [← this, Nat.choose_symm (by omega : k' ≤ r - 1)]
    have hbin_id : r * Nat.choose (r - 1) l' = (r - l') * Nat.choose r l' :=
      hchoose_mul_id l' (by omega)
    have hI_lower : ((r : ℝ) + 1) * ((Nat.choose r l' : ℕ) : ℝ) / (2 : ℝ) ^ r ≤
        totalInfluence (symThreshold r k) := by
      rw [hI_eq, ← hk'_def, hchoose_sym]
      have hbin_real : (r : ℝ) * ((Nat.choose (r - 1) l' : ℕ) : ℝ) =
          ((r - l' : ℕ) : ℝ) * ((Nat.choose r l' : ℕ) : ℝ) := by exact_mod_cast hbin_id
      have hge : (r : ℝ) + 1 ≤ 2 * ((r - l' : ℕ) : ℝ) := by
        have : r + 1 ≤ 2 * (r - l') := by omega
        exact_mod_cast this
      rw [h2pow]
      have h2rm1_pos : (0 : ℝ) < (2 : ℝ) ^ (r - 1) := by positivity
      have heq : (r : ℝ) * ((Nat.choose (r - 1) l' : ℕ) : ℝ) / (2 : ℝ) ^ (r - 1) =
          2 * ((r - l' : ℕ) : ℝ) * ((Nat.choose r l' : ℕ) : ℝ) / (2 * (2 : ℝ) ^ (r - 1)) := by
        rw [hbin_real]; field_simp [h2rm1_pos.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hge (by positivity)) (by positivity)
    have htail := binom_lower_tail_sum_le hr hl'_half
    calc 2 * q * (1 - q)
        ≤ 2 * q * 1 := by nlinarith [hq_nn]
      _ = 2 * ((2 : ℝ) ^ r)⁻¹ * ∑ j ∈ Finset.range (l' + 1), ((Nat.choose r j : ℕ) : ℝ) := by
          rw [hq_tail]; ring
      _ ≤ 2 * ((2 : ℝ) ^ r)⁻¹ * ((3 / 2 : ℝ) * ((r : ℝ) + 1) / Real.sqrt r * ((Nat.choose r l' : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ = (3 / Real.sqrt r) * (((r : ℝ) + 1) * ((Nat.choose r l' : ℕ) : ℝ) / (2 : ℝ) ^ r) := by ring
      _ ≤ (3 / Real.sqrt r) * totalInfluence (symThreshold r k) :=
          mul_le_mul_of_nonneg_left hI_lower (by positivity)

/-! ### Part 3: Resampling Decomposition & Binomial Moment Identities -/

/-- Exact subcube-resampling expansion of the product noise kernel. -/
private lemma noise_kernel_resampling {M : ℕ} (δ : ℝ) (x y : Fin M → Bool) :
    (∏ j : Fin M, if y j = x j then (1 - δ) else δ) =
      ∑ R : Finset (Fin M),
        (2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) *
          ((2 : ℝ) ^ R.card)⁻¹ * (if ∀ j ∉ R, y j = x j then (1 : ℝ) else 0) := by
  have hfactor : ∀ j : Fin M,
      (if y j = x j then (1 - δ) else δ) =
        (2 * δ * (2 : ℝ)⁻¹) + ((1 - 2 * δ) * if y j = x j then (1 : ℝ) else 0) := by
    intro j
    split_ifs <;> ring
  simp_rw [hfactor, Finset.prod_add]
  refine Finset.sum_congr rfl fun R _ => ?_
  have hcard_compl : (Finset.univ \ R).card = M - R.card := by
    rw [Finset.card_sdiff_of_subset (subset_univ R), Finset.card_fin]
  have hprod1 : (∏ _j ∈ R, (2 * δ * (2 : ℝ)⁻¹)) = (2 * δ) ^ R.card * ((2 : ℝ) ^ R.card)⁻¹ := by
    rw [Finset.prod_const, mul_pow, inv_pow]
  have hprod2 :
      (∏ j ∈ Finset.univ \ R, ((1 - 2 * δ) * if y j = x j then (1 : ℝ) else 0)) =
        (1 - 2 * δ) ^ (M - R.card) * (if ∀ j ∉ R, y j = x j then (1 : ℝ) else 0) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_compl]
    congr 1
    by_cases hall : ∀ j ∉ R, y j = x j
    · rw [if_pos hall]
      refine Finset.prod_eq_one fun j hj => ?_
      rw [if_pos (hall j (mem_sdiff.mp hj).2)]
    · rw [if_neg hall]
      push Not at hall
      rcases hall with ⟨j, hjR, hjne⟩
      refine Finset.prod_eq_zero (mem_sdiff.mpr ⟨mem_univ j, hjR⟩) ?_
      rw [if_neg hjne]
  rw [hprod1, hprod2]
  ring

/-- Binomial probability weights sum to `1`. -/
private lemma sum_binom_weights (M : ℕ) (p : ℝ) :
    ∑ R : Finset (Fin M), p ^ R.card * (1 - p) ^ (M - R.card) = 1 := by
  have h := Finset.prod_add (s := (Finset.univ : Finset (Fin M)))
    (f := fun _ => p) (g := fun _ => 1 - p)
  have hlhs : ∏ _j : Fin M, (p + (1 - p)) = (1 : ℝ) := by simp
  rw [hlhs] at h
  conv_rhs => rw [h]
  have hpowerset : (Finset.univ : Finset (Finset (Fin M))) = (Finset.univ : Finset (Fin M)).powerset := by
    ext R; simp
  rw [hpowerset]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Finset.prod_const, Finset.prod_const,
    Finset.card_sdiff_of_subset (subset_univ R), Finset.card_fin]

/-- Expected subset size under `Bin(M, p)` is `p * M`. -/
private lemma sum_binom_weights_card (M : ℕ) (p : ℝ) :
    ∑ R : Finset (Fin M), p ^ R.card * (1 - p) ^ (M - R.card) * (R.card : ℝ) = p * (M : ℝ) := by
  have hrewrite :
      ∑ R : Finset (Fin M), p ^ R.card * (1 - p) ^ (M - R.card) * (R.card : ℝ) =
      ∑ i : Fin M, ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin M) => i ∈ R),
        p ^ R.card * (1 - p) ^ (M - R.card) := by
    have h1 : ∀ R : Finset (Fin M),
        p ^ R.card * (1 - p) ^ (M - R.card) * (R.card : ℝ) =
        ∑ i : Fin M, if i ∈ R then p ^ R.card * (1 - p) ^ (M - R.card) else 0 := by
      intro R
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
  rw [hrewrite]
  have hper_i : ∀ i : Fin M,
      ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin M) => i ∈ R),
        p ^ R.card * (1 - p) ^ (M - R.card) = p := by
    intro i
    -- Biject {R | i ∈ R} with subsets of univ.erase i
    have hbij :
        ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin M) => i ∈ R),
          p ^ R.card * (1 - p) ^ (M - R.card) =
        p * ∑ S ∈ (Finset.univ.erase i).powerset,
          p ^ S.card * (1 - p) ^ ((M - 1) - S.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun R => R.erase i) (fun S => insert i S) ?_ ?_ ?_ ?_ ?_
      · intro R hR
        rw [mem_powerset]
        exact erase_subset_erase i (subset_univ R)
      · intro S hS
        rw [mem_filter]
        exact ⟨mem_univ _, mem_insert_self i S⟩
      · intro R hR
        exact insert_erase (mem_filter.mp hR).2
      · intro S hS
        have hiS : i ∉ S := fun h => notMem_erase i Finset.univ (mem_powerset.mp hS h)
        exact erase_insert hiS
      · intro R hR
        have hiR : i ∈ R := (mem_filter.mp hR).2
        have hcardR : 1 ≤ R.card := card_pos.mpr ⟨i, hiR⟩
        have hRle : R.card ≤ M := by
          calc R.card ≤ (Finset.univ : Finset (Fin M)).card := card_le_univ R
            _ = M := card_fin M
        have hcardE : (R.erase i).card = R.card - 1 := card_erase_of_mem hiR
        have hsub : M - 1 - (R.card - 1) = M - R.card := by omega
        rw [hcardE, hsub]
        have hpow : p ^ R.card = p * p ^ (R.card - 1) := by
          conv_lhs => rw [show R.card = (R.card - 1) + 1 by omega, pow_succ]
          ring
        rw [hpow]; ring
    rw [hbij]
    have hsum1 :
        ∑ S ∈ (Finset.univ.erase i).powerset, p ^ S.card * (1 - p) ^ ((M - 1) - S.card) = 1 := by
      have h := Finset.prod_add (s := Finset.univ.erase i)
        (f := fun _ => p) (g := fun _ => 1 - p)
      have hlhs : ∏ _j ∈ Finset.univ.erase i, (p + (1 - p)) = (1 : ℝ) := by simp
      rw [hlhs] at h
      conv_rhs => rw [h]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hcard_e : (Finset.univ.erase i).card = M - 1 := by
        rw [card_erase_of_mem (mem_univ i), card_fin]
      rw [Finset.prod_const, Finset.prod_const,
        Finset.card_sdiff_of_subset (mem_powerset.mp hS), hcard_e]
    rw [hsum1, mul_one]
  simp [hper_i, mul_comm]

/-! ### Part 4: Fiber Restriction and Main Theorem -/

/-- Reconstruct a full vector in `Fin M → Bool` from an external assignment `z` on `Rᶜ`
and an internal assignment `u` on `Fin R.card` via the order-preserving bijection `R.orderEmbOfFin`. -/
private def mergeFiber {M : ℕ} (R : Finset (Fin M))
    (z : {j : Fin M // j ∉ R} → Bool) (u : Fin R.card → Bool) (j : Fin M) : Bool :=
  if hj : j ∈ R then
    u ((R.orderIsoOfFin rfl).symm ⟨j, hj⟩)
  else
    z ⟨j, hj⟩

/-- Equivalence between `Fin M → Bool` and `({j // j ∉ R} → Bool) × (Fin R.card → Bool)`. -/
private def splitCubeEquiv {M : ℕ} (R : Finset (Fin M)) :
    (Fin M → Bool) ≃ ({j : Fin M // j ∉ R} → Bool) × (Fin R.card → Bool) where
  toFun x := (fun j => x j.1, fun t => x ((R.orderIsoOfFin rfl) t).1)
  invFun p := mergeFiber R p.1 p.2
  left_inv x := by
    funext j
    dsimp only [mergeFiber]
    split_ifs with hj
    · have h := (R.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩
      exact congrArg (fun a : {x // x ∈ R} => x a.1) h
    · rfl
  right_inv p := by
    rcases p with ⟨z, u⟩
    ext j
    · simp [mergeFiber, j.2]
    · simp only [mergeFiber, Finset.coe_mem, ↓reduceDIte]
      have h := (R.orderIsoOfFin rfl).symm_apply_apply j
      exact congrArg u h

/-- On a fixed fiber `(R, z)`, `symThreshold M k (mergeFiber R z u)` is a symmetric threshold
function on `Fin R.card → Bool` with shifted threshold `k - w(z)`. -/
private lemma symThreshold_mergeFiber {M k : ℕ} (R : Finset (Fin M))
    (z : {j : Fin M // j ∉ R} → Bool) (u : Fin R.card → Bool) :
    symThreshold M k (mergeFiber R z u) =
      symThreshold R.card (k - (Finset.univ.filter (fun j : {j : Fin M // j ∉ R} => z j = true)).card) u := by
  unfold symThreshold
  -- Split hammingWeight (mergeFiber R z u) = weight(z) + weight(u)
  have hw :
      hammingWeight (mergeFiber R z u) =
        (Finset.univ.filter (fun j : {j : Fin M // j ∉ R} => z j = true)).card + hammingWeight u := by
    unfold hammingWeight
    have hdisj : Disjoint
        (R.filter (fun j => mergeFiber R z u j = true))
        ((Finset.univ \ R).filter (fun j => mergeFiber R z u j = true)) :=
      Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff_self_right
    have hunion :
        Finset.univ.filter (fun j => mergeFiber R z u j = true) =
        R.filter (fun j => mergeFiber R z u j = true) ∪
          (Finset.univ \ R).filter (fun j => mergeFiber R z u j = true) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
      tauto
    rw [hunion, Finset.card_union_of_disjoint hdisj, add_comm]
    congr 1
    · -- Match (univ \ R).filter with {j // j ∉ R}.filter
      refine Finset.card_bij (fun j hj => ⟨j, (mem_sdiff.mp (mem_filter.mp hj).1).2⟩) ?_ ?_ ?_
      · intro j hj
        rw [mem_filter] at hj ⊢
        refine ⟨mem_univ _, ?_⟩
        have hnot : j ∉ R := (mem_sdiff.mp hj.1).2
        simpa [mergeFiber, hnot] using hj.2
      · intro j₁ _ j₂ _ heq
        exact congrArg Subtype.val heq
      · intro ⟨j, hjR⟩ hj
        rw [mem_filter] at hj
        refine ⟨j, ?_, rfl⟩
        rw [mem_filter, mem_sdiff]
        exact ⟨⟨mem_univ j, hjR⟩, by simpa [mergeFiber, hjR] using hj.2⟩
    · -- Match R.filter with Fin R.card.filter
      refine Finset.card_bij
        (fun j hj => (R.orderIsoOfFin rfl).symm ⟨j, (mem_filter.mp hj).1⟩) ?_ ?_ ?_
      · intro j hj
        rw [mem_filter] at hj ⊢
        refine ⟨mem_univ _, ?_⟩
        simpa [mergeFiber, hj.1] using hj.2
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 : (⟨j₁, (mem_filter.mp hj₁).1⟩ : {x // x ∈ R}) = ⟨j₂, (mem_filter.mp hj₂).1⟩ :=
          (R.orderIsoOfFin rfl).symm.injective heq
        exact congrArg Subtype.val h1
      · intro t ht
        rw [mem_filter] at ht
        set a := (R.orderIsoOfFin rfl) t
        refine ⟨a.1, ?_, ?_⟩
        · rw [mem_filter]
          refine ⟨a.2, ?_⟩
          simp only [mergeFiber, a.2, ↓reduceDIte]
          have hsym : (R.orderIsoOfFin rfl).symm ⟨a.1, a.2⟩ = t :=
            (R.orderIsoOfFin rfl).symm_apply_apply t
          rw [hsym]
          exact ht.2
        · exact (R.orderIsoOfFin rfl).symm_apply_apply t
  rw [hw]
  simp only [decide_eq_decide]
  omega

/-- Fiber-averaged total influence equals `(|R| / M) * I_flip(h)` for any symmetric threshold `h`. -/
private lemma fiber_avg_totalInfluence {M k : ℕ} (hM : 1 ≤ M) (R : Finset (Fin M)) :
    ((2 : ℝ) ^ (M - R.card))⁻¹ *
      ∑ z : {j : Fin M // j ∉ R} → Bool,
        totalInfluence (fun u : Fin R.card → Bool => symThreshold M k (mergeFiber R z u)) =
      ((R.card : ℝ) / (M : ℝ)) * totalInfluence (symThreshold M k) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  -- First show LHS = ∑_{t : Fin R.card} coordInfluence (symThreshold M k) (R.orderIsoOfFin rfl t).1
  have hcard_compl : Fintype.card {j : Fin M // j ∉ R} = M - R.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hpow_mul : (2 : ℝ) ^ (M - R.card) * (2 : ℝ) ^ R.card = (2 : ℝ) ^ M := by
    rw [← pow_add]
    congr 1
    have hle : R.card ≤ M := by
      calc R.card ≤ (Finset.univ : Finset (Fin M)).card := card_le_univ R
        _ = M := card_fin M
    omega
  have hlhs_sum :
      ((2 : ℝ) ^ (M - R.card))⁻¹ *
        ∑ z : {j : Fin M // j ∉ R} → Bool,
          totalInfluence (fun u : Fin R.card → Bool => symThreshold M k (mergeFiber R z u)) =
      ∑ t : Fin R.card, coordInfluence (symThreshold M k) ((R.orderIsoOfFin rfl) t).1 := by
    unfold totalInfluence coordInfluence
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, ← mul_assoc, ← mul_inv, hpow_mul]
    congr 1
    -- Re-index ∑ z, ∑ u to ∑ x via splitCubeEquiv R
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (splitCubeEquiv R).symm _ _ fun p => ?_
    rcases p with ⟨z, u⟩
    set i := ((R.orderIsoOfFin rfl) t).1
    have hflip :
        mergeFiber R z (flipCoord u t) = flipCoord (mergeFiber R z u) i := by
      funext j
      unfold mergeFiber flipCoord
      by_cases hjR : j ∈ R
      · by_cases hji : j = i
        · subst hji
          simp only [hjR, ↓reduceDIte, Function.update_self]
          have hsym : (R.orderIsoOfFin rfl).symm ⟨((R.orderIsoOfFin rfl) t).1, hjR⟩ = t :=
            (R.orderIsoOfFin rfl).symm_apply_apply t
          rw [hsym, Function.update_self]
        · simp only [hjR, ↓reduceDIte, Function.update_of_ne hji]
          have hne : (R.orderIsoOfFin rfl).symm ⟨j, hjR⟩ ≠ t := by
            intro heq
            have h1 := congrArg (fun s => ((R.orderIsoOfFin rfl) s).1) heq
            simp only [OrderIso.apply_symm_apply] at h1
            exact hji h1
          rw [Function.update_of_ne hne]
      · have hji : j ≠ i := fun h => hjR (h ▸ ((R.orderIsoOfFin rfl) t).2)
        simp only [hjR, ↓reduceDIte, Function.update_of_ne hji]
    dsimp only [splitCubeEquiv, Equiv.coe_fn_symm_mk]
    simp only [hflip]
    rfl
  rw [hlhs_sum]
  -- Now use symmetry: coordInfluence (symThreshold M k) i is independent of i
  by_cases hk1 : 1 ≤ k ∧ k ≤ M
  · have hconst : ∀ i : Fin M,
        coordInfluence (symThreshold M k) i =
          totalInfluence (symThreshold M k) / (M : ℝ) := by
      intro i
      rw [coordInfluence_symThreshold hk1.1 hk1.2 i, totalInfluence_symThreshold hk1.1 hk1.2]
      field_simp [hM_pos.ne']
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  · -- Degenerate k = 0 or k > M: all coordinate influences are 0
    have hzero : ∀ i : Fin M, coordInfluence (symThreshold M k) i = 0 := by
      intro i
      unfold coordInfluence
      have hall : ∀ x : Fin M → Bool, symThreshold M k x = symThreshold M k (flipCoord x i) := by
        intro x
        unfold symThreshold
        by_cases hk0 : k = 0
        · simp [hk0]
        · have hkgt : M < k := by omega
          have h1 : ¬ k ≤ hammingWeight x := by
            have : hammingWeight x ≤ M := by
              unfold hammingWeight
              calc (Finset.univ.filter (fun j => x j = true)).card
                  ≤ (Finset.univ : Finset (Fin M)).card := card_filter_le _ _
                _ = M := card_fin M
            omega
          have h2 : ¬ k ≤ hammingWeight (flipCoord x i) := by
            have : hammingWeight (flipCoord x i) ≤ M := by
              unfold hammingWeight
              calc (Finset.univ.filter (fun j => flipCoord x i j = true)).card
                  ≤ (Finset.univ : Finset (Fin M)).card := card_filter_le _ _
                _ = M := card_fin M
            omega
          simp [h1, h2]
      have hterm0 : ∀ x : Fin M → Bool,
          (if symThreshold M k x ≠ symThreshold M k (flipCoord x i) then (1 : ℝ) else 0) = 0 :=
        fun x => if_neg (not_not.mpr (hall x))
      simp [hterm0]
    have htot0 : totalInfluence (symThreshold M k) = 0 := by
      unfold totalInfluence; simp [hzero]
    simp [hzero, htot0]

/-- **Biased Symmetric-Threshold Peres Noise-Sensitivity Lemma:**
For every `M ≥ 1`, every threshold `k : ℕ`, and every noise rate `δ ∈ [0, 1/2]`,
the monotone symmetric threshold function `h = symThreshold M k` on `Bool^M` satisfies
```
NS_δ(h) ≤ 3 * Real.sqrt (2 * δ / M) * I_flip(h).
``` -/
theorem biased_peres_noise_sensitivity {M : ℕ} (hM : 1 ≤ M) (k : ℕ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    noiseSensitivity δ (symThreshold M k) ≤
      3 * Real.sqrt (2 * δ / (M : ℝ)) * totalInfluence (symThreshold M k) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h2δ_nn : 0 ≤ 2 * δ := by linarith
  have h1m2δ_nn : 0 ≤ 1 - 2 * δ := by linarith
  -- Step 1: Expand noiseSensitivity via resampling kernel
  have hNS_eq :
      noiseSensitivity δ (symThreshold M k) =
        ∑ R : Finset (Fin M),
          (2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) *
            (((2 : ℝ) ^ (M - R.card))⁻¹ *
              ∑ z : {j : Fin M // j ∉ R} → Bool,
                let q : ℝ := ((2 : ℝ) ^ R.card)⁻¹ *
                  ∑ u : Fin R.card → Bool,
                    if symThreshold M k (mergeFiber R z u) = true then (1 : ℝ) else 0
                2 * q * (1 - q)) := by
    unfold noiseSensitivity
    simp_rw [noise_kernel_resampling δ, Finset.sum_mul]
    conv_lhs =>
      arg 2
      arg 2
      ext x
      rw [Finset.sum_comm]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    have hRle : R.card ≤ M := by
      calc R.card ≤ (Finset.univ : Finset (Fin M)).card := card_le_univ R
        _ = M := card_fin M
    have hpow_mul : (2 : ℝ) ^ (M - R.card) * (2 : ℝ) ^ R.card = (2 : ℝ) ^ M := by
      rw [← pow_add]; congr 1; omega
    -- Pull constant weight outside ∑ x, ∑ y
    have hpull :
        ((2 : ℝ) ^ M)⁻¹ *
          ∑ x : Fin M → Bool, ∑ y : Fin M → Bool,
            (2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) * ((2 : ℝ) ^ R.card)⁻¹ *
              (if ∀ j ∉ R, y j = x j then (1 : ℝ) else 0) *
              (if symThreshold M k x ≠ symThreshold M k y then (1 : ℝ) else 0) =
        (2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) *
          (((2 : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ R.card)⁻¹ *
            ∑ x : Fin M → Bool, ∑ y : Fin M → Bool,
              if (∀ j ∉ R, y j = x j) ∧ symThreshold M k x ≠ symThreshold M k y
              then (1 : ℝ) else 0) := by
      have hinner : ∀ x y : Fin M → Bool,
          (2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) * ((2 : ℝ) ^ R.card)⁻¹ *
            (if ∀ j ∉ R, y j = x j then (1 : ℝ) else 0) *
            (if symThreshold M k x ≠ symThreshold M k y then (1 : ℝ) else 0) =
          ((2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) * ((2 : ℝ) ^ R.card)⁻¹) *
            (if (∀ j ∉ R, y j = x j) ∧ symThreshold M k x ≠ symThreshold M k y
            then (1 : ℝ) else 0) := by
        intro x y
        by_cases h1 : ∀ j ∉ R, y j = x j <;> by_cases h2 : symThreshold M k x ≠ symThreshold M k y <;>
          simp [h1, h2]
      simp_rw [hinner, ← Finset.mul_sum]
      ring
    rw [hpull]
    congr 1
    -- Re-index (x, y) via splitCubeEquiv R
    have hpair :
        ∑ x : Fin M → Bool, ∑ y : Fin M → Bool,
          (if (∀ j ∉ R, y j = x j) ∧ symThreshold M k x ≠ symThreshold M k y
          then (1 : ℝ) else 0) =
        ∑ z : {j : Fin M // j ∉ R} → Bool,
          ∑ u : Fin R.card → Bool, ∑ v : Fin R.card → Bool,
            if symThreshold M k (mergeFiber R z u) ≠ symThreshold M k (mergeFiber R z v)
            then (1 : ℝ) else 0 := by
      have hstep1 :
          ∑ x : Fin M → Bool, ∑ y : Fin M → Bool,
            (if (∀ j ∉ R, y j = x j) ∧ symThreshold M k x ≠ symThreshold M k y
            then (1 : ℝ) else 0) =
          ∑ p : ({j : Fin M // j ∉ R} → Bool) × (Fin R.card → Bool),
            ∑ q : ({j : Fin M // j ∉ R} → Bool) × (Fin R.card → Bool),
              if (∀ j ∉ R, mergeFiber R q.1 q.2 j = mergeFiber R p.1 p.2 j) ∧
                symThreshold M k (mergeFiber R p.1 p.2) ≠ symThreshold M k (mergeFiber R q.1 q.2)
              then (1 : ℝ) else 0 := by
        refine Fintype.sum_equiv (splitCubeEquiv R) _ _ fun x => ?_
        refine Fintype.sum_equiv (splitCubeEquiv R) _ _ fun y => ?_
        have hx : mergeFiber R (splitCubeEquiv R x).1 (splitCubeEquiv R x).2 = x :=
          (splitCubeEquiv R).left_inv x
        have hy : mergeFiber R (splitCubeEquiv R y).1 (splitCubeEquiv R y).2 = y :=
          (splitCubeEquiv R).left_inv y
        simp only [hx, hy]
      rw [hstep1]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ => ?_
      refine Finset.sum_congr rfl fun u _ => ?_
      have hcond : ∀ z' : {j : Fin M // j ∉ R} → Bool, ∀ v : Fin R.card → Bool,
          (∀ j ∉ R, mergeFiber R z' v j = mergeFiber R z u j) ↔ z' = z := by
        intro z' v
        constructor
        · intro hall
          funext ⟨j, hj⟩
          simpa [mergeFiber, hj] using hall j hj
        · rintro rfl j hj
          simp [mergeFiber, hj]
      simp_rw [hcond]
      rw [Finset.sum_eq_single z]
      · refine Finset.sum_congr rfl fun v _ => by simp
      · intro z' _ hne
        refine Finset.sum_eq_zero fun v _ => by simp [hne]
      · intro h; exact absurd (mem_univ z) h
    rw [hpair]
    -- Show ∑ u, ∑ v, 1_{f u ≠ f v} = 2 * (#{f = true}) * (2^r - #{f = true})
    have hvar_eq : ∀ z : {j : Fin M // j ∉ R} → Bool,
        ((2 : ℝ) ^ R.card)⁻¹ * ((2 : ℝ) ^ R.card)⁻¹ *
          (∑ u : Fin R.card → Bool, ∑ v : Fin R.card → Bool,
            if symThreshold M k (mergeFiber R z u) ≠ symThreshold M k (mergeFiber R z v)
            then (1 : ℝ) else 0) =
        let q : ℝ := ((2 : ℝ) ^ R.card)⁻¹ *
          ∑ u : Fin R.card → Bool,
            if symThreshold M k (mergeFiber R z u) = true then (1 : ℝ) else 0
        2 * q * (1 - q) := by
      intro z
      set f : (Fin R.card → Bool) → Bool := fun u => symThreshold M k (mergeFiber R z u)
      set S : ℝ := ∑ u : Fin R.card → Bool, if f u = true then (1 : ℝ) else 0
      have hcard_all : (∑ u : Fin R.card → Bool, (1 : ℝ)) = (2 : ℝ) ^ R.card := by
        simp [Fintype.card_bool, Fintype.card_fin]
      have hsum_false :
          (∑ v : Fin R.card → Bool, if f v = false then (1 : ℝ) else 0) = (2 : ℝ) ^ R.card - S := by
        have : S + ∑ v : Fin R.card → Bool, (if f v = false then (1 : ℝ) else 0) =
            ∑ u : Fin R.card → Bool, (1 : ℝ) := by
          dsimp only [S]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => by cases f u <;> simp
        linarith
      have hdouble :
          (∑ u : Fin R.card → Bool, ∑ v : Fin R.card → Bool, if f u ≠ f v then (1 : ℝ) else 0) =
            2 * S * ((2 : ℝ) ^ R.card - S) := by
        have hsplit : ∀ u v : Fin R.card → Bool,
            (if f u ≠ f v then (1 : ℝ) else 0) =
              (if f u = true then (1 : ℝ) else 0) * (if f v = false then (1 : ℝ) else 0) +
              (if f u = false then (1 : ℝ) else 0) * (if f v = true then (1 : ℝ) else 0) := by
          intro u v; cases f u <;> cases f v <;> simp
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum_false]
        dsimp only [S]
        ring
      rw [hdouble]
      have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ R.card := by positivity
      dsimp only [S]
      field_simp [h2r_pos.ne']
    rw [← hpow_mul, mul_inv]
    calc ((2 : ℝ) ^ (M - R.card))⁻¹ * ((2 : ℝ) ^ R.card)⁻¹ * ((2 : ℝ) ^ R.card)⁻¹ *
          (∑ z : {j : Fin M // j ∉ R} → Bool,
            ∑ u : Fin R.card → Bool, ∑ v : Fin R.card → Bool,
              if symThreshold M k (mergeFiber R z u) ≠ symThreshold M k (mergeFiber R z v)
              then (1 : ℝ) else 0)
        = ((2 : ℝ) ^ (M - R.card))⁻¹ *
            (∑ z : {j : Fin M // j ∉ R} → Bool,
              ((2 : ℝ) ^ R.card)⁻¹ * ((2 : ℝ) ^ R.card)⁻¹ *
                (∑ u : Fin R.card → Bool, ∑ v : Fin R.card → Bool,
                  if symThreshold M k (mergeFiber R z u) ≠ symThreshold M k (mergeFiber R z v)
                  then (1 : ℝ) else 0)) := by
            rw [← Finset.mul_sum]; ring
      _ = ((2 : ℝ) ^ (M - R.card))⁻¹ *
            (∑ z : {j : Fin M // j ∉ R} → Bool,
              let q : ℝ := ((2 : ℝ) ^ R.card)⁻¹ *
                ∑ u : Fin R.card → Bool,
                  if symThreshold M k (mergeFiber R z u) = true then (1 : ℝ) else 0
              2 * q * (1 - q)) := by
            congr 1; exact Finset.sum_congr rfl fun z _ => hvar_eq z
  rw [hNS_eq]
  -- Step 2: Apply fiberwise variance bound for every R
  have hper_R : ∀ R : Finset (Fin M),
      ((2 : ℝ) ^ (M - R.card))⁻¹ *
        ∑ z : {j : Fin M // j ∉ R} → Bool,
          (let q : ℝ := ((2 : ℝ) ^ R.card)⁻¹ *
            ∑ u : Fin R.card → Bool,
              if symThreshold M k (mergeFiber R z u) = true then (1 : ℝ) else 0
          2 * q * (1 - q)) ≤
        (3 / (M : ℝ)) * Real.sqrt (R.card : ℝ) * totalInfluence (symThreshold M k) := by
    intro R
    by_cases hR0 : R.card = 0
    · -- R = ∅: Fin 0 → Bool has a single element, so q ∈ {0, 1} and 2q(1-q) = 0
      have hzero :
          ∑ z : {j : Fin M // j ∉ R} → Bool,
            (let q : ℝ := ((2 : ℝ) ^ R.card)⁻¹ *
              ∑ u : Fin R.card → Bool,
                if symThreshold M k (mergeFiber R z u) = true then (1 : ℝ) else 0
            2 * q * (1 - q)) = 0 := by
        refine Finset.sum_eq_zero fun z _ => ?_
        have hcard1 : (Finset.univ : Finset (Fin R.card → Bool)).card = 1 := by
          simp [hR0]
        rcases Finset.card_eq_one.mp hcard1 with ⟨u₀, hu₀⟩
        dsimp only
        rw [hu₀, Finset.sum_singleton, hR0, pow_zero, inv_one, one_mul]
        split_ifs <;> ring
      rw [hzero, mul_zero, hR0, Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_mul]
    · have hR1 : 1 ≤ R.card := by omega
      have hsqrt_pos : 0 < Real.sqrt (R.card : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < R.card))
      have hfiber_le :
          ∑ z : {j : Fin M // j ∉ R} → Bool,
            (let q : ℝ := ((2 : ℝ) ^ R.card)⁻¹ *
              ∑ u : Fin R.card → Bool,
                if symThreshold M k (mergeFiber R z u) = true then (1 : ℝ) else 0
            2 * q * (1 - q)) ≤
          (3 / Real.sqrt (R.card : ℝ)) *
            ∑ z : {j : Fin M // j ∉ R} → Bool,
              totalInfluence (fun u : Fin R.card → Bool => symThreshold M k (mergeFiber R z u)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        set k' := k - (Finset.univ.filter (fun j : {j : Fin M // j ∉ R} => z j = true)).card
        have hfun : (fun u : Fin R.card → Bool => symThreshold M k (mergeFiber R z u)) =
            symThreshold R.card k' := funext (symThreshold_mergeFiber R z)
        have hpt := symThreshold_var_le_influence hR1 k'
        dsimp only at hpt ⊢
        simp_rw [symThreshold_mergeFiber R z]
        exact hpt
      have havg := fiber_avg_totalInfluence (k := k) hM R
      have hmul := mul_le_mul_of_nonneg_left hfiber_le (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ (M - R.card))⁻¹)
      have hrew :
          ((2 : ℝ) ^ (M - R.card))⁻¹ *
            ((3 / Real.sqrt (R.card : ℝ)) *
              ∑ z : {j : Fin M // j ∉ R} → Bool,
                totalInfluence (fun u : Fin R.card → Bool => symThreshold M k (mergeFiber R z u))) =
          (3 / Real.sqrt (R.card : ℝ)) *
            (((2 : ℝ) ^ (M - R.card))⁻¹ *
              ∑ z : {j : Fin M // j ∉ R} → Bool,
                totalInfluence (fun u : Fin R.card → Bool => symThreshold M k (mergeFiber R z u))) := by
        ring
      rw [hrew, havg] at hmul
      have hsimp :
          (3 / Real.sqrt (R.card : ℝ)) * (((R.card : ℝ) / (M : ℝ)) * totalInfluence (symThreshold M k)) =
            (3 / (M : ℝ)) * Real.sqrt (R.card : ℝ) * totalInfluence (symThreshold M k) := by
        have hsq : Real.sqrt (R.card : ℝ) ^ 2 = (R.card : ℝ) := Real.sq_sqrt (by positivity)
        field_simp [hsqrt_pos.ne', hM_pos.ne']
        rw [hsq]
      linarith [hmul, hsimp]
  have hsum_le :
      ∑ R : Finset (Fin M),
        (2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) *
          (((2 : ℝ) ^ (M - R.card))⁻¹ *
            ∑ z : {j : Fin M // j ∉ R} → Bool,
              let q : ℝ := ((2 : ℝ) ^ R.card)⁻¹ *
                ∑ u : Fin R.card → Bool,
                  if symThreshold M k (mergeFiber R z u) = true then (1 : ℝ) else 0
              2 * q * (1 - q)) ≤
      (3 / (M : ℝ)) * totalInfluence (symThreshold M k) *
        ∑ R : Finset (Fin M),
          (2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) * Real.sqrt (R.card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun R _ => ?_
    have hw_nn : 0 ≤ (2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) := by positivity
    have hmul := mul_le_mul_of_nonneg_left (hper_R R) hw_nn
    linarith
  -- Step 3: Cauchy–Schwarz on E[√|R|] ≤ √(2δ M)
  have hCS :
      ∑ R : Finset (Fin M),
        (2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) * Real.sqrt (R.card : ℝ) ≤
        Real.sqrt (2 * δ * (M : ℝ)) := by
    set w : Finset (Fin M) → ℝ := fun R => (2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card)
    have hw_nn : ∀ R : Finset (Fin M), 0 ≤ w R := fun R => by dsimp only [w]; positivity
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Finset (Fin M)))
      (fun R => Real.sqrt (w R)) (fun R => Real.sqrt (w R) * Real.sqrt (R.card : ℝ))
    have hleft :
        ∑ R : Finset (Fin M), Real.sqrt (w R) * (Real.sqrt (w R) * Real.sqrt (R.card : ℝ)) =
        ∑ R : Finset (Fin M), w R * Real.sqrt (R.card : ℝ) := by
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hw_nn R)]
    have hright1 : ∑ R : Finset (Fin M), (Real.sqrt (w R)) ^ 2 = 1 := by
      have : ∀ R : Finset (Fin M), (Real.sqrt (w R)) ^ 2 = w R := fun R => Real.sq_sqrt (hw_nn R)
      simp_rw [this]
      exact sum_binom_weights M (2 * δ)
    have hright2 :
        ∑ R : Finset (Fin M), (Real.sqrt (w R) * Real.sqrt (R.card : ℝ)) ^ 2 = 2 * δ * (M : ℝ) := by
      have : ∀ R : Finset (Fin M),
          (Real.sqrt (w R) * Real.sqrt (R.card : ℝ)) ^ 2 = w R * (R.card : ℝ) := fun R => by
        rw [mul_pow, Real.sq_sqrt (hw_nn R), Real.sq_sqrt (by positivity)]
      simp_rw [this]
      exact sum_binom_weights_card M (2 * δ)
    rw [hleft, hright1, hright2, one_mul] at hsq
    have hlhs_nn : 0 ≤ ∑ R : Finset (Fin M), w R * Real.sqrt (R.card : ℝ) :=
      Finset.sum_nonneg fun R _ => mul_nonneg (hw_nn R) (Real.sqrt_nonneg _)
    calc ∑ R : Finset (Fin M), w R * Real.sqrt (R.card : ℝ)
        = Real.sqrt ((∑ R : Finset (Fin M), w R * Real.sqrt (R.card : ℝ)) ^ 2) :=
            (Real.sqrt_sq hlhs_nn).symm
      _ ≤ Real.sqrt (2 * δ * (M : ℝ)) := Real.sqrt_le_sqrt hsq
  have hI_nn : 0 ≤ totalInfluence (symThreshold M k) := by
    unfold totalInfluence coordInfluence
    refine Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => ?_)
    split_ifs <;> norm_num
  have hfinal_eq :
      (3 / (M : ℝ)) * totalInfluence (symThreshold M k) * Real.sqrt (2 * δ * (M : ℝ)) =
        3 * Real.sqrt (2 * δ / (M : ℝ)) * totalInfluence (symThreshold M k) := by
    have hsqrt_div : Real.sqrt (2 * δ * (M : ℝ)) / (M : ℝ) = Real.sqrt (2 * δ / (M : ℝ)) := by
      rw [Real.sqrt_mul h2δ_nn, Real.sqrt_div h2δ_nn]
      have hsq : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt hM_pos.le
      have hsqrt_M_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
      field_simp [hM_pos.ne', hsqrt_M_pos.ne']
      rw [hsq]
    calc (3 / (M : ℝ)) * totalInfluence (symThreshold M k) * Real.sqrt (2 * δ * (M : ℝ))
        = 3 * (Real.sqrt (2 * δ * (M : ℝ)) / (M : ℝ)) * totalInfluence (symThreshold M k) := by ring
      _ = 3 * Real.sqrt (2 * δ / (M : ℝ)) * totalInfluence (symThreshold M k) := by rw [hsqrt_div]
  calc ∑ R : Finset (Fin M),
        (2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) *
          (((2 : ℝ) ^ (M - R.card))⁻¹ *
            ∑ z : {j : Fin M // j ∉ R} → Bool,
              let q : ℝ := ((2 : ℝ) ^ R.card)⁻¹ *
                ∑ u : Fin R.card → Bool,
                  if symThreshold M k (mergeFiber R z u) = true then (1 : ℝ) else 0
              2 * q * (1 - q))
      ≤ (3 / (M : ℝ)) * totalInfluence (symThreshold M k) *
          ∑ R : Finset (Fin M),
            (2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) * Real.sqrt (R.card : ℝ) := hsum_le
    _ ≤ (3 / (M : ℝ)) * totalInfluence (symThreshold M k) * Real.sqrt (2 * δ * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hCS (by positivity)
    _ = 3 * Real.sqrt (2 * δ / (M : ℝ)) * totalInfluence (symThreshold M k) := hfinal_eq

#print axioms symThreshold_var_le_influence
#print axioms biased_peres_noise_sensitivity

end Standalone.BiasedPeresNoise
