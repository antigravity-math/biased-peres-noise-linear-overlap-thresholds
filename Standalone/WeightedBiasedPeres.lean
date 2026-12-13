import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import Standalone.BiasedPeresNoise

/-!
# Universal Weighted Biased Peres Noise-Sensitivity Theorem & Monotone Derivative Domination

This file gives a complete, 100% self-contained Lean 4 formalization (zero external hypotheses,
standard axioms `[propext, Classical.choice, Quot.sound]` only) of two standalone theorems
extending `Standalone.BiasedPeresNoise`:

1. **`weighted_biased_peres_noise_sensitivity` (Theorem R2-1 — Universal Weighted Biased Peres):**
   For **every** linear threshold function `h(x) = decide (τ ≤ ∑ j, w j * pmBit (x j))` on
   `Bool^M` with arbitrary nonzero weights `w : Fin M → ℝ` and arbitrary threshold `τ : ℝ`,
   letting `η(w) := ‖w‖_∞ / ‖w‖_2`, for every noise rate `δ ∈ [0, 1/2]`:
   ```
   NS_δ(h) ≤ 8 * η(w) * √δ * I_flip(h).
   ```
   This generalizes both Peres (2004) and the symmetric-threshold bound in `Standalone.BiasedPeresNoise`.

2. **`monotone_derivative_domination` (Theorem R2-2 — 2-Line Monotone Derivative Domination):**
   For any clause `C ⊆ Fin n`, weights `w : Fin n → ℝ` with `∀ i ∈ C, 1 ≤ w i`, threshold `τ : ℝ`,
   LTF `h(x) = decide (τ ≤ ∑ i ∈ C, w i * pmBit (x i))`, and any monotone increasing nonnegative
   function `G : (Fin n → Bool) → ℝ`:
   ```
   ∑ i ∈ C, E[∂_i h(x) * G(x^{i+})] ≤ 2 * E[(∑ i ∈ C, w i * pmBit (x i)) * 1_{h(x)} * G(x)].
   ```
-/

namespace Standalone.WeightedBiasedPeres

open scoped BigOperators
open Finset Standalone.BiasedPeresNoise

/-! ### Core Definitions -/

/-- Sign encoding `true ↦ 1`, `false ↦ -1`. -/
def pmBit (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Weighted linear form `S_w(x) = ∑ j, w j * pmBit (x j)` on `Fin M → Bool`. -/
def weightedSum {M : ℕ} (w : Fin M → ℝ) (x : Fin M → Bool) : ℝ :=
  ∑ j : Fin M, w j * pmBit (x j)

/-- Linear threshold function `h_{w, τ}(x) = decide (τ ≤ ∑ j, w j * pmBit (x j))`. -/
noncomputable def ltf {M : ℕ} (w : Fin M → ℝ) (τ : ℝ) (x : Fin M → Bool) : Bool :=
  decide (τ ≤ weightedSum w x)

/-- Euclidean norm `‖w‖_2 = √(∑ j, (w j)^2)`. -/
noncomputable def weightL2 {M : ℕ} (w : Fin M → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin M, (w j) ^ 2)

/-- Maximum magnitude `‖w‖_∞ = max_j |w j|` (`0` when `M = 0`). -/
noncomputable def weightLInf {M : ℕ} (w : Fin M → ℝ) : ℝ :=
  if h : 0 < M then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (fun j => |w j|)
  else 0

/-- Flatness parameter `η(w) = ‖w‖_∞ / ‖w‖_2`. -/
noncomputable def weightEta {M : ℕ} (w : Fin M → ℝ) : ℝ :=
  weightLInf w / weightL2 w

/-- Uniform expectation on `Fin M → Bool`. -/
noncomputable def cubeExp {M : ℕ} (F : (Fin M → Bool) → ℝ) : ℝ :=
  ((2 : ℝ) ^ M)⁻¹ * ∑ x : Fin M → Bool, F x

/-! ### Part 1: Basic Helper Lemmas on `pmBit`, `cubeExp`, and `weightEta` -/

private lemma pmBit_sq (b : Bool) : (pmBit b) ^ 2 = 1 := by
  cases b <;> norm_num [pmBit]

private lemma pmBit_not (b : Bool) : pmBit (!b) = -pmBit b := by
  cases b <;> norm_num [pmBit]

private lemma cubeExp_nonneg {M : ℕ} {F : (Fin M → Bool) → ℝ} (hF : ∀ x, 0 ≤ F x) :
    0 ≤ cubeExp F :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hF x)

private lemma cubeExp_mono {M : ℕ} {F G : (Fin M → Bool) → ℝ} (hFG : ∀ x, F x ≤ G x) :
    cubeExp F ≤ cubeExp G :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hFG x) (by positivity)

private lemma cubeExp_add {M : ℕ} (F G : (Fin M → Bool) → ℝ) :
    cubeExp (fun x => F x + G x) = cubeExp F + cubeExp G := by
  unfold cubeExp; rw [Finset.sum_add_distrib, mul_add]

private lemma cubeExp_sub {M : ℕ} (F G : (Fin M → Bool) → ℝ) :
    cubeExp (fun x => F x - G x) = cubeExp F - cubeExp G := by
  unfold cubeExp; rw [Finset.sum_sub_distrib, mul_sub]

private lemma cubeExp_const_mul {M : ℕ} (c : ℝ) (F : (Fin M → Bool) → ℝ) :
    cubeExp (fun x => c * F x) = c * cubeExp F := by
  unfold cubeExp; rw [← Finset.mul_sum]; ring

private lemma cubeExp_const {M : ℕ} (c : ℝ) :
    cubeExp (fun _ : Fin M → Bool => c) = c := by
  unfold cubeExp
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Finset.card_fin, nsmul_eq_mul]
  have h2 : ((2 ^ M : ℕ) : ℝ) = (2 : ℝ) ^ M := by norm_cast
  rw [h2, inv_mul_cancel_left₀ (by positivity)]

private lemma cubeExp_finset_sum {M : ℕ} {ι : Type*} (s : Finset ι) (F : ι → (Fin M → Bool) → ℝ) :
    cubeExp (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, cubeExp (F i) := by
  unfold cubeExp; rw [Finset.sum_comm, Finset.mul_sum]

/-- Averaging over coordinate `i` equals `(1/2) * (E[F(x^{i+})] + E[F(x^{i-})])`. -/
private lemma cubeExp_update_avg {M : ℕ} (i : Fin M) (F : (Fin M → Bool) → ℝ) :
    cubeExp F = (1 / 2 : ℝ) * (cubeExp (fun x => F (Function.update x i true)) +
      cubeExp (fun x => F (Function.update x i false))) := by
  have hsplit : ∀ x : Fin M → Bool,
      F x + F (flipCoord x i) = F (Function.update x i true) + F (Function.update x i false) := by
    intro x
    have ht : Function.update x i (x i) = x := Function.update_eq_self i x
    cases hxi : x i
    · have h1 : flipCoord x i = Function.update x i true := by simp [flipCoord, hxi]
      have h2 : Function.update x i false = x := by rw [← hxi, ht]
      rw [h1, h2, add_comm]
    · have h1 : flipCoord x i = Function.update x i false := by simp [flipCoord, hxi]
      have h2 : Function.update x i true = x := by rw [← hxi, ht]
      rw [h1, h2]
  have hflip_eq : cubeExp (fun x => F (flipCoord x i)) = cubeExp F := by
    unfold cubeExp; congr 1
    let e : (Fin M → Bool) ≃ (Fin M → Bool) :=
      ⟨fun x => flipCoord x i, fun x => flipCoord x i,
       fun x => by ext j; by_cases h : j = i <;> simp [flipCoord, h],
       fun x => by ext j; by_cases h : j = i <;> simp [flipCoord, h]⟩
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  have h2 : cubeExp F + cubeExp F =
      cubeExp (fun x => F (Function.update x i true)) +
        cubeExp (fun x => F (Function.update x i false)) := by
    calc cubeExp F + cubeExp F = cubeExp F + cubeExp (fun x => F (flipCoord x i)) := by rw [hflip_eq]
      _ = cubeExp (fun x => F x + F (flipCoord x i)) := (cubeExp_add _ _).symm
      _ = cubeExp (fun x => F (Function.update x i true) + F (Function.update x i false)) := by
          congr 1; funext x; exact hsplit x
      _ = _ := cubeExp_add _ _
  linarith

/-- Odd expectation: `E[pmBit (x i) * F x] = (1/2) * (E[F(x^{i+})] - E[F(x^{i-})])`. -/
private lemma cubeExp_pmBit_mul {M : ℕ} (i : Fin M) (F : (Fin M → Bool) → ℝ) :
    cubeExp (fun x => pmBit (x i) * F x) =
      (1 / 2 : ℝ) * (cubeExp (fun x => F (Function.update x i true)) -
        cubeExp (fun x => F (Function.update x i false))) := by
  rw [cubeExp_update_avg i (fun x => pmBit (x i) * F x)]
  simp only [Function.update_self, pmBit, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
  rw [show (fun x : Fin M → Bool => -F (Function.update x i false)) =
      fun x => (-1 : ℝ) * F (Function.update x i false) by funext x; ring]
  rw [cubeExp_const_mul]; ring

private lemma cubeExp_pmBit_zero {M : ℕ} (i : Fin M) :
    cubeExp (fun x : Fin M → Bool => pmBit (x i)) = 0 := by
  have h := cubeExp_pmBit_mul i (fun _ => (1 : ℝ))
  simp only [mul_one, sub_self, mul_zero] at h
  exact h

private lemma cubeExp_pmBit_mul_ne {M : ℕ} {i j : Fin M} (hij : i ≠ j) :
    cubeExp (fun x : Fin M → Bool => pmBit (x i) * pmBit (x j)) = 0 := by
  rw [cubeExp_pmBit_mul i (fun x => pmBit (x j))]
  have h1 : ∀ x : Fin M → Bool, pmBit (Function.update x i true j) = pmBit (x j) :=
    fun x => by rw [Function.update_of_ne hij.symm]
  have h2 : ∀ x : Fin M → Bool, pmBit (Function.update x i false j) = pmBit (x j) :=
    fun x => by rw [Function.update_of_ne hij.symm]
  simp only [h1, h2, sub_self, mul_zero]

/-- Expectation of a product of 4 Rademacher signs is `0` unless the indices pair up. -/
private lemma cubeExp_pmBit_quad {M : ℕ} (a b c d : Fin M) :
    cubeExp (fun x : Fin M → Bool => pmBit (x a) * pmBit (x b) * pmBit (x c) * pmBit (x d)) =
      if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    have hsq : ∀ x : Fin M → Bool,
        pmBit (x a) * pmBit (x a) * pmBit (x c) * pmBit (x d) = pmBit (x c) * pmBit (x d) := by
      intro x; cases x a <;> norm_num [pmBit]
    simp_rw [hsq]
    by_cases hcd : c = d
    · subst hcd
      simp only [true_and, true_or, ↓reduceIte]
      have h1 : (fun x : Fin M → Bool => pmBit (x c) * pmBit (x c)) = fun _ => 1 := by
        funext x; cases x c <;> norm_num [pmBit]
      rw [h1, cubeExp_const]
    · simp only [hcd, and_false, false_or]
      have hnot : ¬ ((a = c ∧ a = d) ∨ (a = d ∧ a = c)) := by
        rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
        · exact hcd h
        · exact hcd h.symm
      rw [if_neg hnot]
      exact cubeExp_pmBit_mul_ne hcd
  · by_cases hac : a = c
    · subst hac
      have hsq : ∀ x : Fin M → Bool,
          pmBit (x a) * pmBit (x b) * pmBit (x a) * pmBit (x d) = pmBit (x b) * pmBit (x d) := by
        intro x
        have h1 : pmBit (x a) * pmBit (x a) = 1 := by cases x a <;> norm_num [pmBit]
        calc pmBit (x a) * pmBit (x b) * pmBit (x a) * pmBit (x d)
            = (pmBit (x a) * pmBit (x a)) * (pmBit (x b) * pmBit (x d)) := by ring
          _ = pmBit (x b) * pmBit (x d) := by rw [h1, one_mul]
      simp_rw [hsq]
      by_cases hbd : b = d
      · subst hbd
        simp only [true_and, true_or, or_true, ↓reduceIte]
        have h1 : (fun x : Fin M → Bool => pmBit (x b) * pmBit (x b)) = fun _ => 1 := by
          funext x; cases x b <;> norm_num [pmBit]
        rw [h1, cubeExp_const]
      · rw [if_neg (by
          rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
          · exact hab h
          · exact hbd h
          · exact hab h.symm)]
        exact cubeExp_pmBit_mul_ne hbd
    · by_cases had : a = d
      · subst had
        have hsq : ∀ x : Fin M → Bool,
            pmBit (x a) * pmBit (x b) * pmBit (x c) * pmBit (x a) = pmBit (x b) * pmBit (x c) := by
          intro x
          have h1 : pmBit (x a) * pmBit (x a) = 1 := by cases x a <;> norm_num [pmBit]
          calc pmBit (x a) * pmBit (x b) * pmBit (x c) * pmBit (x a)
              = (pmBit (x a) * pmBit (x a)) * (pmBit (x b) * pmBit (x c)) := by ring
            _ = pmBit (x b) * pmBit (x c) := by rw [h1, one_mul]
        simp_rw [hsq]
        by_cases hbc : b = c
        · subst hbc
          simp only [true_and, or_true, ↓reduceIte]
          have h1 : (fun x : Fin M → Bool => pmBit (x b) * pmBit (x b)) = fun _ => 1 := by
            funext x; cases x b <;> norm_num [pmBit]
          rw [h1, cubeExp_const]
        · rw [if_neg (by
            rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
            · exact hab h
            · exact hac h
            · exact hbc h)]
          exact cubeExp_pmBit_mul_ne hbc
      · have hnot : ¬ ((a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
          rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · exact hab h
          · exact hac h
          · exact had h
        rw [if_neg hnot]
        have hre : (fun x : Fin M → Bool => pmBit (x a) * pmBit (x b) * pmBit (x c) * pmBit (x d)) =
            fun x => pmBit (x a) * (pmBit (x b) * pmBit (x c) * pmBit (x d)) := by
          funext x; ring
        rw [hre, cubeExp_pmBit_mul a]
        have hind : ∀ (v : Bool) (x : Fin M → Bool),
            pmBit (Function.update x a v b) * pmBit (Function.update x a v c) * pmBit (Function.update x a v d) =
              pmBit (x b) * pmBit (x c) * pmBit (x d) := fun v x => by
          rw [Function.update_of_ne (Ne.symm hab), Function.update_of_ne (Ne.symm hac),
              Function.update_of_ne (Ne.symm had)]
        simp only [hind, sub_self, mul_zero]

/-! ### Part 2: Weighted Khintchine `E[|S|] ≥ ‖w‖_2 / √3` via 4th Moment -/

/-- Second moment identity `E[S_w^2] = ∑ j, (w j)^2`. -/
private lemma cubeExp_weightedSum_sq {M : ℕ} (w : Fin M → ℝ) :
    cubeExp (fun x => (weightedSum w x) ^ 2) = ∑ j : Fin M, (w j) ^ 2 := by
  have hexp : ∀ x : Fin M → Bool,
      (weightedSum w x) ^ 2 = ∑ i : Fin M, ∑ j : Fin M, (w i * w j) * (pmBit (x i) * pmBit (x j)) := by
    intro x
    unfold weightedSum
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexp, cubeExp_finset_sum, cubeExp_const_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · have h1 : (fun x : Fin M → Bool => pmBit (x i) * pmBit (x i)) = fun _ => 1 := by
      funext x; cases x i <;> norm_num [pmBit]
    rw [h1, cubeExp_const, mul_one, sq]
  · intro j _ hji
    rw [cubeExp_pmBit_mul_ne (Ne.symm hji), mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Fourth moment bound `E[S_w^4] ≤ 3 * (∑ j, (w j)^2)^2`. -/
private lemma cubeExp_weightedSum_four_le {M : ℕ} (w : Fin M → ℝ) :
    cubeExp (fun x => (weightedSum w x) ^ 4) ≤ 3 * (∑ j : Fin M, (w j) ^ 2) ^ 2 := by
  have hexp : ∀ x : Fin M → Bool,
      (weightedSum w x) ^ 4 =
        ∑ a : Fin M, ∑ b : Fin M, ∑ c : Fin M, ∑ d : Fin M,
          (w a * w b * w c * w d) * (pmBit (x a) * pmBit (x b) * pmBit (x c) * pmBit (x d)) := by
    intro x
    rw [show (weightedSum w x) ^ 4 =
        weightedSum w x * (weightedSum w x * (weightedSum w x * weightedSum w x)) by ring]
    unfold weightedSum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  simp_rw [hexp, cubeExp_finset_sum, cubeExp_const_mul, cubeExp_pmBit_quad]
  have hpt : ∀ a b c d : Fin M,
      (w a * w b * w c * w d) *
          (if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then (1 : ℝ) else 0) ≤
        (if a = b ∧ c = d then (w a) ^ 2 * (w c) ^ 2 else 0) +
        (if a = c ∧ b = d then (w a) ^ 2 * (w b) ^ 2 else 0) +
        (if a = d ∧ b = c then (w a) ^ 2 * (w b) ^ 2 else 0) := by
    intro a b c d
    by_cases h1 : a = b ∧ c = d
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [true_and, true_or, ↓reduceIte, mul_one]
      have hnn1 : 0 ≤ if a = c ∧ a = c then (w a) ^ 2 * (w a) ^ 2 else (0 : ℝ) := by
        split_ifs <;> positivity
      have hnn2 : 0 ≤ if a = c ∧ a = c then (w a) ^ 2 * (w a) ^ 2 else (0 : ℝ) := hnn1
      have hsq : w a * w a * w c * w c = (w a) ^ 2 * (w c) ^ 2 := by ring
      linarith
    · by_cases h2 : a = c ∧ b = d
      · rcases h2 with ⟨rfl, rfl⟩
        simp only [h1, false_or, true_and, true_or, ↓reduceIte, mul_one, zero_add]
        have hnn : 0 ≤ if a = b ∧ b = a then (w a) ^ 2 * (w b) ^ 2 else (0 : ℝ) := by
          split_ifs <;> positivity
        have hsq : w a * w b * w a * w b = (w a) ^ 2 * (w b) ^ 2 := by ring
        linarith
      · by_cases h3 : a = d ∧ b = c
        · rcases h3 with ⟨rfl, rfl⟩
          simp only [h1, false_or, true_and, ↓reduceIte, mul_one, zero_add]
          have hsq : w a * w b * w b * w a = (w a) ^ 2 * (w b) ^ 2 := by ring
          linarith
        · simp only [h1, h2, h3, or_self, ↓reduceIte, mul_zero, add_zero, le_refl]
  calc ∑ a : Fin M, ∑ b : Fin M, ∑ c : Fin M, ∑ d : Fin M,
          (w a * w b * w c * w d) *
            (if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then (1 : ℝ) else 0)
      ≤ ∑ a : Fin M, ∑ b : Fin M, ∑ c : Fin M, ∑ d : Fin M,
          ((if a = b ∧ c = d then (w a) ^ 2 * (w c) ^ 2 else 0) +
           (if a = c ∧ b = d then (w a) ^ 2 * (w b) ^ 2 else 0) +
           (if a = d ∧ b = c then (w a) ^ 2 * (w b) ^ 2 else 0)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => hpt a b c d
    _ = (∑ a : Fin M, ∑ b : Fin M, ∑ c : Fin M, ∑ d : Fin M,
            if a = b ∧ c = d then (w a) ^ 2 * (w c) ^ 2 else 0) +
        (∑ a : Fin M, ∑ b : Fin M, ∑ c : Fin M, ∑ d : Fin M,
            if a = c ∧ b = d then (w a) ^ 2 * (w b) ^ 2 else 0) +
        (∑ a : Fin M, ∑ b : Fin M, ∑ c : Fin M, ∑ d : Fin M,
            if a = d ∧ b = c then (w a) ^ 2 * (w b) ^ 2 else 0) := by
        simp_rw [Finset.sum_add_distrib]
    _ = 3 * (∑ j : Fin M, (w j) ^ 2) ^ 2 := by
        have hS1 : (∑ a : Fin M, ∑ b : Fin M, ∑ c : Fin M, ∑ d : Fin M,
            if a = b ∧ c = d then (w a) ^ 2 * (w c) ^ 2 else 0) = (∑ j : Fin M, (w j) ^ 2) ^ 2 := by
          trans (∑ a : Fin M, ∑ c : Fin M, (w a) ^ 2 * (w c) ^ 2)
          · refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single a]
            · refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_eq_single c]
              · simp
              · intro d _ hdc; rw [if_neg (fun h => hdc h.2.symm)]
              · intro hc; exact absurd (Finset.mem_univ c) hc
            · intro b _ hba
              refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
              rw [if_neg (fun h => hba h.1.symm)]
            · intro ha; exact absurd (Finset.mem_univ a) ha
          · rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
        have hS2 : (∑ a : Fin M, ∑ b : Fin M, ∑ c : Fin M, ∑ d : Fin M,
            if a = c ∧ b = d then (w a) ^ 2 * (w b) ^ 2 else 0) = (∑ j : Fin M, (w j) ^ 2) ^ 2 := by
          trans (∑ a : Fin M, ∑ b : Fin M, (w a) ^ 2 * (w b) ^ 2)
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single b]
              · simp
              · intro d _ hdb; rw [if_neg (fun h => hdb h.2.symm)]
              · intro hb; exact absurd (Finset.mem_univ b) hb
            · intro c _ hca
              refine Finset.sum_eq_zero fun d _ => ?_
              rw [if_neg (fun h => hca h.1.symm)]
            · intro ha; exact absurd (Finset.mem_univ a) ha
          · rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
        have hS3 : (∑ a : Fin M, ∑ b : Fin M, ∑ c : Fin M, ∑ d : Fin M,
            if a = d ∧ b = c then (w a) ^ 2 * (w b) ^ 2 else 0) = (∑ j : Fin M, (w j) ^ 2) ^ 2 := by
          trans (∑ a : Fin M, ∑ b : Fin M, (w a) ^ 2 * (w b) ^ 2)
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single a]
              · simp
              · intro d _ hda; rw [if_neg (fun h => hda h.1.symm)]
              · intro ha; exact absurd (Finset.mem_univ a) ha
            · intro c _ hcb
              refine Finset.sum_eq_zero fun d _ => ?_
              rw [if_neg (fun h => hcb h.2.symm)]
            · intro hb; exact absurd (Finset.mem_univ b) hb
          · rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
        rw [hS1, hS2, hS3]; ring

/-- Elementary 4th-moment Khintchine inequality: `weightL2 w ≤ √3 * E[|S_w|]`. -/
private lemma weighted_khintchine_L1 {M : ℕ} (w : Fin M → ℝ) :
    weightL2 w ≤ Real.sqrt 3 * cubeExp (fun x => |weightedSum w x|) := by
  set W : ℝ := ∑ j : Fin M, (w j) ^ 2
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hW0 : W = 0
  · unfold weightL2
    rw [show (∑ j : Fin M, (w j) ^ 2) = 0 from hW0, Real.sqrt_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (cubeExp_nonneg fun _ => abs_nonneg _)
  · have hW_pos : 0 < W := lt_of_le_of_ne hW_nn (Ne.symm hW0)
    have hE2 : cubeExp (fun x => (weightedSum w x) ^ 2) = W := cubeExp_weightedSum_sq w
    have hE4 : cubeExp (fun x => (weightedSum w x) ^ 4) ≤ 3 * W ^ 2 := cubeExp_weightedSum_four_le w
    -- Two applications of Cauchy–Schwarz:
    -- (1) E[S^2]^2 ≤ E[|S|] * E[|S|^3]
    -- (2) E[|S|^3]^2 ≤ E[S^2] * E[S^4]
    have hCS1 : (cubeExp (fun x => (weightedSum w x) ^ 2)) ^ 2 ≤
        cubeExp (fun x => |weightedSum w x|) * cubeExp (fun x => |weightedSum w x| ^ 3) := by
      unfold cubeExp
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M → Bool))
        (fun x => Real.sqrt |weightedSum w x|)
        (fun x => Real.sqrt |weightedSum w x| * |weightedSum w x|)
      have hL : ∀ x : Fin M → Bool,
          Real.sqrt |weightedSum w x| * (Real.sqrt |weightedSum w x| * |weightedSum w x|) =
            (weightedSum w x) ^ 2 := fun x => by
        rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), ← sq, sq_abs]
      have hR1 : ∀ x : Fin M → Bool, (Real.sqrt |weightedSum w x|) ^ 2 = |weightedSum w x| :=
        fun x => Real.sq_sqrt (abs_nonneg _)
      have hR2 : ∀ x : Fin M → Bool,
          (Real.sqrt |weightedSum w x| * |weightedSum w x|) ^ 2 = |weightedSum w x| ^ 3 := fun x => by
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
      simp_rw [hL, hR1, hR2] at h
      calc (((2 : ℝ) ^ M)⁻¹ * ∑ x, (weightedSum w x) ^ 2) ^ 2
          = (((2 : ℝ) ^ M)⁻¹) ^ 2 * (∑ x, (weightedSum w x) ^ 2) ^ 2 := by ring
        _ ≤ (((2 : ℝ) ^ M)⁻¹) ^ 2 * ((∑ x, |weightedSum w x|) * ∑ x, |weightedSum w x| ^ 3) :=
            mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ = _ := by ring
    have hCS2 : (cubeExp (fun x => |weightedSum w x| ^ 3)) ^ 2 ≤
        cubeExp (fun x => (weightedSum w x) ^ 2) * cubeExp (fun x => (weightedSum w x) ^ 4) := by
      unfold cubeExp
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M → Bool))
        (fun x => |weightedSum w x|) (fun x => (weightedSum w x) ^ 2)
      have hL : ∀ x : Fin M → Bool, |weightedSum w x| * (weightedSum w x) ^ 2 = |weightedSum w x| ^ 3 :=
        fun x => by rw [← sq_abs (weightedSum w x)]; ring
      have hR1 : ∀ x : Fin M → Bool, |weightedSum w x| ^ 2 = (weightedSum w x) ^ 2 :=
        fun x => sq_abs _
      have hR2 : ∀ x : Fin M → Bool, ((weightedSum w x) ^ 2) ^ 2 = (weightedSum w x) ^ 4 :=
        fun x => by ring
      simp_rw [hL, hR1, hR2] at h
      calc (((2 : ℝ) ^ M)⁻¹ * ∑ x, |weightedSum w x| ^ 3) ^ 2
          = (((2 : ℝ) ^ M)⁻¹) ^ 2 * (∑ x, |weightedSum w x| ^ 3) ^ 2 := by ring
        _ ≤ (((2 : ℝ) ^ M)⁻¹) ^ 2 * ((∑ x, (weightedSum w x) ^ 2) * ∑ x, (weightedSum w x) ^ 4) :=
            mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ = _ := by ring
    have hE1_nn : 0 ≤ cubeExp (fun x => |weightedSum w x|) := cubeExp_nonneg fun _ => abs_nonneg _
    have hE3_nn : 0 ≤ cubeExp (fun x => |weightedSum w x| ^ 3) := cubeExp_nonneg fun _ => by positivity
    have hW4_le : W ^ 4 ≤ (cubeExp (fun x => |weightedSum w x|)) ^ 2 * (W * (3 * W ^ 2)) := by
      have h1 : (W ^ 2) ^ 2 ≤ (cubeExp (fun x => |weightedSum w x|) * cubeExp (fun x => |weightedSum w x| ^ 3)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hE2 ▸ hCS1) 2
      have h2 : (cubeExp (fun x => |weightedSum w x| ^ 3)) ^ 2 ≤ W * (3 * W ^ 2) := by
        rw [hE2] at hCS2
        exact hCS2.trans (mul_le_mul_of_nonneg_left hE4 hW_pos.le)
      calc W ^ 4 = (W ^ 2) ^ 2 := by ring
        _ ≤ (cubeExp (fun x => |weightedSum w x|)) ^ 2 * (cubeExp (fun x => |weightedSum w x| ^ 3)) ^ 2 := by
            linarith [show (cubeExp (fun x => |weightedSum w x|) * cubeExp (fun x => |weightedSum w x| ^ 3)) ^ 2 =
              (cubeExp (fun x => |weightedSum w x|)) ^ 2 * (cubeExp (fun x => |weightedSum w x| ^ 3)) ^ 2 by ring]
        _ ≤ (cubeExp (fun x => |weightedSum w x|)) ^ 2 * (W * (3 * W ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have hW_le_3E1sq : W ≤ 3 * (cubeExp (fun x => |weightedSum w x|)) ^ 2 := by
      have hW3_pos : 0 < W ^ 3 := by positivity
      have hmul : W ^ 3 * W ≤ W ^ 3 * (3 * (cubeExp (fun x => |weightedSum w x|)) ^ 2) := by linarith
      exact le_of_mul_le_mul_left hmul hW3_pos
    unfold weightL2
    calc Real.sqrt W ≤ Real.sqrt (3 * (cubeExp (fun x => |weightedSum w x|)) ^ 2) := Real.sqrt_le_sqrt hW_le_3E1sq
      _ = Real.sqrt 3 * Real.sqrt ((cubeExp (fun x => |weightedSum w x|)) ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 3 * cubeExp (fun x => |weightedSum w x|) := by rw [Real.sqrt_sq hE1_nn]

/-! ### Part 3: Biased Weighted Anti-Concentration for Any Monotone LTF -/

/-- Exact weighted influence identity for a monotone LTF (`w_j ≥ 0`):
`∑ j, w j * I_j(h) = 2 * E[S_w(x) * 1_{h(x)}]`. -/
private lemma weighted_influence_identity {M : ℕ} {w : Fin M → ℝ} (hw : ∀ j, 0 ≤ w j) (τ : ℝ) :
    ∑ j : Fin M, w j * coordInfluence (ltf w τ) j =
      2 * cubeExp (fun x => weightedSum w x * (if ltf w τ x = true then (1 : ℝ) else 0)) := by
  have hper : ∀ j : Fin M,
      coordInfluence (ltf w τ) j =
        2 * cubeExp (fun x => pmBit (x j) * (if ltf w τ x = true then (1 : ℝ) else 0)) := by
    intro j
    rw [cubeExp_pmBit_mul j]
    have hmono : ∀ x : Fin M → Bool,
        weightedSum w (Function.update x j false) ≤ weightedSum w (Function.update x j true) := by
      intro x
      unfold weightedSum
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hkj : k = j
      · subst hkj; simp only [Function.update_self, pmBit, ↓reduceIte, Bool.false_eq_true]; linarith [hw k]
      · rw [Function.update_of_ne hkj, Function.update_of_ne hkj]
    have hdiff : ∀ x : Fin M → Bool,
        (if ltf w τ (Function.update x j true) = true then (1 : ℝ) else 0) -
          (if ltf w τ (Function.update x j false) = true then (1 : ℝ) else 0) =
        if ltf w τ (Function.update x j true) ≠ ltf w τ (Function.update x j false) then 1 else 0 := by
      intro x
      have himp : ltf w τ (Function.update x j false) = true → ltf w τ (Function.update x j true) = true := by
        unfold ltf; simp only [decide_eq_true_eq]
        exact fun h => h.trans (hmono x)
      cases h1 : ltf w τ (Function.update x j true) <;> cases h2 : ltf w τ (Function.update x j false)
      · simp
      · exfalso; have := himp h2; simp [h1] at this
      · simp
      · simp
    have hflip_eq : ∀ x : Fin M → Bool,
        (if ltf w τ x ≠ ltf w τ (flipCoord x j) then (1 : ℝ) else 0) =
        if ltf w τ (Function.update x j true) ≠ ltf w τ (Function.update x j false) then 1 else 0 := by
      intro x
      have ht : Function.update x j (x j) = x := Function.update_eq_self j x
      cases hxj : x j
      · have h1 : flipCoord x j = Function.update x j true := by simp [flipCoord, hxj]
        have h2 : Function.update x j false = x := by rw [← hxj, ht]
        rw [h1, h2]; simp only [ne_comm]
      · have h1 : flipCoord x j = Function.update x j false := by simp [flipCoord, hxj]
        have h2 : Function.update x j true = x := by rw [← hxj, ht]
        rw [h1, h2]
    calc coordInfluence (ltf w τ) j
        = cubeExp (fun x => if ltf w τ x ≠ ltf w τ (flipCoord x j) then (1 : ℝ) else 0) := rfl
      _ = cubeExp (fun x => if ltf w τ (Function.update x j true) ≠ ltf w τ (Function.update x j false) then 1 else 0) := by
          congr 1; funext x; exact hflip_eq x
      _ = cubeExp (fun x => (if ltf w τ (Function.update x j true) = true then (1 : ℝ) else 0) -
            (if ltf w τ (Function.update x j false) = true then (1 : ℝ) else 0)) := by
          congr 1; funext x; exact (hdiff x).symm
      _ = cubeExp (fun x => if ltf w τ (Function.update x j true) = true then (1 : ℝ) else 0) -
            cubeExp (fun x => if ltf w τ (Function.update x j false) = true then (1 : ℝ) else 0) :=
          cubeExp_sub _ _
      _ = _ := by ring
  simp_rw [hper, ← mul_assoc, mul_comm (w _) 2, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [← cubeExp_const_mul]
  rw [← cubeExp_finset_sum]
  congr 1; funext x; unfold weightedSum; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **Step 3 (Biased Weighted Anti-Concentration on Any Cube):**
For any nonnegative weights `w : Fin M → ℝ` and any threshold `τ : ℝ`, letting
`q := Pr_x[ltf w τ x = true]`:
```
2 * q * (1 - q) * weightL2 w ≤ √3 * ∑ j, w j * I_j(ltf w τ).
``` -/
private lemma ltf_var_mul_L2_le_weighted_influence {M : ℕ} {w : Fin M → ℝ}
    (hw : ∀ j, 0 ≤ w j) (τ : ℝ) :
    let q : ℝ := cubeExp (fun x => if ltf w τ x = true then (1 : ℝ) else 0)
    2 * q * (1 - q) * weightL2 w ≤
      Real.sqrt 3 * ∑ j : Fin M, w j * coordInfluence (ltf w τ) j := by
  intro q
  have hle_half : ∀ (τ₀ : ℝ),
      let q₀ := cubeExp (fun x => if ltf w τ₀ x = true then (1 : ℝ) else 0)
      q₀ ≤ 1 / 2 →
      2 * q₀ * (1 - q₀) * weightL2 w ≤
        Real.sqrt 3 * ∑ j : Fin M, w j * coordInfluence (ltf w τ₀) j := by
    intro τ₀ q₀ hq₀
    by_cases hq0 : q₀ = 0
    · rw [hq0]; simp only [mul_zero, zero_mul]
      refine mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (hw j) (cubeExp_nonneg fun _ => by split_ifs <;> norm_num))
    · have hq₀_pos : 0 < q₀ :=
        lt_of_le_of_ne (cubeExp_nonneg fun _ => by split_ifs <;> norm_num) (Ne.symm hq0)
      have hneg_S : ∀ x : Fin M → Bool, weightedSum w (fun j => !(x j)) = -weightedSum w x := by
        intro x; unfold weightedSum; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [pmBit_not]; ring
      let negE : (Fin M → Bool) ≃ (Fin M → Bool) :=
        ⟨fun x j => !(x j), fun x j => !(x j),
         fun x => by ext j; simp, fun x => by ext j; simp⟩
      have hneg_exp : ∀ F : (Fin M → Bool) → ℝ, cubeExp (fun x => F (negE x)) = cubeExp F := by
        intro F; unfold cubeExp; congr 1; exact Fintype.sum_equiv negE _ _ fun _ => rfl
      set p_pos : ℝ := cubeExp (fun x => if 0 < weightedSum w x then (1 : ℝ) else 0)
      set p_ge : ℝ := cubeExp (fun x => if 0 ≤ weightedSum w x then (1 : ℝ) else 0)
      have hp_pos_le : p_pos ≤ 1 / 2 := by
        have hsym : p_pos = cubeExp (fun x => if weightedSum w x < 0 then (1 : ℝ) else 0) := by
          dsimp only [p_pos]
          rw [← hneg_exp (fun x => if 0 < weightedSum w x then (1 : ℝ) else 0)]
          congr 1; funext x; dsimp only [negE, Equiv.coe_fn_mk]; simp only [hneg_S, neg_pos]
        have hsum : p_pos + cubeExp (fun x => if weightedSum w x < 0 then (1 : ℝ) else 0) ≤ 1 := by
          dsimp only [p_pos]
          calc cubeExp (fun x => if 0 < weightedSum w x then (1 : ℝ) else 0) +
                cubeExp (fun x => if weightedSum w x < 0 then (1 : ℝ) else 0)
              = cubeExp (fun x => (if 0 < weightedSum w x then (1 : ℝ) else 0) +
                  (if weightedSum w x < 0 then (1 : ℝ) else 0)) := (cubeExp_add _ _).symm
            _ ≤ cubeExp (fun _ => (1 : ℝ)) := cubeExp_mono fun x => by split_ifs <;> linarith
            _ = 1 := cubeExp_const 1
        linarith
      have hsub_pos : ∀ x : Fin M → Bool, τ₀ ≤ weightedSum w x → 0 < weightedSum w x := by
        intro x₀ hx₀
        by_contra hle0
        push Not at hle0
        have hτ0 : τ₀ ≤ 0 := hx₀.trans hle0
        have hpge_ge : 1 / 2 ≤ p_ge := by
          have hsym : p_ge = cubeExp (fun x => if weightedSum w x ≤ 0 then (1 : ℝ) else 0) := by
            dsimp only [p_ge]
            rw [← hneg_exp (fun x => if 0 ≤ weightedSum w x then (1 : ℝ) else 0)]
            congr 1; funext x; dsimp only [negE, Equiv.coe_fn_mk]; simp only [hneg_S, Left.nonneg_neg_iff]
          have hsum : 1 ≤ p_ge + cubeExp (fun x => if weightedSum w x ≤ 0 then (1 : ℝ) else 0) := by
            dsimp only [p_ge]
            calc (1 : ℝ) = cubeExp (fun _ => (1 : ℝ)) := (cubeExp_const 1).symm
              _ ≤ cubeExp (fun x => (if 0 ≤ weightedSum w x then (1 : ℝ) else 0) +
                    (if weightedSum w x ≤ 0 then (1 : ℝ) else 0)) := cubeExp_mono fun x => by split_ifs <;> linarith
              _ = _ := cubeExp_add _ _
          linarith
        by_cases h0 : weightedSum w x₀ = 0
        · have hp0_pos : 0 < cubeExp (fun x => if weightedSum w x = 0 then (1 : ℝ) else 0) := by
            unfold cubeExp
            refine mul_pos (by positivity) ?_
            have hmem : (0 : ℝ) < if weightedSum w x₀ = 0 then 1 else 0 := by rw [if_pos h0]; norm_num
            exact lt_of_lt_of_le hmem
              (Finset.single_le_sum (f := fun x => if weightedSum w x = 0 then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ x₀))
          have hsym : p_ge = cubeExp (fun x => if weightedSum w x ≤ 0 then (1 : ℝ) else 0) := by
            dsimp only [p_ge]
            rw [← hneg_exp (fun x => if 0 ≤ weightedSum w x then (1 : ℝ) else 0)]
            congr 1; funext x; dsimp only [negE, Equiv.coe_fn_mk]; simp only [hneg_S, Left.nonneg_neg_iff]
          have hsum_eq : p_ge + cubeExp (fun x => if weightedSum w x ≤ 0 then (1 : ℝ) else 0) =
              1 + cubeExp (fun x => if weightedSum w x = 0 then (1 : ℝ) else 0) := by
            dsimp only [p_ge]
            calc cubeExp (fun x => if 0 ≤ weightedSum w x then (1 : ℝ) else 0) +
                  cubeExp (fun x => if weightedSum w x ≤ 0 then (1 : ℝ) else 0)
                = cubeExp (fun x => (if 0 ≤ weightedSum w x then (1 : ℝ) else 0) +
                    (if weightedSum w x ≤ 0 then (1 : ℝ) else 0)) := (cubeExp_add _ _).symm
              _ = cubeExp (fun x => (1 : ℝ) + (if weightedSum w x = 0 then (1 : ℝ) else 0)) := by
                  congr 1; funext x
                  by_cases hlt : weightedSum w x < 0
                  · rw [if_neg (not_le.mpr hlt), if_pos hlt.le, if_neg hlt.ne]; ring
                  · by_cases heq : weightedSum w x = 0
                    · rw [if_pos heq.ge, if_pos heq.le, if_pos heq]
                    · have hgt : 0 < weightedSum w x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
                      rw [if_pos hgt.le, if_neg (not_le.mpr hgt), if_neg heq]
              _ = cubeExp (fun _ => (1 : ℝ)) + cubeExp (fun x => if weightedSum w x = 0 then (1 : ℝ) else 0) :=
                  cubeExp_add _ _
              _ = 1 + cubeExp (fun x => if weightedSum w x = 0 then (1 : ℝ) else 0) := by rw [cubeExp_const]
          have hq_ge : p_ge ≤ q₀ := cubeExp_mono fun x => by
            unfold ltf; simp only [decide_eq_true_eq]
            split_ifs with h1 h2
            · rfl
            · exact absurd (hτ0.trans h1) h2
            · norm_num
            · rfl
          linarith
        · have hlt0 : weightedSum w x₀ < 0 := lt_of_le_of_ne hle0 h0
          have hstrict : p_ge < q₀ := by
            unfold p_ge q₀ cubeExp
            refine mul_lt_mul_of_pos_left ?_ (by positivity)
            refine Finset.sum_lt_sum (fun x _ => ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
            · unfold ltf; simp only [decide_eq_true_eq]
              split_ifs with h1 h2
              · rfl
              · exact absurd (hτ0.trans h1) h2
              · norm_num
              · rfl
            · unfold ltf; simp only [decide_eq_true_eq]
              rw [if_neg (not_le.mpr hlt0), if_pos hx₀]; norm_num
          linarith
      have hrearr : q₀ * cubeExp (fun x => weightedSum w x * (if 0 < weightedSum w x then (1 : ℝ) else 0)) ≤
          p_pos * cubeExp (fun x => weightedSum w x * (if ltf w τ₀ x = true then (1 : ℝ) else 0)) := by
        set p_diff : ℝ := cubeExp (fun x => if 0 < weightedSum w x ∧ weightedSum w x < τ₀ then (1 : ℝ) else 0)
        set E_A : ℝ := cubeExp (fun x => weightedSum w x * (if ltf w τ₀ x = true then (1 : ℝ) else 0))
        set E_diff : ℝ := cubeExp (fun x => weightedSum w x *
          (if 0 < weightedSum w x ∧ weightedSum w x < τ₀ then (1 : ℝ) else 0))
        have hp_split : p_pos = q₀ + p_diff := by
          dsimp only [p_pos, q₀, p_diff]; rw [← cubeExp_add]
          congr 1; funext x; unfold ltf; simp only [decide_eq_true_eq]
          by_cases h1 : τ₀ ≤ weightedSum w x
          · rw [if_pos (hsub_pos x h1), if_pos h1, if_neg (fun h => not_lt.mpr h1 h.2), add_zero]
          · rw [if_neg h1, zero_add]
            by_cases h2 : 0 < weightedSum w x
            · rw [if_pos h2, if_pos ⟨h2, not_le.mp h1⟩]
            · rw [if_neg h2, if_neg (fun h => h2 h.1)]
        have hE_split : cubeExp (fun x => weightedSum w x * (if 0 < weightedSum w x then (1 : ℝ) else 0)) =
            E_A + E_diff := by
          dsimp only [E_A, E_diff]; rw [← cubeExp_add]
          congr 1; funext x; unfold ltf; simp only [decide_eq_true_eq]
          by_cases h1 : τ₀ ≤ weightedSum w x
          · rw [if_pos (hsub_pos x h1), if_pos h1, if_neg (fun h => not_lt.mpr h1 h.2)]; ring
          · rw [if_neg h1]
            by_cases h2 : 0 < weightedSum w x
            · rw [if_pos h2, if_pos ⟨h2, not_le.mp h1⟩]; ring
            · rw [if_neg h2, if_neg (fun h => h2 h.1)]; ring
        have hE_A_ge : τ₀ * q₀ ≤ E_A := by
          dsimp only [q₀, E_A]; rw [← cubeExp_const_mul]
          exact cubeExp_mono fun x => by
            unfold ltf; simp only [decide_eq_true_eq]
            split_ifs with h1
            · linarith
            · simp
        have hE_diff_le : E_diff ≤ τ₀ * p_diff := by
          dsimp only [p_diff, E_diff]; rw [← cubeExp_const_mul]
          exact cubeExp_mono fun x => by
            split_ifs with h1
            · linarith [h1.2]
            · simp
        have hp_diff_nn : 0 ≤ p_diff := cubeExp_nonneg fun _ => by split_ifs <;> norm_num
        rw [hp_split, hE_split]
        nlinarith
      have hhalf_abs : cubeExp (fun x => weightedSum w x * (if 0 < weightedSum w x then (1 : ℝ) else 0)) =
          (1 / 2 : ℝ) * cubeExp (fun x => |weightedSum w x|) := by
        have hneg_part : cubeExp (fun x => (-weightedSum w x) * (if weightedSum w x < 0 then (1 : ℝ) else 0)) =
            cubeExp (fun x => weightedSum w x * (if 0 < weightedSum w x then (1 : ℝ) else 0)) := by
          rw [← hneg_exp (fun x => weightedSum w x * (if 0 < weightedSum w x then (1 : ℝ) else 0))]
          congr 1; funext x; dsimp only [negE, Equiv.coe_fn_mk]; simp only [hneg_S, neg_pos]
        have hsum_abs : cubeExp (fun x => weightedSum w x * (if 0 < weightedSum w x then (1 : ℝ) else 0)) +
            cubeExp (fun x => (-weightedSum w x) * (if weightedSum w x < 0 then (1 : ℝ) else 0)) =
            cubeExp (fun x => |weightedSum w x|) := by
          rw [← cubeExp_add]; congr 1; funext x
          rcases lt_trichotomy (weightedSum w x) 0 with hlt | heq | hgt
          · rw [if_neg (not_lt.mpr hlt.le), if_pos hlt, abs_of_neg hlt]; ring
          · rw [heq]; simp
          · rw [if_pos hgt, if_neg (not_lt.mpr hgt.le), abs_of_pos hgt]; ring
        linarith
      have hEA_ge : q₀ * cubeExp (fun x => |weightedSum w x|) ≤
          cubeExp (fun x => weightedSum w x * (if ltf w τ₀ x = true then (1 : ℝ) else 0)) := by
        have hEA_nn : 0 ≤ cubeExp (fun x => weightedSum w x * (if ltf w τ₀ x = true then (1 : ℝ) else 0)) :=
          cubeExp_nonneg fun x => by
            unfold ltf; simp only [decide_eq_true_eq]
            split_ifs with h1
            · linarith [hsub_pos x h1]
            · simp
        rw [hhalf_abs] at hrearr
        nlinarith
      have hkh := weighted_khintchine_L1 w
      have hid := weighted_influence_identity hw τ₀
      have h1mq : 1 - q₀ ≤ 1 := by linarith
      have h2q : 2 * q₀ * (1 - q₀) ≤ 2 * q₀ := by nlinarith
      calc 2 * q₀ * (1 - q₀) * weightL2 w
          ≤ (2 * q₀) * (Real.sqrt 3 * cubeExp (fun x => |weightedSum w x|)) :=
            mul_le_mul h2q hkh (Real.sqrt_nonneg _) (by linarith)
        _ = Real.sqrt 3 * (2 * (q₀ * cubeExp (fun x => |weightedSum w x|))) := by ring
        _ ≤ Real.sqrt 3 * (2 * cubeExp (fun x => weightedSum w x * (if ltf w τ₀ x = true then (1 : ℝ) else 0))) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
        _ = Real.sqrt 3 * ∑ j : Fin M, w j * coordInfluence (ltf w τ₀) j := by rw [hid]
  by_cases hq_le : q ≤ 1 / 2
  · exact hle_half τ hq_le
  · push Not at hq_le
    by_cases hq1 : q = 1
    · rw [hq1]; simp only [sub_self, mul_zero, zero_mul]
      refine mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (hw j) (cubeExp_nonneg fun _ => by split_ifs <;> norm_num))
    · have hneg_S : ∀ x : Fin M → Bool, weightedSum w (fun j => !(x j)) = -weightedSum w x := by
        intro x; unfold weightedSum; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [pmBit_not]; ring
      let S_pos := (Finset.univ : Finset (Fin M → Bool)).filter (fun x => -τ < weightedSum w x)
      have hS_ne : S_pos.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hall : ∀ x : Fin M → Bool, ltf w τ x = true := by
          intro x
          have hmem : (fun j => !(x j)) ∉ S_pos := by rw [hemp]; simp
          simp only [S_pos, Finset.mem_filter, Finset.mem_univ, true_and, hneg_S, not_lt] at hmem
          unfold ltf; simp only [decide_eq_true_eq]; linarith
        have hq_eq1 : q = 1 := by
          dsimp only [q]
          have h1 : (fun x : Fin M → Bool => if ltf w τ x = true then (1 : ℝ) else 0) = fun _ => 1 :=
            funext fun x => by simp [hall x]
          rw [h1]; exact cubeExp_const 1
        exact hq1 hq_eq1
      set τ' : ℝ := (S_pos.image (weightedSum w)).min' (hS_ne.image _)
      have hltf_dual : ∀ x : Fin M → Bool, ltf w τ' x = !(ltf w τ (fun j => !(x j))) := by
        intro x
        unfold ltf
        have hiff : τ' ≤ weightedSum w x ↔ ¬ (τ ≤ weightedSum w (fun j => !(x j))) := by
          rw [hneg_S, not_le]
          constructor
          · intro h
            have hmin : -τ < τ' := by
              have hmem := Finset.min'_mem (S_pos.image (weightedSum w)) (hS_ne.image _)
              rcases Finset.mem_image.mp hmem with ⟨y, hy, hy_eq⟩
              dsimp only [τ']
              rw [← hy_eq]
              exact (Finset.mem_filter.mp hy).2
            linarith
          · intro h
            have hx_mem : weightedSum w x ∈ S_pos.image (weightedSum w) :=
              Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩, rfl⟩
            exact Finset.min'_le _ _ hx_mem
        cases h1 : decide (τ ≤ weightedSum w (fun j => !(x j))) <;> simp_all
      let negE : (Fin M → Bool) ≃ (Fin M → Bool) :=
        ⟨fun x j => !(x j), fun x j => !(x j),
         fun x => by ext j; simp, fun x => by ext j; simp⟩
      have hq'_eq : cubeExp (fun x => if ltf w τ' x = true then (1 : ℝ) else 0) = 1 - q := by
        simp_rw [hltf_dual]
        have h1 : cubeExp (fun x => if (!(ltf w τ (fun j => !(x j)))) = true then (1 : ℝ) else 0) =
            cubeExp (fun x => 1 - (if ltf w τ (negE x) = true then (1 : ℝ) else 0)) := by
          congr 1; funext x; dsimp only [negE, Equiv.coe_fn_mk]
          cases ltf w τ (fun j => !(x j)) <;> norm_num
        rw [h1, cubeExp_sub, cubeExp_const]
        congr 1; unfold q cubeExp; congr 1
        exact Fintype.sum_equiv negE _ _ fun _ => rfl
      have hI'_eq : ∀ j : Fin M, coordInfluence (ltf w τ') j = coordInfluence (ltf w τ) j := by
        intro j
        unfold coordInfluence; congr 1
        refine Fintype.sum_equiv negE _ _ fun x => ?_
        have hflip_neg : (fun k => !(flipCoord x j k)) = flipCoord (negE x) j := by
          ext k; by_cases h : k = j <;> simp [flipCoord, negE, h]
        rw [hltf_dual x, hltf_dual (flipCoord x j), hflip_neg]
        cases ltf w τ (negE x) <;> cases ltf w τ (flipCoord (negE x) j) <;> simp
      have hdual := hle_half τ' (by rw [hq'_eq]; linarith)
      simp only [hq'_eq, hI'_eq] at hdual
      have heq : 2 * (1 - q) * (1 - (1 - q)) * weightL2 w = 2 * q * (1 - q) * weightL2 w := by ring
      linarith

/-! ### Part 4: Elementary Noise-Sensitivity Bounds & Resampling Coupling -/

/-- For any Boolean function `h` and any `δ ∈ [0, 1]`, `NS_δ(h) ≤ δ * I_flip(h)` (hybrid telescoping path). -/
private lemma noiseSensitivity_le_mul_totalInfluence {M : ℕ} (h : (Fin M → Bool) → Bool)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    noiseSensitivity δ h ≤ δ * totalInfluence h := by
  let hybrid : ℕ → (Fin M → Bool) → (Fin M → Bool) → (Fin M → Bool) :=
    fun k x y j => if (j : ℕ) < k then y j else x j
  have hpath : ∀ x y : Fin M → Bool,
      (if h x ≠ h y then (1 : ℝ) else 0) ≤
        ∑ k : Fin M, if h (hybrid k x y) ≠ h (hybrid (k + 1) x y) then (1 : ℝ) else 0 := by
    intro x y
    by_cases hxy : h x = h y
    · rw [if_neg (not_not.mpr hxy)]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · rw [if_pos hxy]
      have h0 : hybrid 0 x y = x := by ext j; simp [hybrid]
      have hM : hybrid M x y = y := by ext j; simp [hybrid, j.isLt]
      have hex : ∃ k : Fin M, h (hybrid k x y) ≠ h (hybrid (k + 1) x y) := by
        by_contra hall; push Not at hall
        have hind : ∀ m : ℕ, m ≤ M → h (hybrid m x y) = h x := by
          intro m hm
          induction m with
          | zero => rw [h0]
          | succ m ih =>
            have hlt : m < M := by omega
            have hstep := hall ⟨m, hlt⟩
            exact hstep.symm.trans (ih (by omega))
        exact hxy ((hind M le_rfl).symm.trans (by rw [hM]))
      rcases hex with ⟨k₀, hk₀⟩
      calc (1 : ℝ) = if h (hybrid k₀ x y) ≠ h (hybrid (k₀ + 1) x y) then 1 else 0 := (if_pos hk₀).symm
        _ ≤ ∑ k : Fin M, if h (hybrid k x y) ≠ h (hybrid (k + 1) x y) then (1 : ℝ) else 0 :=
          Finset.single_le_sum
            (f := fun k : Fin M => if h (hybrid k x y) ≠ h (hybrid (k + 1) x y) then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ k₀)
  have hkern_nn : ∀ x y : Fin M → Bool, 0 ≤ ∏ j : Fin M, if y j = x j then (1 - δ) else δ :=
    fun x y => Finset.prod_nonneg fun j _ => by split_ifs <;> linarith
  have hstep : ∀ k : Fin M,
      ((2 : ℝ) ^ M)⁻¹ * ∑ x : Fin M → Bool, ∑ y : Fin M → Bool,
        (∏ j : Fin M, if y j = x j then (1 - δ) else δ) *
          (if h (hybrid k x y) ≠ h (hybrid (k + 1) x y) then (1 : ℝ) else 0) =
      δ * coordInfluence h k := by
    intro k
    let e : (Fin M → Bool) × (Fin M → Bool) ≃ (Fin M → Bool) × (Fin M → Bool) :=
      { toFun := fun p =>
          (fun j => if (j : ℕ) < (k : ℕ) then xor (p.1 j) (p.2 j) else p.1 j,
           fun j => if (j : ℕ) < (k : ℕ) then p.1 j else xor (p.1 j) (p.2 j))
        invFun := fun q =>
          (hybrid k q.1 q.2, fun j => xor (q.1 j) (q.2 j))
        left_inv := fun ⟨z, b⟩ => by
          ext j
          · dsimp only [hybrid]; split_ifs <;> rfl
          · dsimp only; split_ifs with hlt
            · cases z j <;> cases b j <;> rfl
            · cases z j <;> cases b j <;> rfl
        right_inv := fun ⟨x, y⟩ => by
          ext j
          · dsimp only [hybrid]; split_ifs with hlt
            · cases x j <;> cases y j <;> rfl
            · rfl
          · dsimp only [hybrid]; split_ifs with hlt
            · rfl
            · cases x j <;> cases y j <;> rfl }
    rw [← Fintype.sum_prod_type']
    have hre := Fintype.sum_equiv e.symm
      (fun p : (Fin M → Bool) × (Fin M → Bool) =>
        (∏ j : Fin M, if p.2 j = p.1 j then (1 - δ) else δ) *
          (if h (hybrid k p.1 p.2) ≠ h (hybrid (k + 1) p.1 p.2) then (1 : ℝ) else 0))
      (fun p : (Fin M → Bool) × (Fin M → Bool) =>
        (∏ j : Fin M, if p.2 j = false then (1 - δ) else δ) *
          (if p.2 k = true ∧ h p.1 ≠ h (flipCoord p.1 k) then (1 : ℝ) else 0))
      (fun ⟨x, y⟩ => by
        dsimp only [e, Equiv.coe_fn_symm_mk]
        have hprod : (∏ j : Fin M, if y j = x j then (1 - δ) else δ) =
            ∏ j : Fin M, if xor (x j) (y j) = false then (1 - δ) else δ := by
          refine Finset.prod_congr rfl fun j _ => by cases x j <;> cases y j <;> simp
        have hnext : hybrid (k + 1) x y =
            if xor (x k) (y k) = true then flipCoord (hybrid k x y) k else hybrid k x y := by
          ext j
          by_cases hjk : j = k
          · subst hjk
            cases hxk : x j <;> cases hyk : y j <;> simp [hybrid, flipCoord, hxk, hyk]
          · have hlt_iff : (j : ℕ) < (k : ℕ) + 1 ↔ (j : ℕ) < (k : ℕ) := by
              have hne : (j : ℕ) ≠ (k : ℕ) := fun he => hjk (Fin.ext he)
              omega
            split_ifs with hb
            · simp only [hybrid, flipCoord, Function.update_of_ne hjk, hlt_iff]
            · simp only [hybrid, hlt_iff]
        rw [hprod, hnext]
        by_cases hx : xor (x k) (y k) = true
        · simp [hx]
        · simp [hx])
    rw [hre, Fintype.sum_prod_type]
    have hsplit_b : ∀ z : Fin M → Bool,
        (∑ b : Fin M → Bool,
          (∏ j : Fin M, if b j = false then (1 - δ) else δ) *
            (if b k = true ∧ h z ≠ h (flipCoord z k) then (1 : ℝ) else 0)) =
        δ * (if h z ≠ h (flipCoord z k) then (1 : ℝ) else 0) := by
      intro z
      by_cases hfl : h z ≠ h (flipCoord z k)
      · simp only [eq_true hfl, and_true, ↓reduceIte, mul_one]
        have h1 : ∀ b : Fin M → Bool,
            (∏ j : Fin M, if b j = false then (1 - δ) else δ) * (if b k = true then (1 : ℝ) else 0) =
            ∏ j : Fin M, (if j = k then (if b j = true then δ else 0) else (if b j = false then (1 - δ) else δ)) := by
          intro b
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
          have hrest : (∏ j ∈ Finset.univ.erase k, if b j = false then (1 - δ) else δ) =
              ∏ j ∈ Finset.univ.erase k,
                if j = k then (if b j = true then δ else 0) else (if b j = false then (1 - δ) else δ) :=
            Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]
          rw [hrest, if_pos rfl]
          cases b k <;> simp
        simp_rw [h1]
        rw [← Fintype.prod_sum (fun (j : Fin M) (b : Bool) =>
          if j = k then (if b = true then δ else 0) else (if b = false then (1 - δ) else δ))]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
        have hk_val : (∑ x : Bool, if k = k then (if x = true then δ else 0) else (if x = false then (1 - δ) else δ)) = δ := by
          simp
        have hrest_val : ∏ j ∈ Finset.univ.erase k,
            ∑ x : Bool, (if j = k then (if x = true then δ else 0) else (if x = false then (1 - δ) else δ)) = 1 := by
          refine Finset.prod_eq_one fun j hj => ?_
          simp [Finset.ne_of_mem_erase hj]
        rw [hk_val, hrest_val, mul_one]
      · simp only [hfl, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    simp_rw [hsplit_b, ← Finset.mul_sum]
    unfold coordInfluence; ring
  calc noiseSensitivity δ h
      ≤ ((2 : ℝ) ^ M)⁻¹ * ∑ x : Fin M → Bool, ∑ y : Fin M → Bool,
          (∏ j : Fin M, if y j = x j then (1 - δ) else δ) *
            ∑ k : Fin M, if h (hybrid k x y) ≠ h (hybrid (k + 1) x y) then (1 : ℝ) else 0 := by
        unfold noiseSensitivity
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (hpath x y) (hkern_nn x y)) (by positivity)
    _ = ∑ k : Fin M, ((2 : ℝ) ^ M)⁻¹ * ∑ x : Fin M → Bool, ∑ y : Fin M → Bool,
          (∏ j : Fin M, if y j = x j then (1 - δ) else δ) *
            (if h (hybrid k x y) ≠ h (hybrid (k + 1) x y) then (1 : ℝ) else 0) := by
        have h1 : ∀ x : Fin M → Bool,
            ∑ y : Fin M → Bool, (∏ j : Fin M, if y j = x j then (1 - δ) else δ) *
              ∑ k : Fin M, (if h (hybrid k x y) ≠ h (hybrid (k + 1) x y) then (1 : ℝ) else 0) =
            ∑ k : Fin M, ∑ y : Fin M → Bool, (∏ j : Fin M, if y j = x j then (1 - δ) else δ) *
              (if h (hybrid k x y) ≠ h (hybrid (k + 1) x y) then (1 : ℝ) else 0) := fun x => by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        simp_rw [h1]
        rw [Finset.sum_comm, Finset.mul_sum]
    _ = ∑ k : Fin M, δ * coordInfluence h k := Finset.sum_congr rfl fun k _ => hstep k
    _ = δ * totalInfluence h := (Finset.mul_sum _ _ _).symm

/-- Resampling expansion of `NS_δ(h)` for ANY Boolean function `h` on `Fin M → Bool` (reusing the
exact subcube factorization `mergeFiber` / `splitCubeEquiv` structure). -/
private def mergeSubcube {M : ℕ} (R : Finset (Fin M))
    (z : {j : Fin M // j ∉ R} → Bool) (u : {j : Fin M // j ∈ R} → Bool) : Fin M → Bool :=
  fun j => if hj : j ∈ R then u ⟨j, hj⟩ else z ⟨j, hj⟩

private def splitSubcubeEquiv {M : ℕ} (R : Finset (Fin M)) :
    (Fin M → Bool) ≃ ({j : Fin M // j ∉ R} → Bool) × ({j : Fin M // j ∈ R} → Bool) where
  toFun x := (fun j => x j.1, fun j => x j.1)
  invFun p := mergeSubcube R p.1 p.2
  left_inv x := by ext j; dsimp only [mergeSubcube]; split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨z, u⟩; ext j <;> simp [mergeSubcube, j.2]

private lemma noiseSensitivity_eq_subcube_resampling {M : ℕ} (δ : ℝ) (h : (Fin M → Bool) → Bool) :
    noiseSensitivity δ h =
      ∑ R : Finset (Fin M),
        (2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) *
          (((2 : ℝ) ^ (M - R.card))⁻¹ *
            ∑ z : {j : Fin M // j ∉ R} → Bool,
              let q : ℝ := ((2 : ℝ) ^ R.card)⁻¹ *
                ∑ u : {j : Fin M // j ∈ R} → Bool,
                  if h (mergeSubcube R z u) = true then (1 : ℝ) else 0
              2 * q * (1 - q)) := by
  have hkern : ∀ x y : Fin M → Bool,
      (∏ j : Fin M, if y j = x j then (1 - δ) else δ) =
        ∑ R : Finset (Fin M),
          (2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) *
            ((2 : ℝ) ^ R.card)⁻¹ * (if ∀ j ∉ R, y j = x j then (1 : ℝ) else 0) := by
    intro x y
    have hpt : ∀ j : Fin M,
        (if y j = x j then (1 - δ) else δ) =
          (2 * δ * (2 : ℝ)⁻¹) + (1 - 2 * δ) * (if y j = x j then (1 : ℝ) else 0) := by
      intro j; split_ifs <;> ring
    simp_rw [hpt]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun R _ => ?_
    have hRle : R.card ≤ M := (Finset.card_le_univ R).trans (by simp)
    have hc : (Finset.univ \ R).card = M - R.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
    rw [Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const, hc, mul_pow, inv_pow]
    have hcond : (∏ j ∈ Finset.univ \ R, if y j = x j then (1 : ℝ) else 0) =
        if ∀ j ∉ R, y j = x j then (1 : ℝ) else 0 := by
      by_cases hall : ∀ j ∉ R, y j = x j
      · rw [if_pos hall]
        exact Finset.prod_eq_one fun j hj => if_pos (hall j (Finset.mem_sdiff.mp hj).2)
      · rw [if_neg hall]; push Not at hall
        rcases hall with ⟨j₀, hj₀, hne⟩
        exact Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj₀⟩) (if_neg hne)
    rw [hcond]; ring
  unfold noiseSensitivity
  simp_rw [hkern, Finset.sum_mul]
  conv_lhs => arg 2; arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  have hRle : R.card ≤ M := (Finset.card_le_univ R).trans (by simp)
  have hpow : (2 : ℝ) ^ (M - R.card) * (2 : ℝ) ^ R.card = (2 : ℝ) ^ M := by
    rw [← pow_add, show M - R.card + R.card = M by omega]
  have hinner :
      ∑ x : Fin M → Bool, ∑ y : Fin M → Bool,
        (if ∀ j ∉ R, y j = x j then (1 : ℝ) else 0) * (if h x ≠ h y then (1 : ℝ) else 0) =
      ∑ z : {j : Fin M // j ∉ R} → Bool,
        ∑ u : {j : Fin M // j ∈ R} → Bool, ∑ v : {j : Fin M // j ∈ R} → Bool,
          if h (mergeSubcube R z u) ≠ h (mergeSubcube R z v) then (1 : ℝ) else 0 := by
    refine (Fintype.sum_equiv (splitSubcubeEquiv R) _
      (fun p => ∑ y : Fin M → Bool,
        (if ∀ j ∉ R, y j = mergeSubcube R p.1 p.2 j then (1 : ℝ) else 0) *
          (if h (mergeSubcube R p.1 p.2) ≠ h y then (1 : ℝ) else 0))
      (fun x => by
        have hx : mergeSubcube R (splitSubcubeEquiv R x).1 (splitSubcubeEquiv R x).2 = x :=
          (splitSubcubeEquiv R).left_inv x
        rw [hx])).trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => ?_
    refine (Fintype.sum_equiv (splitSubcubeEquiv R) _
      (fun q => (if ∀ j ∉ R, mergeSubcube R q.1 q.2 j = mergeSubcube R z u j then (1 : ℝ) else 0) *
        (if h (mergeSubcube R z u) ≠ h (mergeSubcube R q.1 q.2) then (1 : ℝ) else 0))
      (fun y => by
        have hy : mergeSubcube R (splitSubcubeEquiv R y).1 (splitSubcubeEquiv R y).2 = y :=
          (splitSubcubeEquiv R).left_inv y
        rw [hy])).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single z]
    · refine Finset.sum_congr rfl fun v _ => ?_
      have h1 : ∀ j ∉ R, mergeSubcube R z v j = mergeSubcube R z u j := fun j hj => by
        simp [mergeSubcube, hj]
      rw [if_pos h1, one_mul]
    · intro z' _ hz'
      refine Finset.sum_eq_zero fun v _ => ?_
      have hne : ¬ ∀ j ∉ R, mergeSubcube R z' v j = mergeSubcube R z u j := by
        intro hall; apply hz'; ext ⟨j, hj⟩
        simpa [mergeSubcube, hj] using hall j hj
      rw [if_neg hne, zero_mul]
    · intro hz; exact absurd (Finset.mem_univ z) hz
  have hvar_eq : ∀ z : {j : Fin M // j ∉ R} → Bool,
      ((2 : ℝ) ^ R.card)⁻¹ * ((2 : ℝ) ^ R.card)⁻¹ *
        (∑ u : {j : Fin M // j ∈ R} → Bool, ∑ v : {j : Fin M // j ∈ R} → Bool,
          if h (mergeSubcube R z u) ≠ h (mergeSubcube R z v) then (1 : ℝ) else 0) =
      let q : ℝ := ((2 : ℝ) ^ R.card)⁻¹ *
        ∑ u : {j : Fin M // j ∈ R} → Bool, if h (mergeSubcube R z u) = true then (1 : ℝ) else 0
      2 * q * (1 - q) := by
    intro z
    set S1 : ℝ := ∑ u : {j : Fin M // j ∈ R} → Bool, if h (mergeSubcube R z u) = true then (1 : ℝ) else 0
    set S0 : ℝ := ∑ u : {j : Fin M // j ∈ R} → Bool, if h (mergeSubcube R z u) = false then (1 : ℝ) else 0
    have hcardR : (Fintype.card ({j : Fin M // j ∈ R} → Bool) : ℝ) = (2 : ℝ) ^ R.card := by
      rw [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      norm_cast
    have hS01 : S1 + S0 = (2 : ℝ) ^ R.card := by
      dsimp only [S1, S0]; rw [← Finset.sum_add_distrib]
      have h1 : ∀ u : {j : Fin M // j ∈ R} → Bool,
          (if h (mergeSubcube R z u) = true then (1 : ℝ) else 0) +
            (if h (mergeSubcube R z u) = false then (1 : ℝ) else 0) = 1 :=
        fun u => by cases h (mergeSubcube R z u) <;> norm_num
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcardR]
    have hpair : (∑ u : {j : Fin M // j ∈ R} → Bool, ∑ v : {j : Fin M // j ∈ R} → Bool,
        if h (mergeSubcube R z u) ≠ h (mergeSubcube R z v) then (1 : ℝ) else 0) = 2 * S1 * S0 := by
      have hpt : ∀ u v : {j : Fin M // j ∈ R} → Bool,
          (if h (mergeSubcube R z u) ≠ h (mergeSubcube R z v) then (1 : ℝ) else 0) =
            (if h (mergeSubcube R z u) = true then (1 : ℝ) else 0) *
              (if h (mergeSubcube R z v) = false then (1 : ℝ) else 0) +
            (if h (mergeSubcube R z u) = false then (1 : ℝ) else 0) *
              (if h (mergeSubcube R z v) = true then (1 : ℝ) else 0) := by
        intro u v; cases h (mergeSubcube R z u) <;> cases h (mergeSubcube R z v) <;> norm_num
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      dsimp only [S1, S0]; ring
    rw [hpair]
    dsimp only
    have hS0_eq : ((2 : ℝ) ^ R.card)⁻¹ * S0 = 1 - ((2 : ℝ) ^ R.card)⁻¹ * S1 := by
      have hpos : (2 : ℝ) ^ R.card ≠ 0 := by positivity
      field_simp [hpos]; linarith
    calc ((2 : ℝ) ^ R.card)⁻¹ * ((2 : ℝ) ^ R.card)⁻¹ * (2 * S1 * S0)
        = 2 * (((2 : ℝ) ^ R.card)⁻¹ * S1) * (((2 : ℝ) ^ R.card)⁻¹ * S0) := by ring
      _ = 2 * (((2 : ℝ) ^ R.card)⁻¹ * S1) * (1 - ((2 : ℝ) ^ R.card)⁻¹ * S1) := by rw [hS0_eq]
  have hpull :
      ((2 : ℝ) ^ M)⁻¹ * ∑ x : Fin M → Bool, ∑ y : Fin M → Bool,
        ((2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) * ((2 : ℝ) ^ R.card)⁻¹ *
          (if ∀ j ∉ R, y j = x j then (1 : ℝ) else 0)) * (if h x ≠ h y then (1 : ℝ) else 0) =
      (2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) *
        (((2 : ℝ) ^ (M - R.card))⁻¹ *
          ∑ z : {j : Fin M // j ∉ R} → Bool,
            ((2 : ℝ) ^ R.card)⁻¹ * ((2 : ℝ) ^ R.card)⁻¹ *
              ∑ u : {j : Fin M // j ∈ R} → Bool, ∑ v : {j : Fin M // j ∈ R} → Bool,
                if h (mergeSubcube R z u) ≠ h (mergeSubcube R z v) then (1 : ℝ) else 0) := by
    have hre : ∀ x y : Fin M → Bool,
        ((2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) * ((2 : ℝ) ^ R.card)⁻¹ *
          (if ∀ j ∉ R, y j = x j then (1 : ℝ) else 0)) * (if h x ≠ h y then (1 : ℝ) else 0) =
        ((2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) * ((2 : ℝ) ^ R.card)⁻¹) *
          ((if ∀ j ∉ R, y j = x j then (1 : ℝ) else 0) * (if h x ≠ h y then (1 : ℝ) else 0)) :=
      fun _ _ => by ring
    simp_rw [hre, ← Finset.mul_sum]
    rw [hinner, ← hpow, mul_inv]
    ring
  rw [hpull]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun z _ => hvar_eq z

/-! ### Part 5: Elementary Multiplicative Chernoff Bound for Weighted Subsets -/

/-- Elementary inequality `e^{-u} ≤ 1 - (3/4) * u` for `u ∈ [0, 1/2]`. -/
private lemma exp_neg_le_one_sub_three_quarters {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-u) ≤ 1 - (3 / 4 : ℝ) * u := by
  have hexp_ge : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg hu0 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hprod : 1 ≤ (1 - (3 / 4 : ℝ) * u) * (1 + u + u ^ 2 / 2) := by
    have h1 : (1 - (3 / 4 : ℝ) * u) * (1 + u + u ^ 2 / 2) - 1 =
        (1 / 4 : ℝ) * u * (1 - u - (3 / 2 : ℝ) * u ^ 2) := by ring
    have h2 : 0 ≤ 1 - u - (3 / 2 : ℝ) * u ^ 2 := by nlinarith
    have h3 : 0 ≤ (1 / 4 : ℝ) * u * (1 - u - (3 / 2 : ℝ) * u ^ 2) := by positivity
    linarith
  have hle : 1 ≤ (1 - (3 / 4 : ℝ) * u) * Real.exp u :=
    hprod.trans (mul_le_mul_of_nonneg_left hexp_ge (by linarith))
  rw [Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos u)).mpr (by linarith)

/-- Multiplicative Chernoff bound for `W_{-j} = ∑_{k ∈ R \ {j}} w_k^2` under `p = 2δ` product measure. -/
private lemma weighted_chernoff_expectation_bound {M : ℕ} {w : Fin M → ℝ}
    (hw_nn : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : Fin M, (w k) ^ 2 = 1)
    {η δ : ℝ} (hη_pos : 0 < η) (hw_le : ∀ k, w k ≤ η)
    (hδ_lo : 2 * η ^ 2 < δ) (hδ_hi : δ ≤ 1 / 2) (j : Fin M) :
    Real.sqrt 3 * w j *
      ∑ R : Finset (Fin M),
        (2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) *
          (if j ∈ R then (Real.sqrt (∑ k ∈ R, (w k) ^ 2))⁻¹ else 0) ≤
      8 * η * Real.sqrt δ := by
  have hδ_pos : 0 < δ := lt_trans (by positivity) hδ_lo
  by_cases hwj0 : w j = 0
  · rw [hwj0]; simp only [mul_zero, zero_mul]; positivity
  have hwj_pos : 0 < w j := lt_of_le_of_ne (hw_nn j) (Ne.symm hwj0)
  have h2δ_nn : 0 ≤ 2 * δ := by linarith
  have h1m2δ_nn : 0 ≤ 1 - 2 * δ := by linarith
  set U : Finset (Fin M) := Finset.univ.erase j
  have hreidx :
      (∑ R : Finset (Fin M),
        (2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) *
          (if j ∈ R then (Real.sqrt (∑ k ∈ R, (w k) ^ 2))⁻¹ else 0)) =
      (2 * δ) * ∑ R' ∈ U.powerset,
        (2 * δ) ^ R'.card * (1 - 2 * δ) ^ (U.card - R'.card) *
          (Real.sqrt ((w j) ^ 2 + ∑ k ∈ R', (w k) ^ 2))⁻¹ := by
    have hif : ∀ R : Finset (Fin M),
        (2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) *
          (if j ∈ R then (Real.sqrt (∑ k ∈ R, (w k) ^ 2))⁻¹ else 0) =
        if j ∈ R then (2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) *
          (Real.sqrt (∑ k ∈ R, (w k) ^ 2))⁻¹ else 0 := fun R => by split_ifs <;> ring
    simp_rw [hif, ← Finset.sum_filter]
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun R _ => R.erase j) ?_ ?_ ?_ ?_
    · intro R hR
      rw [Finset.mem_powerset]
      intro k hk; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, Finset.mem_univ _⟩
    · intro R₁ hR₁ R₂ hR₂ heq
      have h1 : j ∈ R₁ := (Finset.mem_filter.mp hR₁).2
      have h2 : j ∈ R₂ := (Finset.mem_filter.mp hR₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    · intro R' hR'
      have hjR' : j ∉ R' := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hR' h)).1 rfl
      exact ⟨insert j R', Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩,
        Finset.erase_insert hjR'⟩
    · intro R hR
      have hjR : j ∈ R := (Finset.mem_filter.mp hR).2
      have hRle : R.card ≤ M := (Finset.card_le_univ R).trans (by simp)
      have hcard_er : (R.erase j).card + 1 = R.card := Finset.card_erase_add_one hjR
      have hUcard : U.card = M - 1 := by
        dsimp only [U]; rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
      have hsub_eq : M - R.card = U.card - (R.erase j).card := by omega
      have hsum_er : ∑ k ∈ R, (w k) ^ 2 = (w j) ^ 2 + ∑ k ∈ R.erase j, (w k) ^ 2 :=
        (Finset.add_sum_erase R (fun k => (w k) ^ 2) hjR).symm
      rw [hsub_eq, ← hcard_er, pow_succ, hsum_er]; ring
  rw [hreidx]
  set Wrest : ℝ := ∑ k ∈ U, (w k) ^ 2
  have hWrest_eq : Wrest = 1 - (w j) ^ 2 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun k => (w k) ^ 2) (Finset.mem_univ j)
    dsimp only [Wrest, U]; linarith
  have hwj_sq_lt : (w j) ^ 2 < 1 / 4 := by
    have h1 : (w j) ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (hw_nn j) (hw_le j) 2
    linarith
  set μ : ℝ := 2 * δ * Wrest
  have hμ_ge : (3 / 2 : ℝ) * δ ≤ μ := by
    dsimp only [μ]; rw [hWrest_eq]; nlinarith
  have hsplit_pt : ∀ R' ∈ U.powerset,
      (Real.sqrt ((w j) ^ 2 + ∑ k ∈ R', (w k) ^ 2))⁻¹ ≤
        2 / Real.sqrt (3 * δ) +
        (w j)⁻¹ * (if ∑ k ∈ R', (w k) ^ 2 < μ / 2 then (1 : ℝ) else 0) := by
    intro R' _
    by_cases hbad : ∑ k ∈ R', (w k) ^ 2 < μ / 2
    · rw [if_pos hbad, mul_one]
      have h1 : (Real.sqrt ((w j) ^ 2 + ∑ k ∈ R', (w k) ^ 2))⁻¹ ≤ (w j)⁻¹ := by
        have hsq : w j ≤ Real.sqrt ((w j) ^ 2 + ∑ k ∈ R', (w k) ^ 2) := by
          have hnn : 0 ≤ ∑ k ∈ R', (w k) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg (w k)
          calc w j = Real.sqrt ((w j) ^ 2) := (Real.sqrt_sq hwj_pos.le).symm
            _ ≤ Real.sqrt ((w j) ^ 2 + ∑ k ∈ R', (w k) ^ 2) := Real.sqrt_le_sqrt (by linarith)
        exact inv_anti₀ hwj_pos hsq
      have h2 : 0 ≤ 2 / Real.sqrt (3 * δ) := by positivity
      linarith
    · rw [if_neg hbad, mul_zero, add_zero]
      push Not at hbad
      have hge : (3 / 4 : ℝ) * δ ≤ (w j) ^ 2 + ∑ k ∈ R', (w k) ^ 2 := by nlinarith [sq_nonneg (w j)]
      have hsqrt_ge : Real.sqrt (3 * δ) / 2 ≤ Real.sqrt ((w j) ^ 2 + ∑ k ∈ R', (w k) ^ 2) := by
        have hrew : Real.sqrt (3 * δ) / 2 = Real.sqrt ((3 / 4 : ℝ) * δ) := by
          rw [show (3 / 4 : ℝ) * δ = (3 * δ) / 4 by ring, Real.sqrt_div (by positivity),
              show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hrew]; exact Real.sqrt_le_sqrt hge
      have hinv := inv_anti₀ (by positivity) hsqrt_ge
      rw [inv_div] at hinv
      exact hinv
  have hprob_one :
      ∑ R' ∈ U.powerset, (2 * δ) ^ R'.card * (1 - 2 * δ) ^ (U.card - R'.card) = 1 := by
    calc ∑ R' ∈ U.powerset, (2 * δ) ^ R'.card * (1 - 2 * δ) ^ (U.card - R'.card)
        = ∑ R' ∈ U.powerset, (∏ _k ∈ R', (2 * δ)) * ∏ _k ∈ U \ R', (1 - 2 * δ) := by
          refine Finset.sum_congr rfl fun R' hR' => ?_
          rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff,
              Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hR')]
      _ = ∏ _k ∈ U, (2 * δ + (1 - 2 * δ)) := (Finset.prod_add _ _ U).symm
      _ = 1 := Finset.prod_eq_one fun _ _ => by ring
  -- Chernoff bound on bad event probability: `Pr[W(R') < μ/2] ≤ exp(-3δ / (16 η^2))`.
  have hbad_prob :
      ∑ R' ∈ U.powerset, (2 * δ) ^ R'.card * (1 - 2 * δ) ^ (U.card - R'.card) *
        (if ∑ k ∈ R', (w k) ^ 2 < μ / 2 then (1 : ℝ) else 0) ≤
      Real.exp (-(3 * δ) / (16 * η ^ 2)) := by
    set t : ℝ := 1 / (2 * η ^ 2)
    have ht_pos : 0 < t := by positivity
    -- Markov: `1_{W < μ/2} ≤ exp(t * (μ/2 - W))`
    have hmarkov : ∀ R' ∈ U.powerset,
        (if ∑ k ∈ R', (w k) ^ 2 < μ / 2 then (1 : ℝ) else 0) ≤
          Real.exp (t * (μ / 2)) * ∏ k ∈ R', Real.exp (-(t * (w k) ^ 2)) := by
      intro R' _
      rw [← Real.exp_sum, ← Real.exp_add]
      split_ifs with hlt
      · rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left (show ∑ k ∈ R', (w k) ^ 2 ≤ μ / 2 from hlt.le) ht_pos.le
        linarith
      · exact (Real.exp_pos _).le
    -- Exact product MGF: `∑_{R' ⊆ U} (2δ)^|R'| (1-2δ)^{|U|-|R'|} ∏_{k∈R'} e^{-t w_k^2} = ∏_{k∈U} (1 - 2δ + 2δ e^{-t w_k^2})`.
    have hmgf_eq :
        (∑ R' ∈ U.powerset, (2 * δ) ^ R'.card * (1 - 2 * δ) ^ (U.card - R'.card) *
          ∏ k ∈ R', Real.exp (-(t * (w k) ^ 2))) =
        ∏ k ∈ U, (2 * δ * Real.exp (-(t * (w k) ^ 2)) + (1 - 2 * δ)) := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun R' hR' => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_sdiff,
          Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hR')]
      ring
    -- Per-coordinate bound via `exp_neg_le_one_sub_three_quarters`!
    have hcoord : ∀ k ∈ U,
        2 * δ * Real.exp (-(t * (w k) ^ 2)) + (1 - 2 * δ) ≤
          Real.exp (-(3 / 4 : ℝ) * δ * ((w k) ^ 2 / η ^ 2)) := by
      intro k _
      have hu0 : 0 ≤ t * (w k) ^ 2 := by positivity
      have hu1 : t * (w k) ^ 2 ≤ 1 / 2 := by
        dsimp only [t]
        have hwk_sq : (w k) ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (hw_nn k) (hw_le k) 2
        rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hexp := exp_neg_le_one_sub_three_quarters hu0 hu1
      have h1 : 2 * δ * Real.exp (-(t * (w k) ^ 2)) + (1 - 2 * δ) ≤
          1 - (3 / 4 : ℝ) * δ * ((w k) ^ 2 / η ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hexp h2δ_nn
        have hsimp : 2 * δ * (1 - (3 / 4 : ℝ) * (t * (w k) ^ 2)) + (1 - 2 * δ) =
            1 - (3 / 4 : ℝ) * δ * ((w k) ^ 2 / η ^ 2) := by
          dsimp only [t]; field_simp [hη_pos.ne']; ring
        linarith
      exact h1.trans (by linarith [Real.add_one_le_exp (-(3 / 4 : ℝ) * δ * ((w k) ^ 2 / η ^ 2))])
    calc ∑ R' ∈ U.powerset, (2 * δ) ^ R'.card * (1 - 2 * δ) ^ (U.card - R'.card) *
            (if ∑ k ∈ R', (w k) ^ 2 < μ / 2 then (1 : ℝ) else 0)
        ≤ Real.exp (t * (μ / 2)) * ∑ R' ∈ U.powerset, (2 * δ) ^ R'.card * (1 - 2 * δ) ^ (U.card - R'.card) *
            ∏ k ∈ R', Real.exp (-(t * (w k) ^ 2)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun R' hR' => ?_
          have hwt : 0 ≤ (2 * δ) ^ R'.card * (1 - 2 * δ) ^ (U.card - R'.card) := by positivity
          have hm := mul_le_mul_of_nonneg_left (hmarkov R' hR') hwt
          linarith
      _ = Real.exp (t * (μ / 2)) * ∏ k ∈ U, (2 * δ * Real.exp (-(t * (w k) ^ 2)) + (1 - 2 * δ)) := by
          rw [hmgf_eq]
      _ ≤ Real.exp (t * (μ / 2)) * ∏ k ∈ U, Real.exp (-(3 / 4 : ℝ) * δ * ((w k) ^ 2 / η ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun k _ => by positivity) hcoord) (Real.exp_pos _).le
      _ = Real.exp (t * (μ / 2) + ∑ k ∈ U, (-(3 / 4 : ℝ) * δ * ((w k) ^ 2 / η ^ 2))) := by
          rw [← Real.exp_sum, ← Real.exp_add]
      _ ≤ Real.exp (-(3 * δ) / (16 * η ^ 2)) := by
          apply Real.exp_le_exp.mpr
          have hsum_k : ∑ k ∈ U, (-(3 / 4 : ℝ) * δ * ((w k) ^ 2 / η ^ 2)) =
              -(3 / 8 : ℝ) * (μ / η ^ 2) := by
            have h1 : ∀ k ∈ U, -(3 / 4 : ℝ) * δ * ((w k) ^ 2 / η ^ 2) =
                (-(3 / 4 : ℝ) * δ / η ^ 2) * (w k) ^ 2 := fun _ _ => by ring
            rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
            dsimp only [μ, Wrest]; ring
          rw [hsum_k]
          have hsimp : t * (μ / 2) + -(3 / 8 : ℝ) * (μ / η ^ 2) = -(1 / 8 : ℝ) * (μ / η ^ 2) := by
            dsimp only [t]; ring
          rw [hsimp]
          have hdiv : (3 / 2 : ℝ) * δ / η ^ 2 ≤ μ / η ^ 2 :=
            div_le_div_of_nonneg_right hμ_ge (by positivity)
          linarith [show -(1 / 8 : ℝ) * ((3 / 2 : ℝ) * δ / η ^ 2) = -(3 * δ) / (16 * η ^ 2) by ring]
  -- Exact perfect-square bound: `2 * √3 * δ * exp(-3δ / (16 η^2)) ≤ 4 * η * √δ`!
  have hbad_final : Real.sqrt 3 * (2 * δ) * Real.exp (-(3 * δ) / (16 * η ^ 2)) ≤ 4 * η * Real.sqrt δ := by
    set x : ℝ := Real.sqrt δ / η
    have hx_pos : 0 < x := by positivity
    have hx_sq : x ^ 2 = δ / η ^ 2 := by
      dsimp only [x]; rw [div_pow, Real.sq_sqrt hδ_pos.le]
    have hexp_ge : 1 + (3 / 16 : ℝ) * x ^ 2 ≤ Real.exp ((3 * δ) / (16 * η ^ 2)) := by
      have h := Real.add_one_le_exp ((3 * δ) / (16 * η ^ 2))
      have heq : (3 / 16 : ℝ) * x ^ 2 = (3 * δ) / (16 * η ^ 2) := by rw [hx_sq]; ring
      linarith
    have hsq_magic : 2 * Real.sqrt 3 * x ≤ 4 * (1 + (3 / 16 : ℝ) * x ^ 2) := by
      have hnn : 0 ≤ (2 - (Real.sqrt 3 / 2) * x) ^ 2 := sq_nonneg _
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    have h1 : 2 * Real.sqrt 3 * x * Real.exp (-(3 * δ) / (16 * η ^ 2)) ≤ 4 := by
      have hneg : -(3 * δ) / (16 * η ^ 2) = -((3 * δ) / (16 * η ^ 2)) := by ring
      rw [hneg, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      exact hsq_magic.trans (mul_le_mul_of_nonneg_left hexp_ge (by norm_num))
    have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ η * Real.sqrt δ)
    have hL : 2 * Real.sqrt 3 * x * Real.exp (-(3 * δ) / (16 * η ^ 2)) * (η * Real.sqrt δ) =
        Real.sqrt 3 * (2 * δ) * Real.exp (-(3 * δ) / (16 * η ^ 2)) := by
      dsimp only [x]
      have hsqδ : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ_pos.le
      field_simp [hη_pos.ne']
      nlinarith
    linarith
  -- Combine good (`4 η √δ`) + bad (`4 η √δ`) = `8 η √δ`!
  have hgood_final : Real.sqrt 3 * w j * (2 * δ) * (2 / Real.sqrt (3 * δ)) ≤ 4 * η * Real.sqrt δ := by
    have hsqrt_mul : Real.sqrt (3 * δ) = Real.sqrt 3 * Real.sqrt δ := Real.sqrt_mul (by norm_num) δ
    have hL : Real.sqrt 3 * w j * (2 * δ) * (2 / Real.sqrt (3 * δ)) = 4 * w j * Real.sqrt δ := by
      rw [hsqrt_mul]
      have hsqδ : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ_pos.le
      have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hδne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ_pos).ne'
      field_simp [h3ne, hδne]
      nlinarith
    rw [hL]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw_le j) (by norm_num)) (Real.sqrt_nonneg _)
  have hsum_le :
      (∑ R' ∈ U.powerset,
        (2 * δ) ^ R'.card * (1 - 2 * δ) ^ (U.card - R'.card) *
          (Real.sqrt ((w j) ^ 2 + ∑ k ∈ R', (w k) ^ 2))⁻¹) ≤
      2 / Real.sqrt (3 * δ) + (w j)⁻¹ * Real.exp (-(3 * δ) / (16 * η ^ 2)) := by
    calc _ ≤ ∑ R' ∈ U.powerset,
            (2 * δ) ^ R'.card * (1 - 2 * δ) ^ (U.card - R'.card) *
              (2 / Real.sqrt (3 * δ) +
                (w j)⁻¹ * (if ∑ k ∈ R', (w k) ^ 2 < μ / 2 then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun R' hR' => mul_le_mul_of_nonneg_left (hsplit_pt R' hR') (by positivity)
      _ = (∑ R' ∈ U.powerset, (2 * δ) ^ R'.card * (1 - 2 * δ) ^ (U.card - R'.card)) * (2 / Real.sqrt (3 * δ)) +
          (w j)⁻¹ * ∑ R' ∈ U.powerset, (2 * δ) ^ R'.card * (1 - 2 * δ) ^ (U.card - R'.card) *
            (if ∑ k ∈ R', (w k) ^ 2 < μ / 2 then (1 : ℝ) else 0) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun R' _ => by ring
      _ ≤ 2 / Real.sqrt (3 * δ) + (w j)⁻¹ * Real.exp (-(3 * δ) / (16 * η ^ 2)) := by
          rw [hprob_one, one_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hbad_prob (inv_nonneg.mpr hwj_pos.le))
  calc Real.sqrt 3 * w j * ((2 * δ) * ∑ R' ∈ U.powerset,
          (2 * δ) ^ R'.card * (1 - 2 * δ) ^ (U.card - R'.card) *
            (Real.sqrt ((w j) ^ 2 + ∑ k ∈ R', (w k) ^ 2))⁻¹)
      ≤ Real.sqrt 3 * w j * ((2 * δ) * (2 / Real.sqrt (3 * δ) + (w j)⁻¹ * Real.exp (-(3 * δ) / (16 * η ^ 2)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le h2δ_nn) (by positivity)
    _ = Real.sqrt 3 * w j * (2 * δ) * (2 / Real.sqrt (3 * δ)) +
        Real.sqrt 3 * (2 * δ) * Real.exp (-(3 * δ) / (16 * η ^ 2)) := by
        have hwne : w j ≠ 0 := hwj_pos.ne'
        field_simp [hwne]
    _ ≤ 4 * η * Real.sqrt δ + 4 * η * Real.sqrt δ := add_le_add hgood_final hbad_final
    _ = 8 * η * Real.sqrt δ := by ring

/-! ### Part 6: Main Theorems (`Theorem R2-1` and `Theorem R2-2`) -/

/-- **Theorem R2-1 (Universal Weighted Biased Peres Noise-Sensitivity Theorem — Zero External Citations):**
For **every** linear threshold function `h(x) = decide (τ ≤ ∑ j, w j * pmBit (x j))` on `Bool^M`
with arbitrary nonzero weights `w : Fin M → ℝ` and arbitrary threshold `τ : ℝ`, letting
`η(w) = ‖w‖_∞ / ‖w‖_2`, for every noise rate `δ ∈ [0, 1/2]`:
```
NS_δ(h) ≤ 8 * η(w) * √δ * I_flip(h).
``` -/
theorem weighted_biased_peres_noise_sensitivity {M : ℕ} (w : Fin M → ℝ) (τ : ℝ)
    (hw : ∃ j : Fin M, w j ≠ 0) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    noiseSensitivity δ (ltf w τ) ≤
      8 * weightEta w * Real.sqrt δ * totalInfluence (ltf w τ) := by
  rcases hw with ⟨j₀, hj₀⟩
  have hM_pos : 0 < M := Fin.pos j₀
  have hW_pos : 0 < ∑ j : Fin M, (w j) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
      (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j₀))
  have hL2_pos : 0 < weightL2 w := Real.sqrt_pos.mpr hW_pos
  let σ : (Fin M → Bool) ≃ (Fin M → Bool) :=
    { toFun := fun x j => if w j < 0 then !(x j) else x j
      invFun := fun x j => if w j < 0 then !(x j) else x j
      left_inv := fun x => by ext j; dsimp only; split_ifs <;> simp
      right_inv := fun x => by ext j; dsimp only; split_ifs <;> simp }
  set v : Fin M → ℝ := fun j => |w j| / weightL2 w
  set τ₁ : ℝ := τ / weightL2 w
  have hv_nn : ∀ j, 0 ≤ v j := fun j => div_nonneg (abs_nonneg _) hL2_pos.le
  have hv_sum : ∑ j : Fin M, (v j) ^ 2 = 1 := by
    dsimp only [v]
    simp_rw [div_pow, sq_abs, ← Finset.sum_div]
    unfold weightL2; rw [Real.sq_sqrt hW_pos.le, div_self hW_pos.ne']
  have hv_le_eta : ∀ j, v j ≤ weightEta w := by
    intro j; dsimp only [v, weightEta, weightLInf]
    rw [dif_pos hM_pos]
    exact div_le_div_of_nonneg_right
      (Finset.le_sup' (f := fun k => |w k|) (Finset.mem_univ j)) hL2_pos.le
  have heta_pos : 0 < weightEta w := by
    have h1 : 0 < v j₀ := div_pos (abs_pos.mpr hj₀) hL2_pos
    exact lt_of_lt_of_le h1 (hv_le_eta j₀)
  have hltf_equiv : ∀ x : Fin M → Bool, ltf w τ (σ x) = ltf v τ₁ x := by
    intro x; unfold ltf
    have hsum : weightedSum w (σ x) = weightL2 w * weightedSum v x := by
      unfold weightedSum; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [σ, v, Equiv.coe_fn_mk]
      split_ifs with hlt
      · rw [pmBit_not, abs_of_neg hlt]; field_simp [hL2_pos.ne']
      · rw [abs_of_nonneg (not_lt.mp hlt)]; field_simp [hL2_pos.ne']
    rw [hsum]; dsimp only [τ₁]
    simp only [decide_eq_decide]
    rw [div_le_iff₀' hL2_pos]
  have hNS_eq : noiseSensitivity δ (ltf w τ) = noiseSensitivity δ (ltf v τ₁) := by
    unfold noiseSensitivity; congr 1
    refine Fintype.sum_equiv σ.symm _ _ fun x => ?_
    refine Fintype.sum_equiv σ.symm _ _ fun y => ?_
    have hprod : (∏ j : Fin M, if y j = x j then (1 - δ) else δ) =
        ∏ j : Fin M, if σ.symm y j = σ.symm x j then (1 - δ) else δ := by
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [σ, Equiv.coe_fn_symm_mk]
      split_ifs <;> cases x j <;> cases y j <;> simp_all
    have hx : σ (σ.symm x) = x := σ.apply_symm_apply x
    have hy : σ (σ.symm y) = y := σ.apply_symm_apply y
    rw [hprod, ← hltf_equiv (σ.symm x), ← hltf_equiv (σ.symm y), hx, hy]
  have hI_eq : totalInfluence (ltf w τ) = totalInfluence (ltf v τ₁) := by
    unfold totalInfluence
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold coordInfluence; congr 1
    refine Fintype.sum_equiv σ.symm _ _ fun x => ?_
    have hflip : σ (flipCoord (σ.symm x) j) = flipCoord x j := by
      ext k; dsimp only [σ, flipCoord, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      by_cases hkj : k = j
      · subst hkj; simp only [Function.update_self]; split_ifs <;> simp
      · simp only [Function.update_of_ne hkj]; split_ifs <;> simp
    rw [← hltf_equiv (σ.symm x), ← hltf_equiv (flipCoord (σ.symm x) j), σ.apply_symm_apply, hflip]
  rw [hNS_eq, hI_eq]
  set η : ℝ := weightEta w
  by_cases hsmall : δ ≤ 2 * η ^ 2
  · have hI_nn : 0 ≤ totalInfluence (ltf v τ₁) :=
      Finset.sum_nonneg fun _ _ => cubeExp_nonneg fun _ => by split_ifs <;> norm_num
    have hns := noiseSensitivity_le_mul_totalInfluence (ltf v τ₁) hδ0 (by linarith)
    have hδ_le : δ ≤ 8 * η * Real.sqrt δ := by
      have hsq : Real.sqrt δ ≤ Real.sqrt (2 * η ^ 2) := Real.sqrt_le_sqrt hsmall
      have h2 : Real.sqrt (2 * η ^ 2) = Real.sqrt 2 * η := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq heta_pos.le]
      have hsqrt2 : Real.sqrt 2 ≤ 8 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hrt : Real.sqrt δ ≤ 8 * η := hsq.trans (by rw [h2]; nlinarith)
      calc δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ0).symm
        _ ≤ (8 * η) * Real.sqrt δ := mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg _)
    exact hns.trans (mul_le_mul_of_nonneg_right hδ_le hI_nn)
  push Not at hsmall
  rw [noiseSensitivity_eq_subcube_resampling δ (ltf v τ₁)]
  have h2δ_nn : 0 ≤ 2 * δ := by linarith
  have h1m2δ_nn : 0 ≤ 1 - 2 * δ := by linarith
  have hfiber_R : ∀ R : Finset (Fin M),
      (((2 : ℝ) ^ (M - R.card))⁻¹ *
        ∑ z : {j : Fin M // j ∉ R} → Bool,
          let q : ℝ := ((2 : ℝ) ^ R.card)⁻¹ *
            ∑ u : {j : Fin M // j ∈ R} → Bool,
              if ltf v τ₁ (mergeSubcube R z u) = true then (1 : ℝ) else 0
          2 * q * (1 - q)) ≤
      Real.sqrt 3 *
        ∑ j : Fin M, v j * coordInfluence (ltf v τ₁) j *
          (if j ∈ R then (Real.sqrt (∑ k ∈ R, (v k) ^ 2))⁻¹ else 0) := by
    intro R
    set WR : ℝ := ∑ k ∈ R, (v k) ^ 2
    by_cases hWR0 : WR = 0
    · have hv0 : ∀ k ∈ R, v k = 0 := fun k hk => by
        have hle : (v k) ^ 2 ≤ WR := Finset.single_le_sum (fun _ _ => sq_nonneg _) hk
        have hsq0 : (v k) ^ 2 = 0 := le_antisymm (hle.trans hWR0.le) (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsq0
      have hzero : ∀ z : {j : Fin M // j ∉ R} → Bool,
          (let q : ℝ := ((2 : ℝ) ^ R.card)⁻¹ *
            ∑ u : {j : Fin M // j ∈ R} → Bool,
              if ltf v τ₁ (mergeSubcube R z u) = true then (1 : ℝ) else 0
          2 * q * (1 - q)) = 0 := by
        intro z
        have hconst : ∀ u : {j : Fin M // j ∈ R} → Bool,
            weightedSum v (mergeSubcube R z u) =
              ∑ k ∈ Finset.univ.filter (fun k => k ∉ R), v k * pmBit (mergeSubcube R z u k) := by
          intro u; unfold weightedSum
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => k ∉ R)]
          have h0 : ∑ k ∈ Finset.univ.filter (fun k => ¬ k ∉ R), v k * pmBit (mergeSubcube R z u k) = 0 :=
            Finset.sum_eq_zero fun k hk => by
              have hkR : k ∈ R := not_not.mp (Finset.mem_filter.mp hk).2
              rw [hv0 k hkR, zero_mul]
          linarith
        have hsame : ∀ u₁ u₂ : {j : Fin M // j ∈ R} → Bool,
            ltf v τ₁ (mergeSubcube R z u₁) = ltf v τ₁ (mergeSubcube R z u₂) := by
          intro u₁ u₂; unfold ltf; rw [hconst u₁, hconst u₂]
          have hseq : ∑ k ∈ Finset.univ.filter (fun k => k ∉ R), v k * pmBit (mergeSubcube R z u₁ k) =
              ∑ k ∈ Finset.univ.filter (fun k => k ∉ R), v k * pmBit (mergeSubcube R z u₂ k) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkR : k ∉ R := (Finset.mem_filter.mp hk).2
            simp [mergeSubcube, hkR]
          rw [hseq]
        let u₀ : {j : Fin M // j ∈ R} → Bool := fun _ => false
        have hcardR : (Fintype.card ({j : Fin M // j ∈ R} → Bool) : ℝ) = (2 : ℝ) ^ R.card := by
          rw [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
          norm_cast
        dsimp only
        cases hu0 : ltf v τ₁ (mergeSubcube R z u₀)
        · have hall : ∀ u, ltf v τ₁ (mergeSubcube R z u) = false := fun u => (hsame u u₀).trans hu0
          simp [hall]
        · have hall : ∀ u, ltf v τ₁ (mergeSubcube R z u) = true := fun u => (hsame u u₀).trans hu0
          simp only [hall, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcardR]
          rw [inv_mul_cancel₀ (by positivity)]; ring
      simp_rw [hzero, Finset.sum_const_zero, mul_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hv_nn j) (cubeExp_nonneg fun _ => by split_ifs <;> norm_num))
          (by split_ifs <;> positivity))
    · have hWR_pos : 0 < WR := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hWR0)
      have hsqrtWR_pos : 0 < Real.sqrt WR := Real.sqrt_pos.mpr hWR_pos
      let eR : Fin R.card ≃ {j : Fin M // j ∈ R} := (R.orderIsoOfFin rfl).toEquiv
      let vR : Fin R.card → ℝ := fun a => v (eR a).1
      have hvR_nn : ∀ a, 0 ≤ vR a := fun a => hv_nn _
      have hvR_L2 : weightL2 vR = Real.sqrt WR := by
        unfold weightL2; congr 1
        dsimp only [vR, WR]
        rw [Fintype.sum_equiv eR (fun a => (v (eR a).1) ^ 2) (fun j => (v j.1) ^ 2) (fun _ => rfl)]
        exact Finset.sum_coe_sort R (fun k => (v k) ^ 2)
      have hper_z : ∀ z : {j : Fin M // j ∉ R} → Bool,
          (let q : ℝ := ((2 : ℝ) ^ R.card)⁻¹ *
            ∑ u : {j : Fin M // j ∈ R} → Bool,
              if ltf v τ₁ (mergeSubcube R z u) = true then (1 : ℝ) else 0
          2 * q * (1 - q)) ≤
          Real.sqrt 3 * (Real.sqrt WR)⁻¹ *
            ∑ a : Fin R.card, vR a *
              coordInfluence (fun u : Fin R.card → Bool => ltf v τ₁ (mergeSubcube R z (u ∘ eR.symm))) a := by
        intro z
        let τz : ℝ := τ₁ - ∑ j : {k : Fin M // k ∉ R}, v j.1 * pmBit (z j)
        have hltf_z : ∀ u : Fin R.card → Bool,
            ltf v τ₁ (mergeSubcube R z (u ∘ eR.symm)) = ltf vR τz u := by
          intro u; unfold ltf
          have hsum_eq : weightedSum v (mergeSubcube R z (u ∘ eR.symm)) =
              weightedSum vR u + ∑ j : {k : Fin M // k ∉ R}, v j.1 * pmBit (z j) := by
            unfold weightedSum
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => k ∈ R)]
            congr 1
            · symm
              refine Finset.sum_bij (fun a _ => (eR a).1) ?_ ?_ ?_ ?_
              · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eR a).2⟩
              · intro a₁ _ a₂ _ heq; exact eR.injective (Subtype.ext heq)
              · intro k hk
                exact ⟨eR.symm ⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, by simp⟩
              · intro a _
                dsimp only [vR]
                simp only [mergeSubcube, (eR a).2, ↓reduceDIte, Function.comp_apply]
                have hsym : eR.symm ⟨(eR a).1, (eR a).2⟩ = a := eR.symm_apply_apply a
                rw [hsym]
            · symm
              refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
              · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
              · intro j₁ _ j₂ _ heq; exact Subtype.ext heq
              · intro k hk; exact ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩
              · intro j _; simp [mergeSubcube, j.2]
          rw [hsum_eq]; dsimp only [τz]; simp only [decide_eq_decide]; constructor <;> intro h <;> linarith
        have hstep3 := ltf_var_mul_L2_le_weighted_influence hvR_nn τz
        rw [hvR_L2] at hstep3
        let fEquiv : (Fin R.card → Bool) ≃ ({j : Fin M // j ∈ R} → Bool) :=
          Equiv.arrowCongr eR (Equiv.refl Bool)
        have hq_match :
            ((2 : ℝ) ^ R.card)⁻¹ *
              (∑ u : {j : Fin M // j ∈ R} → Bool, if ltf v τ₁ (mergeSubcube R z u) = true then (1 : ℝ) else 0) =
            cubeExp (fun u : Fin R.card → Bool => if ltf vR τz u = true then (1 : ℝ) else 0) := by
          unfold cubeExp; congr 1; symm
          exact Fintype.sum_equiv fEquiv _ _ fun u => by
            change (if ltf vR τz u = true then (1 : ℝ) else 0) =
              if ltf v τ₁ (mergeSubcube R z (u ∘ eR.symm)) = true then 1 else 0
            rw [hltf_z u]
        have hI_match : ∀ a : Fin R.card,
            coordInfluence (fun u : Fin R.card → Bool => ltf v τ₁ (mergeSubcube R z (u ∘ eR.symm))) a =
              coordInfluence (ltf vR τz) a := fun a => by
          unfold coordInfluence; congr 1
          refine Finset.sum_congr rfl fun u _ => by dsimp only; simp only [hltf_z]
        simp_rw [hI_match]
        dsimp only at hstep3 ⊢
        rw [hq_match]
        have hmul := mul_le_mul_of_nonneg_right hstep3 (inv_nonneg.mpr hsqrtWR_pos.le)
        rw [mul_assoc, mul_inv_cancel₀ hsqrtWR_pos.ne', mul_one] at hmul
        linarith
      have havg_I : ∀ a : Fin R.card,
          ((2 : ℝ) ^ (M - R.card))⁻¹ *
            ∑ z : {j : Fin M // j ∉ R} → Bool,
              coordInfluence (fun u : Fin R.card → Bool => ltf v τ₁ (mergeSubcube R z (u ∘ eR.symm))) a =
          coordInfluence (ltf v τ₁) (eR a).1 := by
        intro a
        have hRle : R.card ≤ M := (Finset.card_le_univ R).trans (by simp)
        have hpow : (2 : ℝ) ^ (M - R.card) * (2 : ℝ) ^ R.card = (2 : ℝ) ^ M := by
          rw [← pow_add, show M - R.card + R.card = M by omega]
        unfold coordInfluence
        rw [← Finset.mul_sum, ← mul_assoc, ← mul_inv, hpow]
        congr 1
        rw [← Fintype.sum_prod_type']
        let fEquiv : (Fin R.card → Bool) ≃ ({j : Fin M // j ∈ R} → Bool) :=
          Equiv.arrowCongr eR (Equiv.refl Bool)
        let bigEquiv : (({j : Fin M // j ∉ R} → Bool) × (Fin R.card → Bool)) ≃ (Fin M → Bool) :=
          (Equiv.prodCongr (Equiv.refl _) fEquiv).trans (splitSubcubeEquiv R).symm
        refine Fintype.sum_equiv bigEquiv _ _ fun ⟨z, u⟩ => ?_
        have hbig : bigEquiv (z, u) = mergeSubcube R z (u ∘ eR.symm) := rfl
        have hflip : mergeSubcube R z ((flipCoord u a) ∘ eR.symm) = flipCoord (mergeSubcube R z (u ∘ eR.symm)) (eR a).1 := by
          ext j
          by_cases hjR : j ∈ R
          · by_cases hja : j = (eR a).1
            · subst hja
              simp only [mergeSubcube, hjR, ↓reduceDIte, Function.comp_apply, flipCoord, Function.update_self]
              have hsym : eR.symm ⟨(eR a).1, hjR⟩ = a := eR.symm_apply_apply a
              rw [hsym, Function.update_self]
            · simp only [mergeSubcube, hjR, ↓reduceDIte, Function.comp_apply, flipCoord, Function.update_of_ne hja]
              have hne : eR.symm ⟨j, hjR⟩ ≠ a := fun h => hja (by
                have h1 := congrArg (fun b => (eR b).1) h
                simpa using h1)
              rw [Function.update_of_ne hne]
          · have hja : j ≠ (eR a).1 := fun h => hjR (h ▸ (eR a).2)
            simp only [mergeSubcube, hjR, ↓reduceDIte, flipCoord, Function.update_of_ne hja]
        dsimp only
        simp only [hbig, hflip]
      calc (((2 : ℝ) ^ (M - R.card))⁻¹ *
            ∑ z : {j : Fin M // j ∉ R} → Bool,
              let q : ℝ := ((2 : ℝ) ^ R.card)⁻¹ *
                ∑ u : {j : Fin M // j ∈ R} → Bool,
                  if ltf v τ₁ (mergeSubcube R z u) = true then (1 : ℝ) else 0
              2 * q * (1 - q))
          ≤ ((2 : ℝ) ^ (M - R.card))⁻¹ *
              ∑ z : {j : Fin M // j ∉ R} → Bool,
                Real.sqrt 3 * (Real.sqrt WR)⁻¹ *
                  ∑ a : Fin R.card, vR a *
                    coordInfluence (fun u : Fin R.card → Bool => ltf v τ₁ (mergeSubcube R z (u ∘ eR.symm))) a :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hper_z z) (by positivity)
        _ = Real.sqrt 3 * (Real.sqrt WR)⁻¹ *
              ∑ a : Fin R.card, vR a * coordInfluence (ltf v τ₁) (eR a).1 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            have h1 : ∀ a : Fin R.card,
                ((2 : ℝ) ^ (M - R.card))⁻¹ *
                  ∑ z : {j : Fin M // j ∉ R} → Bool,
                    vR a * coordInfluence (fun u : Fin R.card → Bool => ltf v τ₁ (mergeSubcube R z (u ∘ eR.symm))) a =
                vR a * coordInfluence (ltf v τ₁) (eR a).1 := fun a => by
              rw [← Finset.mul_sum, ← mul_assoc, mul_comm _ (vR a), mul_assoc, havg_I a]
            rw [← mul_assoc, mul_comm _ (Real.sqrt 3 * (Real.sqrt WR)⁻¹), mul_assoc, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun a _ => h1 a
        _ = Real.sqrt 3 * ∑ j : Fin M, v j * coordInfluence (ltf v τ₁) j *
              (if j ∈ R then (Real.sqrt WR)⁻¹ else 0) := by
            rw [mul_assoc]; congr 1
            rw [Finset.mul_sum]
            have hL : ∑ a : Fin R.card, (Real.sqrt WR)⁻¹ * (vR a * coordInfluence (ltf v τ₁) (eR a).1) =
                ∑ j ∈ R, v j * coordInfluence (ltf v τ₁) j * (Real.sqrt WR)⁻¹ := by
              rw [Fintype.sum_equiv eR _ (fun j : {k : Fin M // k ∈ R} =>
                v j.1 * coordInfluence (ltf v τ₁) j.1 * (Real.sqrt WR)⁻¹) (fun a => by dsimp only [vR]; ring)]
              exact Finset.sum_coe_sort R (fun j => v j * coordInfluence (ltf v τ₁) j * (Real.sqrt WR)⁻¹)
            have hif : ∀ j : Fin M,
                v j * coordInfluence (ltf v τ₁) j * (if j ∈ R then (Real.sqrt WR)⁻¹ else 0) =
                if j ∈ R then v j * coordInfluence (ltf v τ₁) j * (Real.sqrt WR)⁻¹ else 0 :=
              fun j => by split_ifs <;> ring
            rw [hL]; simp_rw [hif, ← Finset.sum_filter]
            have hflt : Finset.univ.filter (fun j : Fin M => j ∈ R) = R := by ext j; simp
            rw [hflt]
  -- Swap `∑ R` and `∑ j` and apply `weighted_chernoff_expectation_bound` to each `j`!
  calc ∑ R : Finset (Fin M),
          (2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) *
            (((2 : ℝ) ^ (M - R.card))⁻¹ *
              ∑ z : {j : Fin M // j ∉ R} → Bool,
                let q : ℝ := ((2 : ℝ) ^ R.card)⁻¹ *
                  ∑ u : {j : Fin M // j ∈ R} → Bool,
                    if ltf v τ₁ (mergeSubcube R z u) = true then (1 : ℝ) else 0
                2 * q * (1 - q))
      ≤ ∑ R : Finset (Fin M),
          (2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) *
            (Real.sqrt 3 * ∑ j : Fin M, v j * coordInfluence (ltf v τ₁) j *
              (if j ∈ R then (Real.sqrt (∑ k ∈ R, (v k) ^ 2))⁻¹ else 0)) :=
        Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (hfiber_R R) (by positivity)
    _ = ∑ j : Fin M,
          (Real.sqrt 3 * v j *
            ∑ R : Finset (Fin M),
              (2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) *
                (if j ∈ R then (Real.sqrt (∑ k ∈ R, (v k) ^ 2))⁻¹ else 0)) *
          coordInfluence (ltf v τ₁) j := by
        have hre : ∀ R : Finset (Fin M),
            (2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) *
              (Real.sqrt 3 * ∑ j : Fin M, v j * coordInfluence (ltf v τ₁) j *
                (if j ∈ R then (Real.sqrt (∑ k ∈ R, (v k) ^ 2))⁻¹ else 0)) =
            ∑ j : Fin M,
              (Real.sqrt 3 * v j * ((2 * δ) ^ R.card * (1 - 2 * δ) ^ (M - R.card) *
                (if j ∈ R then (Real.sqrt (∑ k ∈ R, (v k) ^ 2))⁻¹ else 0))) *
              coordInfluence (ltf v τ₁) j := fun R => by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hre]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ ∑ j : Fin M, (8 * η * Real.sqrt δ) * coordInfluence (ltf v τ₁) j := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hI_nn : 0 ≤ coordInfluence (ltf v τ₁) j := cubeExp_nonneg fun _ => by split_ifs <;> norm_num
        exact mul_le_mul_of_nonneg_right
          (weighted_chernoff_expectation_bound hv_nn hv_sum heta_pos hv_le_eta hsmall hδ1 j) hI_nn
    _ = 8 * η * Real.sqrt δ * totalInfluence (ltf v τ₁) := (Finset.mul_sum _ _ _).symm

/-- **Theorem R2-2 (2-Line Monotone Derivative Domination Lemma — Zero External Citations):**
Let `C ⊆ Fin n` be a clause with weights `w : Fin n → ℝ` satisfying `∀ i ∈ C, 1 ≤ w i`,
threshold `τ : ℝ`, linear form `S_C(x) = ∑ i ∈ C, w i * pmBit (x i)`, and LTF
`h(x) = decide (τ ≤ S_C(x))`. Then for **every** monotone increasing nonnegative function
`G : (Fin n → Bool) → ℝ`:
```
∑ i ∈ C, E[∂_i h(x) * G(x^{i+})] ≤ 2 * E[S_C(x) * 1_{h(x)} * G(x)].
``` -/
theorem monotone_derivative_domination {n : ℕ} (C : Finset (Fin n)) (w : Fin n → ℝ) (τ : ℝ)
    (hw : ∀ i ∈ C, 1 ≤ w i)
    (G : (Fin n → Bool) → ℝ)
    (hG_nn : ∀ x, 0 ≤ G x)
    (hG_mono : ∀ x i, G (Function.update x i false) ≤ G (Function.update x i true)) :
    let S : (Fin n → Bool) → ℝ := fun x => ∑ i ∈ C, w i * pmBit (x i)
    let h : (Fin n → Bool) → Bool := fun x => decide (τ ≤ S x)
    ∑ i ∈ C,
      cubeExp (fun x =>
        (if h (Function.update x i true) = true ∧ h (Function.update x i false) = false
          then (1 : ℝ) else 0) * G (Function.update x i true)) ≤
      2 * cubeExp (fun x => S x * (if h x = true then (1 : ℝ) else 0) * G x) := by
  intro S h
  -- Line 1: For each `i ∈ C`, `2 E[x_i h(x) G(x)] = E[∂_i h(x) G(x^{i+})] + E[h(x^{i-}) ∂_i G(x)] ≥ E[∂_i h(x) G(x^{i+})]`.
  have hper : ∀ i ∈ C,
      cubeExp (fun x =>
        (if h (Function.update x i true) = true ∧ h (Function.update x i false) = false
          then (1 : ℝ) else 0) * G (Function.update x i true)) ≤
      2 * cubeExp (fun x => pmBit (x i) * ((if h x = true then (1 : ℝ) else 0) * G x)) := by
    intro i hi
    rw [cubeExp_pmBit_mul i, show 2 * ((1 / 2 : ℝ) * (cubeExp (fun x =>
        (if h (Function.update x i true) = true then (1 : ℝ) else 0) * G (Function.update x i true)) -
      cubeExp (fun x =>
        (if h (Function.update x i false) = true then (1 : ℝ) else 0) * G (Function.update x i false)))) =
      cubeExp (fun x =>
        (if h (Function.update x i true) = true then (1 : ℝ) else 0) * G (Function.update x i true) -
        (if h (Function.update x i false) = true then (1 : ℝ) else 0) * G (Function.update x i false)) by
      rw [cubeExp_sub]; ring]
    refine cubeExp_mono fun x => ?_
    have hS_mono : S (Function.update x i false) ≤ S (Function.update x i true) := by
      dsimp only [S]
      refine Finset.sum_le_sum fun j hj => ?_
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self, pmBit, ↓reduceIte, Bool.false_eq_true]; linarith [hw j hj]
      · rw [Function.update_of_ne hji, Function.update_of_ne hji]
    have hh_mono : h (Function.update x i false) = true → h (Function.update x i true) = true := by
      dsimp only [h]; simp only [decide_eq_true_eq]; exact fun h1 => h1.trans hS_mono
    cases ht : h (Function.update x i true) <;> cases hf : h (Function.update x i false)
    · simp
    · exfalso; have := hh_mono hf; simp [ht] at this
    · simp
    · simp only [Bool.true_eq_false, and_false, ↓reduceIte, zero_mul, one_mul, sub_nonneg]
      exact hG_mono x i
  -- Line 2: Multiply by `w i ≥ 1` and sum over `i ∈ C`!
  calc ∑ i ∈ C, cubeExp (fun x =>
          (if h (Function.update x i true) = true ∧ h (Function.update x i false) = false
            then (1 : ℝ) else 0) * G (Function.update x i true))
      ≤ ∑ i ∈ C, w i * (2 * cubeExp (fun x => pmBit (x i) * ((if h x = true then (1 : ℝ) else 0) * G x))) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hnn : 0 ≤ cubeExp (fun x =>
            (if h (Function.update x i true) = true ∧ h (Function.update x i false) = false
              then (1 : ℝ) else 0) * G (Function.update x i true)) :=
          cubeExp_nonneg fun x => mul_nonneg (by split_ifs <;> norm_num) (hG_nn _)
        have h1 := mul_le_mul_of_nonneg_right (hw i hi) hnn
        rw [one_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (hper i hi) (by linarith [hw i hi]))
    _ = 2 * ∑ i ∈ C, cubeExp (fun x => (w i * pmBit (x i)) * ((if h x = true then (1 : ℝ) else 0) * G x)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show (fun x : Fin n → Bool => (w i * pmBit (x i)) * ((if h x = true then (1 : ℝ) else 0) * G x)) =
            fun x => w i * (pmBit (x i) * ((if h x = true then (1 : ℝ) else 0) * G x)) by funext x; ring]
        rw [cubeExp_const_mul]; ring
    _ = 2 * cubeExp (fun x => S x * (if h x = true then (1 : ℝ) else 0) * G x) := by
        congr 1; rw [← cubeExp_finset_sum]
        congr 1; funext x; dsimp only [S]; rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring

#print axioms weighted_biased_peres_noise_sensitivity
#print axioms monotone_derivative_domination

end Standalone.WeightedBiasedPeres
