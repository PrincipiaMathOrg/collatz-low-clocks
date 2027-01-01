import Mathlib.Tactic
import Mathlib.Algebra.Order.Ring.Abs

/-!
Finite Greenwood / ECE / spread / isotonic / Kaplan-Meier sandwich
algebra (lean-083a3b2111dc).

Abstract finite examples plus the general KM sandwich for hazards in
`[0,1]`.  No census constants are asserted and persistence is not
established: identification with any route quantity, both Row314
callbacks and ChartAsk remain explicit unproved links.

All delegated numbers were verified by exact rational arithmetic
before formalizing; no false form was found.
-/

namespace GreenwoodEceKmFiniteAlgebra

/-- Kaplan-Meier product `∏ (1 - h)` over a finite hazard list. -/
def kmProd : List ℚ → ℚ
  | [] => 1
  | h :: hs => (1 - h) * kmProd hs

/-- Total hazard `H = ∑ h`. -/
def hazardSum : List ℚ → ℚ
  | [] => 0
  | h :: hs => h + hazardSum hs

/-- Companion product `∏ (1 + h)`. -/
def plusProd : List ℚ → ℚ
  | [] => 1
  | h :: hs => (1 + h) * plusProd hs

theorem hazardSum_nonneg {hs : List ℚ} (h : ∀ x ∈ hs, 0 ≤ x) :
    0 ≤ hazardSum hs := by
  induction hs with
  | nil => simp [hazardSum]
  | cons a hs ih =>
      simp only [hazardSum]
      have ha : 0 ≤ a := h a (by simp)
      have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      linarith

theorem kmProd_nonneg {hs : List ℚ} (h : ∀ x ∈ hs, x ≤ 1) :
    0 ≤ kmProd hs := by
  induction hs with
  | nil => simp [kmProd]
  | cons a hs ih =>
      simp only [kmProd]
      have ha : a ≤ 1 := h a (by simp)
      have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      positivity

/-- Lower KM sandwich (Weierstrass): `1 - H ≤ ∏ (1 - h)`. -/
theorem one_sub_hazardSum_le_kmProd {hs : List ℚ}
    (h0 : ∀ x ∈ hs, 0 ≤ x) (h1 : ∀ x ∈ hs, x ≤ 1) :
    1 - hazardSum hs ≤ kmProd hs := by
  induction hs with
  | nil => simp [hazardSum, kmProd]
  | cons a hs ih =>
      have ha0 : 0 ≤ a := h0 a (by simp)
      have ha1 : a ≤ 1 := h1 a (by simp)
      have ih' := ih (fun x hx => h0 x (List.mem_cons_of_mem a hx))
        (fun x hx => h1 x (List.mem_cons_of_mem a hx))
      have hsum : 0 ≤ hazardSum hs :=
        hazardSum_nonneg (fun x hx => h0 x (List.mem_cons_of_mem a hx))
      have hstep : (1 - hazardSum hs) * (1 - a) ≤ kmProd hs * (1 - a) :=
        mul_le_mul_of_nonneg_right ih' (by linarith)
      simp only [hazardSum, kmProd]
      have hprod : a * hazardSum hs ≥ 0 := mul_nonneg ha0 hsum
      nlinarith [hstep, hprod]

/-- `1 + H ≤ ∏ (1 + h)` for nonnegative hazards. -/
theorem one_add_hazardSum_le_plusProd {hs : List ℚ}
    (h0 : ∀ x ∈ hs, 0 ≤ x) :
    1 + hazardSum hs ≤ plusProd hs := by
  induction hs with
  | nil => simp [hazardSum, plusProd]
  | cons a hs ih =>
      have ha0 : 0 ≤ a := h0 a (by simp)
      have ih' := ih (fun x hx => h0 x (List.mem_cons_of_mem a hx))
      have hsum : 0 ≤ hazardSum hs :=
        hazardSum_nonneg (fun x hx => h0 x (List.mem_cons_of_mem a hx))
      have hstep : (1 + hazardSum hs) * (1 + a) ≤ plusProd hs * (1 + a) :=
        mul_le_mul_of_nonneg_right ih' (by linarith)
      simp only [hazardSum, plusProd]
      have hprod : a * hazardSum hs ≥ 0 := mul_nonneg ha0 hsum
      nlinarith [hstep, hprod]

/-- `∏ (1 - h) * ∏ (1 + h) ≤ 1` for hazards in `[0,1]`, since each
factor pair is `1 - h^2 ∈ [0,1]`. -/
theorem kmProd_mul_plusProd_le_one {hs : List ℚ}
    (h0 : ∀ x ∈ hs, 0 ≤ x) (h1 : ∀ x ∈ hs, x ≤ 1) :
    kmProd hs * plusProd hs ≤ 1 := by
  induction hs with
  | nil => simp [kmProd, plusProd]
  | cons a hs ih =>
      have ha0 : 0 ≤ a := h0 a (by simp)
      have ha1 : a ≤ 1 := h1 a (by simp)
      have ih' := ih (fun x hx => h0 x (List.mem_cons_of_mem a hx))
        (fun x hx => h1 x (List.mem_cons_of_mem a hx))
      have hkm : 0 ≤ kmProd hs :=
        kmProd_nonneg (fun x hx => h1 x (List.mem_cons_of_mem a hx))
      have hplus : 0 ≤ plusProd hs := by
        have := one_add_hazardSum_le_plusProd
          (fun x hx => h0 x (List.mem_cons_of_mem a hx))
        have hsum : 0 ≤ hazardSum hs :=
          hazardSum_nonneg (fun x hx => h0 x (List.mem_cons_of_mem a hx))
        linarith
      have hpair : (1 - a) * (1 + a) ≤ 1 := by nlinarith [sq_nonneg a]
      have hpair0 : 0 ≤ (1 - a) * (1 + a) := by positivity
      simp only [kmProd, plusProd]
      calc (1 - a) * kmProd hs * ((1 + a) * plusProd hs)
          = ((1 - a) * (1 + a)) * (kmProd hs * plusProd hs) := by ring
        _ ≤ 1 * 1 :=
            mul_le_mul hpair ih' (mul_nonneg hkm hplus) (by norm_num)
        _ = 1 := by norm_num

/-- Upper KM sandwich: `∏ (1 - h) ≤ 1 / (1 + H)`. -/
theorem kmProd_le_one_div_one_add_hazardSum {hs : List ℚ}
    (h0 : ∀ x ∈ hs, 0 ≤ x) (h1 : ∀ x ∈ hs, x ≤ 1) :
    kmProd hs ≤ 1 / (1 + hazardSum hs) := by
  have hsum : 0 ≤ hazardSum hs := hazardSum_nonneg h0
  have hkm : 0 ≤ kmProd hs := kmProd_nonneg h1
  have hplus := one_add_hazardSum_le_plusProd h0
  have hmul : kmProd hs * (1 + hazardSum hs) ≤ 1 := by
    calc kmProd hs * (1 + hazardSum hs)
        ≤ kmProd hs * plusProd hs :=
          mul_le_mul_of_nonneg_left hplus hkm
      _ ≤ 1 := kmProd_mul_plusProd_le_one h0 h1
  rw [le_div_iff₀ (by linarith : (0 : ℚ) < 1 + hazardSum hs)]
  linarith [hmul]

/-- Full KM sandwich. -/
theorem km_sandwich {hs : List ℚ}
    (h0 : ∀ x ∈ hs, 0 ≤ x) (h1 : ∀ x ∈ hs, x ≤ 1) :
    1 - hazardSum hs ≤ kmProd hs ∧
      kmProd hs ≤ 1 / (1 + hazardSum hs) :=
  ⟨one_sub_hazardSum_le_kmProd h0 h1,
    kmProd_le_one_div_one_add_hazardSum h0 h1⟩

/-! ### Greenwood examples

Greenwood: `S = ∏ (1 - d/n)`, `sum = ∑ d / (n * (n - d))`,
`var = S^2 * sum`. -/

theorem greenwood_10_1_9_1 :
    (1 - 1 / 10 : ℚ) * (1 - 1 / 9) = 4 / 5 ∧
    1 / (10 * (10 - 1) : ℚ) + 1 / (9 * (9 - 1)) = 1 / 40 ∧
    (4 / 5 : ℚ) ^ 2 * (1 / 40) = 2 / 125 := by
  norm_num

theorem greenwood_n10_d9 :
    (1 - 9 / 10 : ℚ) = 1 / 10 ∧
    9 / (10 * (10 - 9) : ℚ) = 9 / 10 ∧
    (1 / 10 : ℚ) ^ 2 * (9 / 10) = 9 / 1000 ∧
    (9 / 1000 : ℚ) / (1 / 10) ^ 2 = 9 / 10 := by
  norm_num

/-! ### ECE / MCE / CITL examples -/

/-- Masses `9/10, 1/10`, gaps `0, 1`: ECE `= 1/10`, MCE `= 1`. -/
theorem ece_example :
    (9 / 10 : ℚ) * |0| + (1 / 10) * |1| = 1 / 10 ∧
    max |(0 : ℚ)| |1| = 1 := by
  norm_num

/-- Merging equal-mass gaps `+1, -1`: ECE drops `1 → 0`. -/
theorem ece_merging_example :
    (1 / 2 : ℚ) * |1| + (1 / 2) * |-1| = 1 ∧
    |(1 / 2 : ℚ) * 1 + (1 / 2) * (-1)| = 0 := by
  norm_num

/-- Two-bin CITL bound: signed calibration-in-the-large is dominated
by ECE for nonnegative masses. -/
theorem abs_citl_le_ece_two {m₁ m₂ g₁ g₂ : ℚ}
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) :
    |m₁ * g₁ + m₂ * g₂| ≤ m₁ * |g₁| + m₂ * |g₂| := by
  calc |m₁ * g₁ + m₂ * g₂|
      ≤ |m₁ * g₁| + |m₂ * g₂| := abs_add_le _ _
    _ = m₁ * |g₁| + m₂ * |g₂| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hm₁, abs_of_nonneg hm₂]

/-- Equal masses, gaps `3/10, -1/10`: `|CITL| = 1/10 ≤ ECE = 1/5`. -/
theorem citl_example :
    |(1 / 2 : ℚ) * (3 / 10) + (1 / 2) * (-1 / 10)| = 1 / 10 ∧
    (1 / 2 : ℚ) * |3 / 10| + (1 / 2) * |-1 / 10| = 1 / 5 ∧
    (1 / 10 : ℚ) ≤ 1 / 5 := by
  norm_num

/-! ### Spread identity -/

/-- Two-member spread identity: mean member MSE equals ensemble MSE
plus spread squared, where `m` is the member mean. -/
theorem spread_identity_two (a b y : ℚ) :
    ((a - y) ^ 2 + (b - y) ^ 2) / 2
      = ((a + b) / 2 - y) ^ 2
        + ((a - (a + b) / 2) ^ 2 + (b - (a + b) / 2) ^ 2) / 2 := by
  ring

/-- Members `0, 10`, `y = 0`: mean `5`, spread² `25`, ensemble MSE
`25`, mean member MSE `50`. -/
theorem spread_example :
    ((0 + 10 : ℚ) / 2) = 5 ∧
    ((0 - 5 : ℚ) ^ 2 + (10 - 5) ^ 2) / 2 = 25 ∧
    ((0 + 10 : ℚ) / 2 - 0) ^ 2 = 25 ∧
    ((0 - 0 : ℚ) ^ 2 + (10 - 0) ^ 2) / 2 = 50 := by
  norm_num

/-! ### Isotonic / Brier examples -/

/-- Fitted `0, 1/2, 1/2, 1` against `0, 0, 1, 1`: Brier `1/8`,
versus constant `1/2` Brier `1/4`. -/
theorem isotonic_brier_example :
    ((0 - 0 : ℚ) ^ 2 + (1 / 2 - 0) ^ 2 + (1 / 2 - 1) ^ 2
        + (1 - 1) ^ 2) / 4 = 1 / 8 ∧
    ((1 / 2 - 0 : ℚ) ^ 2 + (1 / 2 - 0) ^ 2 + (1 / 2 - 1) ^ 2
        + (1 / 2 - 1) ^ 2) / 4 = 1 / 4 := by
  norm_num

/-- Reversed outcomes `1, 1, 0, 0` pool to the constant `1/2`:
Brier `1/4`. -/
theorem isotonic_reversed_example :
    ((1 / 2 - 1 : ℚ) ^ 2 + (1 / 2 - 1) ^ 2 + (1 / 2 - 0) ^ 2
        + (1 / 2 - 0) ^ 2) / 4 = 1 / 4 := by
  norm_num

/-! ### KM sandwich examples -/

theorem km_example_half_half :
    kmProd [1 / 2, 1 / 2] = 1 / 4 ∧ hazardSum [1 / 2, 1 / 2] = 1 ∧
    (0 : ℚ) ≤ 1 / 4 ∧ (1 / 4 : ℚ) ≤ 1 / 2 := by
  norm_num [kmProd, hazardSum]

theorem km_example_third_quarter_fifth :
    kmProd [1 / 3, 1 / 4, 1 / 5] = 2 / 5 ∧
    hazardSum [1 / 3, 1 / 4, 1 / 5] = 47 / 60 ∧
    (13 / 60 : ℚ) ≤ 2 / 5 ∧ (2 / 5 : ℚ) ≤ 60 / 107 := by
  norm_num [kmProd, hazardSum]

theorem km_example_nine_tenths :
    kmProd [9 / 10] = 1 / 10 ∧ (1 / 10 : ℚ) ≤ 10 / 19 := by
  norm_num [kmProd]

#print axioms km_sandwich
#print axioms greenwood_10_1_9_1
#print axioms abs_citl_le_ece_two
#print axioms spread_identity_two

end GreenwoodEceKmFiniteAlgebra
