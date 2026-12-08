import Collatz.Community.Ledger.RankDifferenceSupport

namespace CollatzConjecture.RankDifferenceSupport

open RankLift RankSign RankIntervals

/-- An exact logarithmic linear form is strictly smaller than the rescaled dyadic gap. -/
theorem log_form_lt_scaled_gap {n s : ℕ} (hn : 0 < n) {ω : ℝ}
    (hw : 1 < ω) (hω : ω ^ n = 2) (hgap : 0 < ω ^ s - 3) :
    (s : ℝ) * Real.log 2 - (n : ℝ) * Real.log 3 <
      (n : ℝ) * (ω ^ s - 3) / 3 := by
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hwpos : 0 < ω := lt_trans zero_lt_one hw
  have hroot := congrArg Real.log hω
  rw [Real.log_pow] at hroot
  have hratio : 1 < ω ^ s / 3 := (lt_div_iff₀ (by norm_num)).mpr (by linarith)
  have hlog := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (lt_trans zero_lt_one hratio) hratio.ne') hnreal
  have he : (n : ℝ) * Real.log (ω ^ s / 3) =
      (s : ℝ) * Real.log 2 - (n : ℝ) * Real.log 3 := by
    rw [Real.log_div (pow_ne_zero _ hwpos.ne') (by norm_num), Real.log_pow]
    nlinarith [hroot]
  rw [he] at hlog
  nlinarith

/-- Any explicit lower bound for the logarithmic form forces a forcing-height budget. -/
theorem gap_height_budget {n s m : ℕ} (hn : 0 < n) {ω A δ : ℝ}
    (hw : 1 < ω) (hω : ω ^ n = 2) (hgap : 0 < ω ^ s - 3)
    (hupper : ω ^ s - 3 ≤ A / (n : ℝ) ^ (m + 1))
    (hlower : δ ≤ (s : ℝ) * Real.log 2 - (n : ℝ) * Real.log 3) :
    3 * δ * (n : ℝ) ^ m < A := by
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog := log_form_lt_scaled_gap hn hw hω hgap
  have hlin : 3 * δ < (n : ℝ) * (ω ^ s - 3) := by linarith
  have hscaled := mul_lt_mul_of_pos_right hlin (pow_pos hnreal m)
  have hupper' := (le_div_iff₀ (pow_pos hnreal (m + 1))).mp hupper
  rw [pow_succ] at hupper'
  nlinarith [hscaled, hupper']

/-- The analytic input remains a hypothesis, for any real logarithmic exponent. -/
theorem gap_height_budget_of_log_bound {n s m : ℕ} (hn : 0 < n) {ω A c τ : ℝ}
    (hw : 1 < ω) (hω : ω ^ n = 2) (hgap : 0 < ω ^ s - 3)
    (hupper : ω ^ s - 3 ≤ A / (n : ℝ) ^ (m + 1))
    (hlower : c / (n : ℝ) ^ τ ≤
      (s : ℝ) * Real.log 2 - (n : ℝ) * Real.log 3) :
    3 * c * (n : ℝ) ^ m < A * (n : ℝ) ^ τ := by
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hb := gap_height_budget hn hw hω hgap hupper hlower
  have hb' : (3 * c * (n : ℝ) ^ m) / (n : ℝ) ^ τ < A := by
    convert hb using 1 <;> ring
  exact (div_lt_iff₀ (Real.rpow_pos_of_pos hnreal τ)).mp hb'

/-- Avoiding every integral multiple of the period gives both modular directions. -/
theorem modularSeparation_of_avoidance {k s width minGap : ℕ}
    (havoid : ∀ d : ℕ, 0 < d → d < minGap → ∀ b : ℕ,
      (width : ℝ) < |((d * s : ℕ) : ℝ) - (b : ℝ) * ((k + 1 : ℕ) : ℝ)|) :
    ModularSeparation k s width minGap := by
  intro d hd hshort
  let Q := d * s / (k + 1)
  let R := d * s % (k + 1)
  have hr : R < k + 1 := Nat.mod_lt _ (by omega)
  have hid : R + (k + 1) * Q = d * s := Nat.mod_add_div _ _
  have hidr : (R : ℝ) + ((k + 1 : ℕ) : ℝ) * (Q : ℝ) = ((d * s : ℕ) : ℝ) := by
    exact_mod_cast hid
  constructor
  · have hh := havoid d hd hshort Q
    have he : ((d * s : ℕ) : ℝ) - (Q : ℝ) * ((k + 1 : ℕ) : ℝ) = (R : ℝ) := by
      linarith
    rw [he, abs_of_nonneg (Nat.cast_nonneg R)] at hh
    exact_mod_cast hh
  · have hh := havoid d hd hshort (Q + 1)
    have he : ((d * s : ℕ) : ℝ) - ((Q + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        -((k + 1 - R : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hr.le]
      nlinarith [hidr]
    rw [he, abs_neg, abs_of_nonneg (Nat.cast_nonneg (k + 1 - R))] at hh
    exact_mod_cast hh

/-- Explicit logarithmic lower bounds and an explicit error margin certify separation.
No assertion of a transcendence estimate is built into this theorem. -/
theorem modularSeparation_of_log_bounds {k s width minGap : ℕ} (lower : ℕ → ℝ)
    (hform : ∀ d : ℕ, 0 < d → d < minGap → ∀ b : ℕ,
      lower d ≤ |(b : ℝ) * Real.log 2 - (d : ℝ) * Real.log 3|)
    (hmargin : ∀ d : ℕ, 0 < d → d < minGap →
      (width : ℝ) * Real.log 2 +
        (d : ℝ) * |(s : ℝ) * Real.log 2 - ((k + 1 : ℕ) : ℝ) * Real.log 3| <
      ((k + 1 : ℕ) : ℝ) * lower d) :
    ModularSeparation k s width minGap := by
  apply modularSeparation_of_avoidance
  intro d hd hshort b
  have hn : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlow := mul_le_mul_of_nonneg_left (hform d hd hshort b) hn.le
  have he : ((k + 1 : ℕ) : ℝ) *
        ((b : ℝ) * Real.log 2 - (d : ℝ) * Real.log 3) =
      ((b : ℝ) * ((k + 1 : ℕ) : ℝ) - ((d * s : ℕ) : ℝ)) * Real.log 2 +
        (d : ℝ) * ((s : ℝ) * Real.log 2 - ((k + 1 : ℕ) : ℝ) * Real.log 3) := by
    push_cast
    ring
  have heabs : ((k + 1 : ℕ) : ℝ) *
        |(b : ℝ) * Real.log 2 - (d : ℝ) * Real.log 3| =
      |((b : ℝ) * ((k + 1 : ℕ) : ℝ) - ((d * s : ℕ) : ℝ)) * Real.log 2 +
        (d : ℝ) * ((s : ℝ) * Real.log 2 - ((k + 1 : ℕ) : ℝ) * Real.log 3)| := by
    rw [← he, abs_mul, abs_of_pos hn]
  have htri := abs_add_le
    (((b : ℝ) * ((k + 1 : ℕ) : ℝ) - ((d * s : ℕ) : ℝ)) * Real.log 2)
    ((d : ℝ) * ((s : ℝ) * Real.log 2 - ((k + 1 : ℕ) : ℝ) * Real.log 3))
  rw [← heabs, abs_mul, abs_mul, abs_of_pos hlog2,
    abs_of_nonneg (show (0 : ℝ) ≤ (d : ℝ) by positivity), abs_sub_comm
      ((b : ℝ) * ((k + 1 : ℕ) : ℝ)) ((d * s : ℕ) : ℝ)] at htri
  by_contra! hsmall
  have hb := mul_le_mul_of_nonneg_right hsmall hlog2.le
  have hm := hmargin d hd hshort
  linarith

/-- A finite support obstruction, with return separation and logarithmic input explicit.
This allows the original forcing to be constant and positive outside the changing ranks. -/
theorem exists_first_difference_outside_of_log_bounds
    {k s width q L m : ℕ} (C : CycleData k s)
    (hcop : Nat.Coprime s (k + 1)) (hslo : k + 1 ≤ s) (hshi : s ≤ 2 * (k + 1))
    (hcenter : ∀ i < k + 1, i * s ≤ (k + 1) * C.cumulative i)
    (hL : 0 < L) {A : ℤ} (hA : ∀ r, forcing C hcop 0 r ≤ A)
    (hstrict : ((3 : ℚ) ^ (m + 1) * (A : ℚ)) * ((4 / 3 : ℚ) ^ L - 1) < (3 : ℚ) ^ q)
    {ω c τ : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2)
    (lower : ℕ → ℝ)
    (hform : ∀ d : ℕ, 0 < d → d < L + q → ∀ b : ℕ,
      lower d ≤ |(b : ℝ) * Real.log 2 - (d : ℝ) * Real.log 3|)
    (hmargin : ∀ d : ℕ, 0 < d → d < L + q →
      ((width + m : ℕ) : ℝ) * Real.log 2 +
        (d : ℝ) * |(s : ℝ) * Real.log 2 - ((k + 1 : ℕ) : ℝ) * Real.log 3| <
      ((k + 1 : ℕ) : ℝ) * lower d)
    (hlower : c / ((k + 1 : ℕ) : ℝ) ^ τ ≤
      (s : ℝ) * Real.log 2 - ((k + 1 : ℕ) : ℝ) * Real.log 3)
    (hbudget : (A : ℝ) * ((k + 1 : ℕ) : ℝ) ^ τ ≤
      3 * c * ((k + 1 : ℕ) : ℝ) ^ m) :
    ∃ r, dyadicDifference (forcing C hcop 0) r ≠ 0 ∧
      r ∉ translates (predecessor k s) (initialInterval k width) L := by
  classical
  by_contra hnone
  have hsupp : ∀ r, dyadicDifference (forcing C hcop 0) r ≠ 0 →
      r ∈ translates (predecessor k s) (initialInterval k width) L := by
    intro r hr
    by_contra hout
    exact hnone ⟨r, hr, hout⟩
  have hsep := modularSeparation_of_log_bounds lower hform hmargin
  obtain ⟨hgap, hupper⟩ := centered_cycle_first_difference_gap C hcop hslo hshi hcenter
    hL hsep hsupp hA hstrict hw hω
  have hb := gap_height_budget_of_log_bound (by omega : 0 < k + 1) hw hω hgap hupper hlower
  exact (not_lt_of_ge hbudget) hb

#print axioms gap_height_budget_of_log_bound
#print axioms modularSeparation_of_log_bounds
#print axioms exists_first_difference_outside_of_log_bounds

end CollatzConjecture.RankDifferenceSupport
