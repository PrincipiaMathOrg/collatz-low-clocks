import Collatz.Community.Ledger.ActualTrueTroughBridge

/-!
Actual single-contraction data for every adjacent shortcut minimum.
The cofactor master equation and error estimates are derived from the
integral word, including episode length one. No Padé or matrix estimate
is asserted here. The new certificate producer and written semantic
auditor retain their work; ActualTrueTrough supplies the existing
actual cofactor and cyclic episode infrastructure.
-/

namespace CollatzConjecture.SingleContraction
open HeavyCyclic HercherFloor HercherThreeRise ThreeRiseArithmetic

def peak (k a : ℕ) : ℕ := 2 * 3 ^ (k - 1) * a - 1

noncomputable def errorRatio (ell y : ℕ) : ℝ :=
  (2 ^ (ell + 1) * ((y : ℝ) + 1)) / (2 ^ (ell + 1) * (y : ℝ) + 2)

noncomputable def normalizedError (H : ℝ) (ell y : ℕ) : ℝ :=
  Real.logb 2 (errorRatio ell y) / H

private theorem peak_add_one {k a : ℕ} (ha : 0 < a) :
    peak k a + 1 = 2 * 3 ^ (k - 1) * a := by
  have hp : 0 < 2 * 3 ^ (k - 1) * a := by positivity
  unfold peak
  omega

private theorem ratio_lower (ell y : ℕ) : 1 ≤ errorRatio ell y := by
  have hp : (2 : ℝ) ≤ 2 ^ (ell + 1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show 1 ≤ ell + 1 by omega)
  have hy : (0 : ℝ) ≤ y := by positivity
  unfold errorRatio
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (ell + 1) * (y : ℝ) + 2)).mpr
  nlinarith

private theorem ratio_error_upper {ell y : ℕ} (hy : 0 < y) :
    errorRatio ell y - 1 ≤ 1 / (y : ℝ) := by
  have hyy : (0 : ℝ) < y := by exact_mod_cast hy
  have hu : errorRatio ell y ≤ ((y : ℝ) + 1) / (y : ℝ) := by
    unfold errorRatio
    apply (div_le_div_iff₀ (by positivity) hyy).mpr
    nlinarith [show (0 : ℝ) < 2 ^ (ell + 1) by positivity]
  have he : ((y : ℝ) + 1) / (y : ℝ) = 1 + 1 / (y : ℝ) := by
    field_simp
  linarith

private theorem normalized_error_bound {H : ℝ} {ell y : ℕ}
    (hH : 0 < H) (hy : 0 < y) :
    0 ≤ normalizedError H ell y ∧
      normalizedError H ell y ≤ 1 / (H * (y : ℝ) * Real.log 2) := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hR : 0 < errorRatio ell y := lt_of_lt_of_le (by norm_num) (ratio_lower ell y)
  have hlog0 : 0 ≤ Real.log (errorRatio ell y) :=
    Real.log_nonneg (ratio_lower ell y)
  have hlog : Real.log (errorRatio ell y) ≤ 1 / (y : ℝ) :=
    (Real.log_le_sub_one_of_pos hR).trans (ratio_error_upper hy)
  constructor
  · unfold normalizedError Real.logb
    positivity
  · unfold normalizedError Real.logb
    calc
      Real.log (errorRatio ell y) / Real.log 2 / H ≤
          (1 / (y : ℝ)) / Real.log 2 / H :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hlog hl2.le) hH.le
      _ = 1 / (H * (y : ℝ) * Real.log 2) := by ring

variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ b ∈ w, 0 < b) (hd : 0 < cycleDenominator w)
variable (hi : (cycleRoot w).den = 1)

def descent (i : Fin (heavy w).card) : ℕ := exponent w (i + 1) - 1

def actualPeak (i : Fin (heavy w).card) : ℕ :=
  peak (episodeLength w i) (ActualTrueTrough.cofactor w i)

noncomputable def peakHeight (i : Fin (heavy w).card) : ℝ :=
  Real.logb 2 ((actualPeak w i : ℝ) + 1)

include ha hd hi

/-- Every heavy episode ends in exactly one contraction, whose total
Syracuse valuation is descent+1 and is at least two. -/
theorem descent_positive (i : Fin (heavy w).card) : 1 ≤ descent w i :=
  (actual_run w ha hd hi i).epos

/-- Exact integer input to the two-place certificate, without a true-trough
or minimum-count restriction. It includes rise one at either endpoint. -/
theorem actual_master_equation (i : Fin (heavy w).card) :
    3 ^ episodeLength w i * ActualTrueTrough.cofactor w i +
        (2 ^ descent w i - 1) =
      2 ^ (episodeLength w (i + 1) + descent w i) *
        ActualTrueTrough.cofactor w (i + 1) := by
  obtain ⟨a, _, _, hx, he⟩ := run_quotient (actual_run w ha hd hi i)
  have hac : ActualTrueTrough.cofactor w i = a := by
    unfold ActualTrueTrough.cofactor
    rw [hx, Nat.mul_div_right _ (by positivity)]
  have ht := (ActualTrueTrough.cofactor_spec w ha hd hi (i + 1)).2
  have hp : 1 ≤ (2 : ℕ) ^ descent w i := Nat.one_le_pow _ _ (by decide)
  change 3 ^ episodeLength w i * a = 2 ^ descent w i * endpoint w (i + 1) + 1 at he
  rw [hac, pow_add]
  nlinarith [Nat.sub_add_cancel hp]

theorem actual_offset_bounds (i : Fin (heavy w).card) :
    0 < 2 ^ descent w i - 1 ∧
      2 ^ descent w i - 1 < 2 ^ (descent w i + 1) := by
  have he := descent_positive w ha hd hi i
  have hp : 2 ≤ (2 : ℕ) ^ descent w i := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) he
  rw [pow_succ]
  omega

/-- The real peak is obtained from the actual positive odd source cofactor. -/
theorem actual_peak_identity (i : Fin (heavy w).card) :
    3 * (actualPeak w i + 1) =
      2 ^ (descent w i + 1) * endpoint w (i + 1) + 2 := by
  obtain ⟨a, hap, _, hx, he⟩ := run_quotient (actual_run w ha hd hi i)
  have hac : ActualTrueTrough.cofactor w i = a := by
    unfold ActualTrueTrough.cofactor
    rw [hx, Nat.mul_div_right _ (by positivity)]
  have hk := episodeLength_pos w i
  have hk' : episodeLength w i = episodeLength w i - 1 + 1 := by omega
  change 3 ^ episodeLength w i * a = 2 ^ descent w i * endpoint w (i + 1) + 1 at he
  unfold actualPeak
  rw [hac, peak_add_one hap]
  rw [hk', pow_succ] at he
  rw [pow_succ]
  nlinarith [he]

theorem source_le_peak (i : Fin (heavy w).card) :
    endpoint w i ≤ actualPeak w i := by
  obtain ⟨hap, hx⟩ := ActualTrueTrough.cofactor_spec w ha hd hi i
  have hk := episodeLength_pos w i
  have hp : 2 ^ (episodeLength w i - 1) ≤ (3 : ℕ) ^ (episodeLength w i - 1) :=
    Nat.pow_le_pow_left (by decide) _
  have hh : endpoint w i + 1 ≤ actualPeak w i + 1 := by
    unfold actualPeak
    rw [hx, peak_add_one hap]
    calc
      2 ^ episodeLength w i * ActualTrueTrough.cofactor w i =
          (2 * 2 ^ (episodeLength w i - 1)) * ActualTrueTrough.cofactor w i := by
        nth_rw 1 [show episodeLength w i = episodeLength w i - 1 + 1 by omega]
        rw [pow_succ]
        ring
      _ ≤ (2 * 3 ^ (episodeLength w i - 1)) * ActualTrueTrough.cofactor w i :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hp)
  omega

theorem source_height_le_peak_height (i : Fin (heavy w).card) :
    actualClock w i ≤ peakHeight w i := by
  unfold actualClock peakHeight
  apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
    (by positivity) (by positivity)).mpr
  exact_mod_cast Nat.add_le_add_right (source_le_peak w ha hd hi i) 1

theorem source_height_ge_one (i : Fin (heavy w).card) : 1 ≤ actualClock w i := by
  have hap := (ActualTrueTrough.cofactor_spec w ha hd hi i).1
  have hc : (1 : ℝ) ≤ (ActualTrueTrough.cofactor w i : ℝ) := by exact_mod_cast hap
  have hl := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hc
  have hid : (episodeLength w i : ℝ) +
      Real.logb 2 (ActualTrueTrough.cofactor w i : ℝ) = actualClock w i := by
    simpa [ActualTrueTrough.rise, ActualTrueTrough.height, ActualTrueTrough.phase] using
      (ActualTrueTrough.rise_cofactor_identity w ha hd hi i 0)
  have hk : (1 : ℝ) ≤ (episodeLength w i : ℝ) := by
    exact_mod_cast episodeLength_pos w i
  linarith

theorem peak_height_ge_one (i : Fin (heavy w).card) : 1 ≤ peakHeight w i := by
  have hap := (ActualTrueTrough.cofactor_spec w ha hd hi i).1
  have hprod : 1 ≤ 3 ^ (episodeLength w i - 1) * ActualTrueTrough.cofactor w i := by
    exact Nat.succ_le_iff.mpr (Nat.mul_pos (by positivity) hap)
  have hp : 2 ≤ actualPeak w i + 1 := by
    unfold actualPeak
    rw [peak_add_one hap]
    nlinarith
  have hc : (2 : ℝ) ≤ (actualPeak w i : ℝ) + 1 := by exact_mod_cast hp
  have hl := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2) (by positivity : (0 : ℝ) < (actualPeak w i : ℝ) + 1)).mpr hc
  simpa [peakHeight] using hl

/-- The source-to-peak height formula is derived, including zero ascent. -/
theorem peak_height_identity (i : Fin (heavy w).card) :
    peakHeight w i = actualClock w i +
      (Real.logb 2 3 - 1) * ((episodeLength w i : ℝ) - 1) := by
  obtain ⟨hap, hx⟩ := ActualTrueTrough.cofactor_spec w ha hd hi i
  have hp : (actualPeak w i : ℝ) + 1 =
      2 * (3 : ℝ) ^ (episodeLength w i - 1) * (ActualTrueTrough.cofactor w i : ℝ) := by
    exact_mod_cast (peak_add_one (k := episodeLength w i) hap)
  have hk : 1 ≤ episodeLength w i := episodeLength_pos w i
  have hid : (episodeLength w i : ℝ) +
      Real.logb 2 (ActualTrueTrough.cofactor w i : ℝ) = actualClock w i := by
    simpa [ActualTrueTrough.rise, ActualTrueTrough.height, ActualTrueTrough.phase] using
      (ActualTrueTrough.rise_cofactor_identity w ha hd hi i 0)
  unfold peakHeight
  rw [hp, Real.logb_mul (by positivity) (by exact_mod_cast hap.ne'),
    Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity), Real.logb_pow]
  norm_num
  rw [Nat.cast_sub hk, Nat.cast_one]
  nlinarith [hid]

/-- Normalized ascent exponent u/H=1-alpha-1/H. Neither endpoint
is required to be a true trough. -/
theorem normalized_ascent_identity (i : Fin (heavy w).card) :
    ((episodeLength w i : ℝ) - 1) / actualClock w i =
      1 - Real.logb 2 (ActualTrueTrough.cofactor w i : ℝ) / actualClock w i -
        1 / actualClock w i := by
  have hid : (episodeLength w i : ℝ) +
      Real.logb 2 (ActualTrueTrough.cofactor w i : ℝ) = actualClock w i := by
    simpa [ActualTrueTrough.rise, ActualTrueTrough.height, ActualTrueTrough.phase] using
      (ActualTrueTrough.rise_cofactor_identity w ha hd hi i 0)
  have hH : actualClock w i ≠ 0 := ne_of_gt
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (source_height_ge_one w ha hd hi i))
  apply (div_eq_iff hH).mpr
  field_simp
  nlinarith [hid]

/-- The physical cofactor state lies in the closed source-bin domain,
and the ascent guard remains nonnegative at rise one. -/
theorem actual_parameter_bounds (i : Fin (heavy w).card) :
    0 ≤ Real.logb 2 (ActualTrueTrough.cofactor w i : ℝ) / actualClock w i ∧
      Real.logb 2 (ActualTrueTrough.cofactor w i : ℝ) / actualClock w i ≤ 1 ∧
      0 ≤ ((episodeLength w i : ℝ) - 1) / actualClock w i ∧
      0 < 1 / actualClock w i := by
  have hH : 0 < actualClock w i := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (source_height_ge_one w ha hd hi i)
  have hap := (ActualTrueTrough.cofactor_spec w ha hd hi i).1
  have hc : (1 : ℝ) ≤ (ActualTrueTrough.cofactor w i : ℝ) := by exact_mod_cast hap
  have hl := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hc
  have hk : (1 : ℝ) ≤ (episodeLength w i : ℝ) := by exact_mod_cast episodeLength_pos w i
  have hid : (episodeLength w i : ℝ) +
      Real.logb 2 (ActualTrueTrough.cofactor w i : ℝ) = actualClock w i := by
    simpa [ActualTrueTrough.rise, ActualTrueTrough.height, ActualTrueTrough.phase] using
      (ActualTrueTrough.rise_cofactor_identity w ha hd hi i 0)
  refine ⟨div_nonneg hl hH.le, ?_, div_nonneg (by linarith) hH.le, by positivity⟩
  apply (div_le_iff₀ hH).mpr
  linarith

/-- Zero valuation-one ascent is a real case: the peak equals its source. -/
theorem peak_eq_source_of_rise_one (i : Fin (heavy w).card)
    (hk : episodeLength w i = 1) : actualPeak w i = endpoint w i := by
  obtain ⟨hap, hx⟩ := ActualTrueTrough.cofactor_spec w ha hd hi i
  unfold actualPeak peak
  simp only [hk, Nat.sub_self, pow_zero, mul_one] at *
  omega

theorem actual_ratio_identity (i : Fin (heavy w).card) :
    errorRatio (descent w i) (endpoint w (i + 1)) =
      (2 : ℝ) ^ (descent w i + 1) * ((endpoint w (i + 1) : ℝ) + 1) /
        (3 * ((actualPeak w i : ℝ) + 1)) := by
  have he := actual_peak_identity w ha hd hi i
  have hr : 3 * ((actualPeak w i : ℝ) + 1) =
      2 ^ (descent w i + 1) * (endpoint w (i + 1) : ℝ) + 2 := by
    exact_mod_cast he
  unfold errorRatio
  rw [hr]

/-- This is precisely the single-contraction specialization of the
normalized excess S-theta-h(P)+h(Qnext), divided by h(P). -/
theorem actual_error_identity (i : Fin (heavy w).card) :
    normalizedError (peakHeight w i) (descent w i) (endpoint w (i + 1)) =
      (((descent w i + 1 : ℕ) : ℝ) - Real.logb 2 3 -
        peakHeight w i + actualClock w (i + 1)) / peakHeight w i := by
  unfold normalizedError
  rw [actual_ratio_identity w ha hd hi i]
  rw [Real.logb_div (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity),
    Real.logb_pow]
  norm_num [peakHeight, actualClock]
  ring

omit ha hd hi in
/-- An explicit floor-dependent error bound. The matrix/certificate
estimates are not hypotheses of this arithmetic theorem. -/
theorem actual_error_bounds (i : Fin (heavy w).card)
    {B H : ℝ} (hB : 0 < B) (hH : 0 < H)
    (hy : B ≤ (endpoint w (i + 1) : ℝ)) (hp : H ≤ peakHeight w i) :
    0 ≤ normalizedError (peakHeight w i) (descent w i) (endpoint w (i + 1)) ∧
      normalizedError (peakHeight w i) (descent w i) (endpoint w (i + 1)) ≤
        1 / (H * B * Real.log 2) := by
  have hyp : 0 < endpoint w (i + 1) := by
    exact_mod_cast (hB.trans_le hy)
  have hpp : 0 < peakHeight w i := hH.trans_le hp
  obtain ⟨hlo, hupper⟩ := normalized_error_bound hpp hyp
  refine ⟨hlo, hupper.trans ?_⟩
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  apply one_div_le_one_div_of_le (by positivity : (0 : ℝ) < H * B * Real.log 2)
  gcongr

/-- This coarse dyadic error box is already valid with endpoint floor 2^42
and peak logarithmic height at least one. It needs no total-run cap. -/
theorem actual_error_dyadic_box (i : Fin (heavy w).card)
    (hy : 2 ^ 42 ≤ endpoint w (i + 1)) :
    0 ≤ normalizedError (peakHeight w i) (descent w i) (endpoint w (i + 1)) ∧
      normalizedError (peakHeight w i) (descent w i) (endpoint w (i + 1)) <
        1 / (2 : ℝ) ^ 40 := by
  obtain ⟨hlo, hu⟩ := actual_error_bounds w i
    (B := (2 : ℝ) ^ 42) (H := 1) (by positivity) (by norm_num)
    (by exact_mod_cast hy) (peak_height_ge_one w ha hd hi i)
  refine ⟨hlo, hu.trans_lt ?_⟩
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  apply one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < 2 ^ 40)
  norm_num at *
  nlinarith

/-- A directly usable domain guard: the original outer error box holds
already when the target logarithmic height is at least 43. Other Padé
guards and both of its endpoint thresholds remain separate obligations. -/
theorem actual_error_box_of_target_height (i : Fin (heavy w).card)
    (hy : 43 ≤ actualClock w (i + 1)) :
    0 ≤ normalizedError (peakHeight w i) (descent w i) (endpoint w (i + 1)) ∧
      normalizedError (peakHeight w i) (descent w i) (endpoint w (i + 1)) <
        1 / (2 : ℝ) ^ 40 := by
  have hl : Real.logb 2 ((2 : ℝ) ^ 43) ≤
      Real.logb 2 ((endpoint w (i + 1) : ℝ) + 1) := by
    simpa [Real.logb_pow, actualClock] using hy
  have hr := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < 2 ^ 43)
    (by positivity : (0 : ℝ) < (endpoint w (i + 1) : ℝ) + 1)).mp hl
  have hn : (2 : ℕ) ^ 43 ≤ endpoint w (i + 1) + 1 := by exact_mod_cast hr
  have hfloor : (2 : ℕ) ^ 42 ≤ endpoint w (i + 1) := by norm_num at *; omega
  exact actual_error_dyadic_box w ha hd hi i hfloor

end CollatzConjecture.SingleContraction
