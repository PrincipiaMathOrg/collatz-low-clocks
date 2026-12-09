import Collatz.Community.Ledger.IntegralCycleObstructions

/-!
# Exclusion of positive integral cycle words with at most eleven odd-rise valleys

This strengthens the existing eight-valley theorem on the Cycle Arithmetic
route. It reuses accepted valley geometry, the million minimum certificate,
continued-fraction/logarithm bounds, and the all-large-period 375-valley
theorem unchanged. The improved combination pays the logarithmic defect
by the number of valleys instead of by the full period.

Here valleyCount counts maximal nonempty cyclic runs of exponent one,
equivalently transitions from an exponent at least two to exponent one.
No direct identification with published m-cycle counts is asserted.
There is no new route, period frontier, axiom, or external analytic input.
The unrestricted cycle obligation and divergence obligation remain open.
-/

/-! The exact finite rise budget for at most eleven actual odd-map valleys.
The analytic input is already proved in `ValleyWordGeometry`; the only new
numerical certificate is the finite geometric sum below. -/

namespace CollatzConjecture.ElevenValleys

open Finset ValleyAnalytic

/-- Eleven valleys give a height coefficient below 937, using the checked
one-density bound and the exact finite sum of rise budgets. -/
theorem eleven_valleys_height {k M m : ℕ} (hm : m ≤ 11) (hM : 0 < M)
    (r X : ℕ → ℕ) (hX : X 0 = M)
    (hdiv : ∀ i < m, 2^(r i+1) ≤ X i+1)
    (hstep : ∀ i < m,
      (X (i+1):ℝ)+1 ≤ (3/2:ℝ)^r i*((X i:ℝ)+1))
    (hones : 1231*k ≤ 2966 * ∑ i ∈ range m, r i) :
    (k:ℝ) ≤ 937*Real.log M := by
  have hu := sum_ascents_le m r X hdiv hstep
  rw [hX] at hu
  have hMR : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hlog : budget M ≤ Real.log M := Real.log_le_log (by positivity) (by
    change ((M:ℝ)+1)/2 ≤ _
    linarith)
  have hα : ValleyAnalytic.slope ≤ (1.585:ℝ) := by
    unfold ValleyAnalytic.slope
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    linarith [Real.log_two_gt_d9,Real.log_three_lt_d9]
  have hsum : ∑ i ∈ range m, ValleyAnalytic.slope^i ≤
      ∑ i ∈ range 11, (1.585:ℝ)^i := by
    calc
      _ ≤ ∑ i ∈ range m, (1.585:ℝ)^i :=
        sum_le_sum (fun i _ => pow_le_pow_left₀ slope_pos.le hα i)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hm)
        (by intros; positivity)
  have hn := hu.trans (mul_le_mul_of_nonneg_left hlog
    (sum_nonneg (fun i _ => pow_nonneg slope_pos.le i)))
  have hn' := hn.trans (mul_le_mul_of_nonneg_right hsum (Real.log_nonneg hMR))
  norm_num [sum_range_succ] at hn'
  have hC : (1231:ℝ)*k ≤ 2966 * ∑ i ∈ range m, (r i : ℝ) := by
    exact_mod_cast hones
  have hr : (0:ℝ) ≤ ∑ i ∈ range m, (r i:ℝ) := by positivity
  have hh := mul_le_mul_of_nonneg_left
    (show (0.693:ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) hr
  linarith only [hC,hn',hh,Real.log_nonneg hMR]

end CollatzConjecture.ElevenValleys

/-! Strengthening the accepted eight-valley numerical argument to eleven
valleys.  The logarithmic estimates and the valley defect bound are imported
unchanged.  The private approximation helpers follow FewValleyNumeric in
IntegralCycleObstructions; this file changes their numerical ranges and uses
the valley-only defect to bound the minimum independently of the period. -/

namespace CollatzConjecture.ElevenValleys

open ValleyDiophantine ValleyAnalytic

set_option exponentiation.threshold 600
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem small_approx (r : ℚ) (hr :
    |(325919355854421968365 / 205632218873398596256 : ℚ) - r| +
    1 / (205632218873398596256 : ℚ)^2 < 1 / (r.den : ℚ)^2) :
    |OneSidedShapes.slope - (r:ℝ)| < 1/(r.den:ℝ)^2 := by
  let R : ℚ := 325919355854421968365 / 205632218873398596256
  have h := certified_slope
  change |OneSidedShapes.slope - (R:ℝ)| < 1/(R.den:ℝ)^2 at h
  rw [show R.den=205632218873398596256 by decide +kernel] at h
  have hu : |(R:ℝ) - (r:ℝ)| + 1/(205632218873398596256:ℝ)^2 < 1/(r.den:ℝ)^2 := by
    change |R-r|+1/(205632218873398596256:ℚ)^2 < 1/(r.den:ℚ)^2 at hr
    have hh := (Rat.cast_lt (K:=ℝ)).mpr hr
    push_cast at hh
    exact hh
  norm_num only [Nat.cast_ofNat] at h
  exact (abs_sub_le OneSidedShapes.slope (R:ℝ) r).trans_lt (by linarith only [h,hu])

private theorem near_gap {r : ℚ} (hr :
    |(325919355854421968365 / 205632218873398596256 : ℚ) - r| +
    1 / (205632218873398596256 : ℚ)^2 < 1 / (r.den : ℚ)^2)
    (k s D : ℕ) (h0 : 0 < k) (hk : 2*k ≤ r.den) (hD : 0 < D)
    (hsize : 200 * r.den ≤ 69 * D) :
    1 / (D:ℝ) ≤ |(s:ℝ)*Real.log 2 - (k:ℝ)*Real.log 3| := by
  have hx := ConvergentSpacing.abs_log_difference r (small_approx r hr) (s:ℤ) k h0 hk
  push_cast at hx
  apply le_trans _ hx
  apply (div_le_div_iff₀ (by exact_mod_cast hD) (by positivity : 0 < 2*(r.den:ℝ))).mpr
  have hl : (0.69:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h' : (200:ℝ)*r.den ≤ 69*D := by exact_mod_cast hsize
  nlinarith only [h', mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) D)]

private theorem gap_through_15000 (k s : ℕ) (hk : 0 < k) (hb : k ≤ 15000)
    (hδ : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3) :
    1/(40000:ℝ) ≤ (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 := by
  have he0 : 0 < 665*Real.log 3-1054*Real.log 2 := by
    linarith [Real.log_three_gt_d9,Real.log_two_lt_d9]
  have he1 : 665*Real.log 3-1054*Real.log 2 ≤ 45/(10:ℝ)^6 := by
    linarith [Real.log_three_lt_d9,Real.log_two_gt_d9]
  have he : 1054*k < 665*s := by
    by_contra! hh
    have hc : (665:ℝ)*s ≤ 1054*k := by exact_mod_cast hh
    nlinarith only [hδ, mul_pos (by exact_mod_cast hk : 0 < (k:ℝ)) he0,
      mul_le_mul_of_nonneg_right hc OneSidedShapes.log_two_pos.le]
  have he' : (1054:ℝ)*k + 1 ≤ 665*s := by exact_mod_cast he
  have hkr : (k:ℝ) ≤ 15000 := by exact_mod_cast hb
  nlinarith only [mul_le_mul_of_nonneg_right he' OneSidedShapes.log_two_pos.le,
    mul_le_mul_of_nonneg_left he1 (Nat.cast_nonneg (α:=ℝ) k),
    hkr, Real.log_two_gt_d9]

private theorem valley_minimum_cap {s k M D : ℕ} (hM : 1 < M) (hD : 0 < D)
    (hgap : 1/(D:ℝ) ≤ (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hval : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 ≤ 22/((M:ℝ)-1)) :
    M ≤ 22*D+1 := by
  have hMr : (0:ℝ) < (M:ℝ)-1 := by
    have hMr' : (1:ℝ) < M := by exact_mod_cast hM
    linarith
  have hc := (div_le_div_iff₀ (by exact_mod_cast hD) hMr).mp (hgap.trans hval)
  have hc' : (M:ℝ) ≤ 22*D+1 := by linarith
  exact_mod_cast hc'

private theorem dyadic_geometry_cap {k M b : ℕ} (hM : 0<M) (hcap : M ≤ 2^b)
    (hb : 0<b) (hgeo : (k:ℝ) ≤ 937*Real.log M) :
    (k:ℝ) < 937*(b:ℝ)*0.694 := by
  have hMR : (0:ℝ) < M := by exact_mod_cast hM
  have hl := Real.log_le_log hMR (show (M:ℝ)≤2^b by exact_mod_cast hcap)
  rw [Real.log_pow] at hl
  have h2 : Real.log 2 < 0.694 := by linarith [Real.log_two_lt_d9]
  have h3 := mul_lt_mul_of_pos_left h2 (by exact_mod_cast hb : 0<(b:ℝ))
  linarith

/-- The accepted valley-only defect, million floor and eleven-valley height
geometry are inconsistent below the two-log threshold. The actual-cycle
consumer covers larger periods by the accepted 375-valley lower bound. -/
theorem impossible_log_floor (k s M : ℕ) (hk : 3631 ≤ k) (hM : 1000000 < M)
    (hgeom : (k:ℝ) ≤ 937*Real.log M)
    (hpos : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hval : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 ≤ 22/((M:ℝ)-1))
    (hsmall : k < 2^334) : False := by
  have hk0 : 0<k := by omega
  have hM0 : 0<M := by omega
  have hM1 : 1<M := by omega
  have habs : |(s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3| =
      (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 := abs_of_pos hpos
  by_cases ha : k ≤ 15000
  · have hc := valley_minimum_cap hM1 (by decide : 0<40000)
      (gap_through_15000 k s hk0 ha hpos) hval
    omega
  by_cases hb : k ≤ 39667
  · have hgap := near_gap (r:=125743/79335) (by decide +kernel) k s 300000 hk0
      (by rw [show (125743/79335:ℚ).den=79335 by decide +kernel]; omega)
      (by decide) (by decide +kernel)
    rw [habs] at hgap
    have hc := valley_minimum_cap hM1 (by decide : 0<300000) hgap hval
    have hcap : M ≤ 2^23 := by omega
    have h := dyadic_geometry_cap hM0 hcap (by decide : 0<23) hgeom
    norm_num at h
    have hkr : (15000:ℝ)<k := by exact_mod_cast (Nat.lt_of_not_ge ha)
    linarith
  by_cases hc : k ≤ 95268
  · have hgap := near_gap (r:=301994/190537) (by decide +kernel) k s 600000 hk0
      (by rw [show (301994/190537:ℚ).den=190537 by decide +kernel]; omega)
      (by decide) (by decide +kernel)
    rw [habs] at hgap
    have hmcap := valley_minimum_cap hM1 (by decide : 0<600000) hgap hval
    have hcap : M ≤ 2^24 := by omega
    have h := dyadic_geometry_cap hM0 hcap (by decide : 0<24) hgeom
    norm_num at h
    have hkr : (39667:ℝ)<k := by exact_mod_cast (Nat.lt_of_not_ge hb)
    linarith
  by_cases hd : k ≤ 10^20
  · have hgap := (shape_gap_for_period_le k s hk0 hd).le
    rw [habs] at hgap
    have hmcap := valley_minimum_cap hM1 (by decide : 0<10^21)
      (by exact_mod_cast hgap) hval
    have hcap : M ≤ 2^75 := hmcap.trans (by decide +kernel)
    have h := dyadic_geometry_cap hM0 hcap (by decide : 0<75) hgeom
    norm_num at h
    have hkr : (95268:ℝ)<k := by exact_mod_cast (Nat.lt_of_not_ge hc)
    linarith
  have hq : k < Logs23.qBr' := hsmall.trans_le (by decide +kernel)
  have hgap := Logs23.bridge_value_thm.trans (Logs23.bridge_gap_thm k s hk0 hq)
  push_cast at hgap
  rw [habs] at hgap
  have hmcap := valley_minimum_cap hM1 (by decide : 0<10^101)
    (by exact_mod_cast hgap) hval
  have hcap : M ≤ 2^340 := hmcap.trans (by decide +kernel)
  have h := dyadic_geometry_cap hM0 hcap (by decide : 0<340) hgeom
  norm_num at h
  have hkr : (10:ℝ)^20<k := by exact_mod_cast (Nat.lt_of_not_ge hd)
  linarith


end CollatzConjecture.ElevenValleys

/-!
# Actual positive integral words have at least twelve odd-rise valleys

The valley count is the existing cyclic transition count from an exponent
at least two to exponent one. No period ceiling, primitivity, binary alphabet,
profile restriction, or external analytic estimate is assumed.
-/

namespace CollatzConjecture.ElevenValleys

open Finset BinaryAlphabet ValleyBlocks

theorem twelve_le_valleys (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) : 12 ≤ valleyCount w := by
  by_contra! hbad
  have hm : valleyCount w ≤ 11 := by omega
  by_cases hlarge : 2 ^ 334 ≤ w.length
  · have h := ValleyAnalytic.valley_count_ge_375 w ha hd hi hne hlarge
    omega
  obtain ⟨i, r, X, hmin, hM, h0, _, _, hones, hdiv, hstep⟩ :=
    actual_minimum_valleys w ha hd hi hne
  have hfloor := CycleFrontierMillion.nontrivial_phase_above_million w ha hd hi hne i
  have hk := SuccessorPacking.nontrivial_length_ge_3631 w ha hd hi hne
  have hc := SuccessorPacking.nontrivial_one_density w ha hd hi hne
  rw [hones] at hc
  have hgeom := eleven_valleys_height hm (by omega : 0 < phaseHeight w i)
    r X h0 hdiv hstep hc.le
  obtain ⟨j, hminj, _, hdelta⟩ := actual_valley_defect w ha hd hi hne
  have hsame : phaseHeight w j = phaseHeight w i :=
    Nat.le_antisymm (hminj i) (hmin j)
  rw [hsame] at hdelta
  have hMR : (1 : ℝ) < phaseHeight w i := by exact_mod_cast hM
  have hden : 0 < ((phaseHeight w i : ℝ) - 1) := by linarith
  have hval : (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 ≤
      22 / ((phaseHeight w i : ℝ) - 1) := by
    have hmr : (valleyCount w : ℝ) ≤ 11 := by exact_mod_cast hm
    calc
      _ ≤ _ := hdelta
      _ ≤ 11 * (2 / ((phaseHeight w i : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right hmr (by positivity)
      _ = _ := by ring
  have hpow : (3 : ℝ) ^ w.length < 2 ^ w.sum := by exact_mod_cast sub_pos.mp hd
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < 3 ^ w.length) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  exact impossible_log_floor w.length w.sum (phaseHeight w i)
    hk hfloor hgeom (sub_pos.mpr hlog) hval (Nat.lt_of_not_ge hlarge)

/-- A whole-class exclusion, without any upper bound on the cycle period. -/
theorem root_one_of_at_most_eleven_valleys (w : List ℕ)
    (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hm : valleyCount w ≤ 11) : cycleRoot w = 1 := by
  by_contra hne
  have h := twelve_le_valleys w ha hd hi hne
  omega


end CollatzConjecture.ElevenValleys
