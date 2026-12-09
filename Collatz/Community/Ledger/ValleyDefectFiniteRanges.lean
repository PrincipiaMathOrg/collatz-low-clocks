import Collatz.Community.Ledger.IntegralCycleObstructions

/-!
Exact logarithmic range joins for the existing cycle valley argument.
The actual geometry and the actual minimum floor are supplied by the cycle
part. This supporting file adds no conjectural analytic input.
The method is classical continued-fraction / Simons--de Weger arithmetic;
the imported finite logarithm certificates and Merle bridge are credited
in their respective source files.
-/

namespace CollatzConjecture.ValleyDefectFiniteRanges

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 600

private theorem small_approx (r : ℚ) (hr :
    |(325919355854421968365 / 205632218873398596256 : ℚ) - r| +
    1 / (205632218873398596256 : ℚ)^2 < 1 / (r.den : ℚ)^2) :
    |OneSidedShapes.slope - (r:ℝ)| < 1/(r.den:ℝ)^2 := by
  let R : ℚ := 325919355854421968365 / 205632218873398596256
  have h := ValleyDiophantine.certified_slope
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


/-- A one-sided certificate from the lower approximant 1054/665. -/
theorem positive_gap_through_15200 (k s : ℕ) (hk : 0 < k) (hb : k ≤ 15200)
    (hδ : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3) :
    1/(40000:ℝ) ≤ (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 := by
  have he0 : 0 < 665*Real.log 3-1054*Real.log 2 := by
    linarith [Real.log_three_gt_d9,Real.log_two_lt_d9]
  have he1 : 665*Real.log 3-1054*Real.log 2 ≤ 441/(10:ℝ)^7 := by
    linarith [Real.log_three_lt_d9,Real.log_two_gt_d9]
  have he : 1054*k < 665*s := by
    by_contra! hh
    have hc : (665:ℝ)*s ≤ 1054*k := by exact_mod_cast hh
    nlinarith only [hδ, mul_pos (by exact_mod_cast hk : 0 < (k:ℝ)) he0,
      mul_le_mul_of_nonneg_right hc OneSidedShapes.log_two_pos.le]
  have he' : (1054:ℝ)*k + 1 ≤ 665*s := by exact_mod_cast he
  have hkr : (k:ℝ) ≤ 15200 := by exact_mod_cast hb
  nlinarith only [mul_le_mul_of_nonneg_right he' OneSidedShapes.log_two_pos.le,
    mul_le_mul_of_nonneg_left he1 (Nat.cast_nonneg (α:=ℝ) k), hkr, Real.log_two_gt_d9]


/-- A reciprocal gap valid through half of the denominator 111202. -/
theorem gap_through_55601 (k s : ℕ) (hk : 0 < k) (hb : k ≤ 55601) :
    1/(400000:ℝ) ≤ |(s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3| := by
  apply near_gap (r:=176251/111202) (by decide +kernel) k s 400000 hk _
    (by decide) (by decide +kernel)
  rw [show (176251/111202:ℚ).den=111202 by decide +kernel]
  omega

/-- Combining a reciprocal gap and the eleven-valley defect bounds the minimum. -/
theorem minimum_cap {M D : ℕ} (hM : 1 < M) (hD : 0 < D)
    (hgap : 1/(D:ℝ) ≤ 22/((M:ℝ)-1)) : M ≤ 22*D+1 := by
  have hMR : (1:ℝ) < M := by exact_mod_cast hM
  have hDR : (0:ℝ) < D := by exact_mod_cast hD
  have hh := (div_le_div_iff₀ hDR (by linarith : 0 < (M:ℝ)-1)).mp hgap
  have hc : (M:ℝ) ≤ 22*D+1 := by linarith
  exact_mod_cast hc

/-- The height cap is converted into the logarithmic period cap without rounding. -/
theorem dyadic_geometry_cap {k M D b : ℕ} (hM : 1 < M) (hD : 0 < D)
    (hgap : 1/(D:ℝ) ≤ 22/((M:ℝ)-1))
    (hpow : 22*D+1 ≤ 2^b) (hgeo : (k:ℝ) ≤ 937*Real.log M) :
    (k:ℝ) ≤ 937*(b:ℝ)*0.694 := by
  have hcap := (minimum_cap hM hD hgap).trans hpow
  have hMR : (0:ℝ) < M := by exact_mod_cast (show 0<M by omega)
  have hl := Real.log_le_log hMR (show (M:ℝ) ≤ (2:ℝ)^b by exact_mod_cast hcap)
  rw [Real.log_pow] at hl
  have h2 : Real.log 2 ≤ 0.694 := by linarith [Real.log_two_lt_d9]
  have hb := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) b)
  linarith

/-- A fractional dyadic scale closes the otherwise tight middle range. -/
theorem middle_geometry_cap {k M : ℕ} (hM : 1 < M)
    (hgap : 1/(400000:ℝ) ≤ 22/((M:ℝ)-1))
    (hgeo : (k:ℝ) ≤ 937*Real.log M) : (k:ℝ) ≤ 15100 := by
  have hcap : M ≤ 8800001 := minimum_cap hM (by decide : 0<400000) hgap
  have hMR : (0:ℝ) < M := by exact_mod_cast (show 0<M by omega)
  have hbound : (M:ℝ) ≤ (9/8:ℝ)*2^23 := by
    have hc : (M:ℝ) ≤ 8800001 := by exact_mod_cast hcap
    norm_num
    linarith
  have hl := Real.log_le_log hMR hbound
  rw [Real.log_mul (by norm_num : (9/8:ℝ) ≠ 0) (by positivity),
    Real.log_pow] at hl
  have hfrac := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9/8)
  have h2 := Real.log_two_lt_d9
  norm_num only [Nat.cast_ofNat] at hl
  linarith

/-- No scalar data below the Merle large-period threshold satisfies the
minimum floor, eleven-valley geometry and actual valley-defect bound. -/
theorem finite_scalar_impossible (k s M : ℕ) (hk : 0 < k)
    (hkfin : k < 2^334) (hM : 1000000 < M)
    (hgeo : (k:ℝ) ≤ 937*Real.log M)
    (hpos : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hdef : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 ≤ 22/((M:ℝ)-1)) :
    False := by
  have hM1 : 1 < M := by omega
  have hMR : (1000000:ℝ) < M := by exact_mod_cast hM
  have hMM : (0:ℝ) < (M:ℝ)-1 := by linarith
  have habs : |(s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3| ≤ 22/((M:ℝ)-1) := by
    rwa [abs_of_pos hpos]
  by_cases ha : k ≤ 15200
  · have hh := (positive_gap_through_15200 k s hk ha hpos).trans hdef
    have hc := (div_le_div_iff₀ (by norm_num : (0:ℝ)<40000) hMM).mp hh
    linarith
  by_cases hb : k ≤ 55601
  · have H := middle_geometry_cap hM1 ((gap_through_55601 k s hk hb).trans habs) hgeo
    have hk' : (15200:ℝ) < k := by exact_mod_cast (Nat.lt_of_not_ge ha)
    linarith
  by_cases hc : k ≤ 10^20
  · have hh : 1/((10^21:ℕ):ℝ) ≤ 22/((M:ℝ)-1) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        (ValleyDiophantine.shape_gap_for_period_le k s hk hc).le.trans habs
    have H := dyadic_geometry_cap (b:=75) hM1 (by decide : 0<10^21) hh
      (by decide +kernel) hgeo
    have hk' : (55601:ℝ) < k := by exact_mod_cast (Nat.lt_of_not_ge hb)
    norm_num at H
    linarith
  · have hq : k < Logs23.qBr' :=
      hkfin.trans_le (by unfold Logs23.qBr'; decide +kernel)
    have hgap := Logs23.bridge_value_thm |>.trans (Logs23.bridge_gap_thm k (s:ℤ) hk hq)
    push_cast at hgap
    have hh : 1/((10^101:ℕ):ℝ) ≤ 22/((M:ℝ)-1) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hgap.trans habs
    have H := dyadic_geometry_cap (b:=350) hM1 (by positivity : 0<10^101) hh
      (by decide +kernel) hgeo
    have hk' : (1000000:ℝ) < k := by
      exact_mod_cast (lt_of_le_of_lt (by decide +kernel : 1000000 ≤ (10:ℕ)^20)
        (Nat.lt_of_not_ge hc))
    norm_num at H
    linarith

end CollatzConjecture.ValleyDefectFiniteRanges
