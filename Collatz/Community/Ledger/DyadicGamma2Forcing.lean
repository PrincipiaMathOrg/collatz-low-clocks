import Mathlib
namespace CollatzConjecture.DyadicGamma2Forcing
/-- Abstract E H=32 gamma forcing arithmetic. Definitions of beta, e2, e3,
eta0 and the exact-source implications are explicit hypotheses. -/
theorem gamma2_of_depth_target {depth target gamma2 : ℕ}
    (hdepth : 33 ≤ depth) (htarget : target ≤ 33)
    (hforce : 33 ≤ depth → target ≤ 33 → 31 ≤ gamma2) :
    31 ≤ gamma2 := hforce hdepth htarget
theorem dyadic_shortfall_zero {gamma2 : ℕ} (h : 31 ≤ gamma2) :
    31 - gamma2 = 0 := by omega
theorem exact_thresholds {gamma2 gamma3 : ℕ}
    (h2 : 31 ≤ gamma2) (h3 : 49 ≤ gamma3) :
    31 ≤ gamma2 ∧ 49 ≤ gamma3 := ⟨h2, h3⟩
theorem gamma3_gt_gamma2_threshold : 31 < 49 := by norm_num
theorem depth_target_gap {depth target : ℕ}
    (hdepth : 33 ≤ depth) (htarget : target ≤ 33) :
    target ≤ depth := le_trans htarget hdepth
end CollatzConjecture.DyadicGamma2Forcing
