import Mathlib
import Collatz.Community.Ledger.QBHigherMomentsStage1
import Collatz.Community.Ledger.QBHigherMomentsStage25

/-! [lean-i] lean-deee864d6161 stage27 BACKUP do-not-submit until
stage25 landed: FTC piece integrals for k=1,2 (mirroring landed
stage13 pattern) and six-piece integral sums equal to the stage25
exact unnorm1/unnorm2 log-prime forms, conditional on continuity
of each piece integrand. Consumer: E[M]/E[M^2] integral
identification for kurtosis assembly. Kurtosis/moments/Gamma NOT
established alone. Suspect: piece_integral1/2 implicit unification,
rw association matching unnorm1_eq/unnorm2_eq LHS. -/

namespace CollatzConjecture.QBHigherMomentsStage27

open Real intervalIntegral
open CollatzConjecture.QBHigherMomentsStage1
open CollatzConjecture.QBHigherMomentsStage25

theorem hasDerivAt_anti1 (A B th : ℝ) (hth : th ≠ 0) :
    HasDerivAt (anti1 A B) ((A + B / th) / th) th := by
  have hlog : HasDerivAt (fun x => A * log x) (A * th⁻¹) th :=
    (Real.hasDerivAt_log hth).const_mul _
  have h := hlog.sub (hasDerivAt_const_div_pow B 1 th hth)
  have hfun : anti1 A B = fun x => A * log x - B / x ^ 1 := rfl
  rw [hfun, integrand1_expand A B th hth]
  convert h using 1
  field_simp <;> ring

theorem hasDerivAt_anti2 (A B th : ℝ) (hth : th ≠ 0) :
    HasDerivAt (anti2 A B) ((A + B / th) ^ 2 / th) th := by
  have hlog : HasDerivAt (fun x => A ^ 2 * log x) (A ^ 2 * th⁻¹) th :=
    (Real.hasDerivAt_log hth).const_mul _
  have h := (hlog.sub (hasDerivAt_const_div_pow (2 * A * B) 1 th hth)).sub
    (hasDerivAt_const_div_pow (B ^ 2 / 2) 2 th hth)
  have hfun : anti2 A B = fun x => A ^ 2 * log x
      - (2 * A * B) / x ^ 1 - (B ^ 2 / 2) / x ^ 2 := rfl
  rw [hfun, integrand2_expand A B th hth]
  convert h using 1
  field_simp <;> ring

theorem piece_integral1 {A B c1 c2 : ℝ} (hc : c1 ≤ c2)
    (h0 : ∀ th ∈ Set.uIcc c1 c2, th ≠ 0)
    (hcont : ContinuousOn (fun th => (A + B / th) / th)
      (Set.uIcc c1 c2)) :
    (∫ th in c1..c2, (A + B / th) / th)
      = anti1 A B c2 - anti1 A B c1 := by
  have hcontI : ContinuousOn (fun th => (A + B / th) / th)
      (Set.Icc c1 c2) := by
    rwa [Set.uIcc_of_le hc] at hcont
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc
  · intro th hth
    exact (hasDerivAt_anti1 A B th (h0 th (by rwa [Set.uIcc_of_le hc]))).continuousAt.continuousWithinAt
  · intro th hth
    apply hasDerivAt_anti1
    apply h0
    rw [Set.uIcc_of_le hc]
    exact Set.Ioo_subset_Icc_self hth
  · exact hcontI.intervalIntegrable_of_Icc hc

theorem piece_integral2 {A B c1 c2 : ℝ} (hc : c1 ≤ c2)
    (h0 : ∀ th ∈ Set.uIcc c1 c2, th ≠ 0)
    (hcont : ContinuousOn (fun th => (A + B / th) ^ 2 / th)
      (Set.uIcc c1 c2)) :
    (∫ th in c1..c2, (A + B / th) ^ 2 / th)
      = anti2 A B c2 - anti2 A B c1 := by
  have hcontI : ContinuousOn (fun th => (A + B / th) ^ 2 / th)
      (Set.Icc c1 c2) := by
    rwa [Set.uIcc_of_le hc] at hcont
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc
  · intro th hth
    exact (hasDerivAt_anti2 A B th (h0 th (by rwa [Set.uIcc_of_le hc]))).continuousAt.continuousWithinAt
  · intro th hth
    apply hasDerivAt_anti2
    apply h0
    rw [Set.uIcc_of_le hc]
    exact Set.Ioo_subset_Icc_self hth
  · exact hcontI.intervalIntegrable_of_Icc hc

theorem integral_sum1_eq_of_cont
    (hcont1 : ContinuousOn (fun th : ℝ => ((1/8) + (1328/19683) / th) / th)
      (Set.uIcc (1) (256/243)))
    (hcont2 : ContinuousOn (fun th : ℝ => ((1/4) + (-1264/19683) / th) / th)
      (Set.uIcc (256/243) (2432/2187)))
    (hcont3 : ContinuousOn (fun th : ℝ => ((3/8) + (-4000/19683) / th) / th)
      (Set.uIcc (2432/2187) (66560/59049)))
    (hcont4 : ContinuousOn (fun th : ℝ => ((7/16) + (-16160/59049) / th) / th)
      (Set.uIcc (66560/59049) (32/27)))
    (hcont5 : ContinuousOn (fun th : ℝ => ((3/16) + (1336/59049) / th) / th)
      (Set.uIcc (32/27) (74240/59049)))
    (hcont6 : ContinuousOn (fun th : ℝ => ((1/8) + (664/6561) / th) / th)
      (Set.uIcc (74240/59049) (3/2))) :
    (∫ th in (1)..(256/243), ((1/8) + (1328/19683) / th) / th) + (∫ th in (256/243)..(2432/2187), ((1/4) + (-1264/19683) / th) / th) + (∫ th in (2432/2187)..(66560/59049), ((3/8) + (-4000/19683) / th) / th) + (∫ th in (66560/59049)..(32/27), ((7/16) + (-16160/59049) / th) / th) + (∫ th in (32/27)..(74240/59049), ((3/16) + (1336/59049) / th) / th) + (∫ th in (74240/59049)..(3/2), ((1/8) + (664/6561) / th) / th)
    = (-13 / 16 : ℝ) * log 2 + (7 / 8 : ℝ) * log 3
      + (-1 / 16 : ℝ) * log 13 + (-1 / 8 : ℝ) * log 19
      + (1 / 16 : ℝ) * log 29 := by
  rw [piece_integral1 (by norm_num)
        (fun th hth => by
          rw [Set.uIcc_of_le (by norm_num)] at hth
          exact ne_of_gt (by linarith [hth.1])) hcont1,
    piece_integral1 (by norm_num)
        (fun th hth => by
          rw [Set.uIcc_of_le (by norm_num)] at hth
          exact ne_of_gt (by linarith [hth.1])) hcont2,
    piece_integral1 (by norm_num)
        (fun th hth => by
          rw [Set.uIcc_of_le (by norm_num)] at hth
          exact ne_of_gt (by linarith [hth.1])) hcont3,
    piece_integral1 (by norm_num)
        (fun th hth => by
          rw [Set.uIcc_of_le (by norm_num)] at hth
          exact ne_of_gt (by linarith [hth.1])) hcont4,
    piece_integral1 (by norm_num)
        (fun th hth => by
          rw [Set.uIcc_of_le (by norm_num)] at hth
          exact ne_of_gt (by linarith [hth.1])) hcont5,
    piece_integral1 (by norm_num)
        (fun th hth => by
          rw [Set.uIcc_of_le (by norm_num)] at hth
          exact ne_of_gt (by linarith [hth.1])) hcont6]
  exact unnorm1_eq

theorem integral_sum2_eq_of_cont
    (hcont1 : ContinuousOn (fun th : ℝ => ((1/8) + (1328/19683) / th) ^ 2 / th)
      (Set.uIcc (1) (256/243)))
    (hcont2 : ContinuousOn (fun th : ℝ => ((1/4) + (-1264/19683) / th) ^ 2 / th)
      (Set.uIcc (256/243) (2432/2187)))
    (hcont3 : ContinuousOn (fun th : ℝ => ((3/8) + (-4000/19683) / th) ^ 2 / th)
      (Set.uIcc (2432/2187) (66560/59049)))
    (hcont4 : ContinuousOn (fun th : ℝ => ((7/16) + (-16160/59049) / th) ^ 2 / th)
      (Set.uIcc (66560/59049) (32/27)))
    (hcont5 : ContinuousOn (fun th : ℝ => ((3/16) + (1336/59049) / th) ^ 2 / th)
      (Set.uIcc (32/27) (74240/59049)))
    (hcont6 : ContinuousOn (fun th : ℝ => ((1/8) + (664/6561) / th) ^ 2 / th)
      (Set.uIcc (74240/59049) (3/2))) :
    (∫ th in (1)..(256/243), ((1/8) + (1328/19683) / th) ^ 2 / th) + (∫ th in (256/243)..(2432/2187), ((1/4) + (-1264/19683) / th) ^ 2 / th) + (∫ th in (2432/2187)..(66560/59049), ((3/8) + (-4000/19683) / th) ^ 2 / th) + (∫ th in (66560/59049)..(32/27), ((7/16) + (-16160/59049) / th) ^ 2 / th) + (∫ th in (32/27)..(74240/59049), ((3/16) + (1336/59049) / th) ^ 2 / th) + (∫ th in (74240/59049)..(3/2), ((1/8) + (664/6561) / th) ^ 2 / th)
    = (-373741373 / 80207262720 : ℝ)
      + ((-125 / 256 : ℝ) * log 2 + (41 / 64 : ℝ) * log 3
        + (-1 / 32 : ℝ) * log 5 + (-13 / 256 : ℝ) * log 13
        + (-5 / 64 : ℝ) * log 19 + (5 / 256 : ℝ) * log 29) := by
  rw [piece_integral2 (by norm_num)
        (fun th hth => by
          rw [Set.uIcc_of_le (by norm_num)] at hth
          exact ne_of_gt (by linarith [hth.1])) hcont1,
    piece_integral2 (by norm_num)
        (fun th hth => by
          rw [Set.uIcc_of_le (by norm_num)] at hth
          exact ne_of_gt (by linarith [hth.1])) hcont2,
    piece_integral2 (by norm_num)
        (fun th hth => by
          rw [Set.uIcc_of_le (by norm_num)] at hth
          exact ne_of_gt (by linarith [hth.1])) hcont3,
    piece_integral2 (by norm_num)
        (fun th hth => by
          rw [Set.uIcc_of_le (by norm_num)] at hth
          exact ne_of_gt (by linarith [hth.1])) hcont4,
    piece_integral2 (by norm_num)
        (fun th hth => by
          rw [Set.uIcc_of_le (by norm_num)] at hth
          exact ne_of_gt (by linarith [hth.1])) hcont5,
    piece_integral2 (by norm_num)
        (fun th hth => by
          rw [Set.uIcc_of_le (by norm_num)] at hth
          exact ne_of_gt (by linarith [hth.1])) hcont6]
  exact unnorm2_eq

end CollatzConjecture.QBHigherMomentsStage27
