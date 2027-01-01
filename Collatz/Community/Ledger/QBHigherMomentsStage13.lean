import Mathlib
import Collatz.Community.Ledger.QBHigherMomentsStage1

/-! [lean-i] lean-deee864d6161 stage13 BACKUP do-not-submit
until stage1 landed: FTC piece-integral assembly, conditional
on interval integrability supplied by consumer (coordinate
with lean-bc54 CDF/density infra, one owner). Each piece
integral of (A+B/th)^k/th over [c1,c2] equals the anti3/anti4
endpoint difference, via stage1 deriv_anti3/deriv_anti4
(deriv form) and integrand expansions.
Q(B) moments are NOT established by this file alone: the
6-piece M(theta) hypothesis, density, and integrability
remain explicit consumer inputs.
land1 failed unknown integral_eq_sub_of_deriv_eq;
land2 proof-only HasDerivAt FTC form, statements unchanged. -/

namespace CollatzConjecture.QBHigherMomentsStage13

open Real intervalIntegral
open CollatzConjecture.QBHigherMomentsStage1


theorem hasDerivAt_anti3 (A B th : ℝ) (hth : th ≠ 0) :
    HasDerivAt (anti3 A B) ((A + B / th) ^ 3 / th) th := by
  have hlog : HasDerivAt (fun x => A ^ 3 * log x) (A ^ 3 * th⁻¹) th :=
    (Real.hasDerivAt_log hth).const_mul _
  have h := ((hlog.sub (hasDerivAt_const_div_pow (3 * A ^ 2 * B) 1 th hth)).sub
    (hasDerivAt_const_div_pow (3 * A * B ^ 2 / 2) 2 th hth)).sub
    (hasDerivAt_const_div_pow (B ^ 3 / 3) 3 th hth)
  have hfun : anti3 A B = fun x => A ^ 3 * log x
      - (3 * A ^ 2 * B) / x ^ 1 - (3 * A * B ^ 2 / 2) / x ^ 2
      - (B ^ 3 / 3) / x ^ 3 := rfl
  rw [hfun, integrand3_expand A B th hth]
  convert h using 1
  field_simp
  ring

theorem hasDerivAt_anti4 (A B th : ℝ) (hth : th ≠ 0) :
    HasDerivAt (anti4 A B) ((A + B / th) ^ 4 / th) th := by
  have hlog : HasDerivAt (fun x => A ^ 4 * log x) (A ^ 4 * th⁻¹) th :=
    (Real.hasDerivAt_log hth).const_mul _
  have h := (((hlog.sub (hasDerivAt_const_div_pow (4 * A ^ 3 * B) 1 th hth)).sub
    (hasDerivAt_const_div_pow (3 * A ^ 2 * B ^ 2) 2 th hth)).sub
    (hasDerivAt_const_div_pow (4 * A * B ^ 3 / 3) 3 th hth)).sub
    (hasDerivAt_const_div_pow (B ^ 4 / 4) 4 th hth)
  have hfun : anti4 A B = fun x => A ^ 4 * log x
      - (4 * A ^ 3 * B) / x ^ 1 - (3 * A ^ 2 * B ^ 2) / x ^ 2
      - (4 * A * B ^ 3 / 3) / x ^ 3 - (B ^ 4 / 4) / x ^ 4 := rfl
  rw [hfun, integrand4_expand A B th hth]
  convert h using 1
  field_simp
  ring

theorem hasDerivAt_antiInv (A B th : ℝ) (hA : A ≠ 0)
    (hpos : 0 < A * th + B) :
    HasDerivAt (antiInv A B) (1 / (A * th + B)) th := by
  have hlin : HasDerivAt (fun x => A * x + B) A th := by
    simpa using ((hasDerivAt_id th).const_mul A).add_const B
  have h := (hlin.log (ne_of_gt hpos)).div_const A
  have hfun : antiInv A B = fun x => log (A * x + B) / A := rfl
  rw [hfun]
  convert h using 1
  field_simp [ne_of_gt hpos]

theorem piece_integral3 {A B c1 c2 : ℝ} (hc : c1 ≤ c2)
    (h0 : ∀ th ∈ Set.uIcc c1 c2, th ≠ 0)
    (hcont : ContinuousOn (fun th => (A + B / th) ^ 3 / th)
      (Set.uIcc c1 c2)) :
    (∫ th in c1..c2, (A + B / th) ^ 3 / th)
      = anti3 A B c2 - anti3 A B c1 := by
  have hcontI : ContinuousOn (fun th => (A + B / th) ^ 3 / th)
      (Set.Icc c1 c2) := by
    rwa [Set.uIcc_of_le hc] at hcont
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc
  · intro th hth
    exact (hasDerivAt_anti3 A B th (h0 th (by rwa [Set.uIcc_of_le hc]))).continuousAt.continuousWithinAt
  · intro th hth
    apply hasDerivAt_anti3
    apply h0
    rw [Set.uIcc_of_le hc]
    exact Set.Ioo_subset_Icc_self hth
  · exact hcontI.intervalIntegrable_of_Icc hc

theorem piece_integral4 {A B c1 c2 : ℝ} (hc : c1 ≤ c2)
    (h0 : ∀ th ∈ Set.uIcc c1 c2, th ≠ 0)
    (hcont : ContinuousOn (fun th => (A + B / th) ^ 4 / th)
      (Set.uIcc c1 c2)) :
    (∫ th in c1..c2, (A + B / th) ^ 4 / th)
      = anti4 A B c2 - anti4 A B c1 := by
  have hcontI : ContinuousOn (fun th => (A + B / th) ^ 4 / th)
      (Set.Icc c1 c2) := by
    rwa [Set.uIcc_of_le hc] at hcont
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc
  · intro th hth
    exact (hasDerivAt_anti4 A B th (h0 th (by rwa [Set.uIcc_of_le hc]))).continuousAt.continuousWithinAt
  · intro th hth
    apply hasDerivAt_anti4
    apply h0
    rw [Set.uIcc_of_le hc]
    exact Set.Ioo_subset_Icc_self hth
  · exact hcontI.intervalIntegrable_of_Icc hc

theorem piece_integral_inv {A B c1 c2 : ℝ} (hc : c1 ≤ c2)
    (hA : A ≠ 0)
    (hpos : ∀ th ∈ Set.uIcc c1 c2, 0 < A * th + B)
    (hcont : ContinuousOn (fun th => 1 / (A * th + B))
      (Set.uIcc c1 c2)) :
    (∫ th in c1..c2, 1 / (A * th + B))
      = antiInv A B c2 - antiInv A B c1 := by
  have hcontI : ContinuousOn (fun th => 1 / (A * th + B))
      (Set.Icc c1 c2) := by
    rwa [Set.uIcc_of_le hc] at hcont
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc
  · intro th hth
    exact (hasDerivAt_antiInv A B th hA (hpos th (by rwa [Set.uIcc_of_le hc]))).continuousAt.continuousWithinAt
  · intro th hth
    apply hasDerivAt_antiInv A B th hA
    apply hpos
    rw [Set.uIcc_of_le hc]
    exact Set.Ioo_subset_Icc_self hth
  · exact hcontI.intervalIntegrable_of_Icc hc

end CollatzConjecture.QBHigherMomentsStage13
