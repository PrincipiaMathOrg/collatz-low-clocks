import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Squared prediction error from a coarsened landing record -/

namespace CollatzConjecture

open Finset

/-- A score has irreducible squared error in a row containing two labels
whose conditional phase means are separated by a real gap. -/
theorem twoLabelPredictionError_ge {q gap lo hi z : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hg : 0 ≤ gap) (hsep : gap ≤ hi-lo) :
    gap^2*(q*(1-q)) ≤ q*(hi-z)^2+(1-q)*(lo-z)^2 := by
  have hweight : 0 ≤ q*(1-q) := mul_nonneg hq (sub_nonneg.mpr hq')
  have hsquares : gap^2 ≤ (hi-lo)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hsep) (add_nonneg (hg.trans hsep) hg)]
  calc
    _ ≤ (hi-lo)^2*(q*(1-q)) := mul_le_mul_of_nonneg_right hsquares hweight
    _ ≤ (hi-lo)^2*(q*(1-q))+(z-(q*hi+(1-q)*lo))^2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = _ := by ring

/-- Approximate independence of a binary label from the observation leaves
its conditional variance large on average. The joint total variation in
the binary comparison is the weighted sum of `|q i - p|`. -/
theorem bernoulliConditionalVariance_ge_of_absGap {ι : Type*} (S : Finset ι)
    (w q : ι → ℝ) {p e : ℝ} (hw : ∀ i ∈ S, 0 ≤ w i)
    (hq : ∀ i ∈ S, 0 ≤ q i ∧ q i ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1)
    (hnorm : ∑ i ∈ S, w i = 1) (hmean : ∑ i ∈ S, w i*q i = p)
    (hgap : ∑ i ∈ S, w i * |q i-p| ≤ e) :
    p*(1-p)-e ≤ ∑ i ∈ S, w i*(q i*(1-q i)) := by
  have hb : ∑ i ∈ S, w i*(q i-p)^2 ≤ e := by
    refine le_trans (sum_le_sum fun i hi => ?_) hgap
    have hb : |q i-p| ≤ 1 := abs_le.mpr (by have h := hq i hi; constructor <;> linarith)
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    have hd := mul_nonneg (sub_nonneg.mpr hb) (abs_nonneg (q i-p))
    nlinarith only [hd,sq_abs (q i-p)]
  have hsum : (∑ i ∈ S, w i*(q i*(1-q i))) + ∑ i ∈ S, w i*(q i-p)^2 = p*(1-p) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ i ∈ S, ((1-2*p)*(w i*q i)+p^2*w i) := sum_congr rfl (fun i _ => by ring)
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum,hmean,hnorm]; ring
  linarith only [hb,hsum]

/-- As long as row observations barely distinguish the binary label,
arbitrary real scores based on those observations have a fixed error cost. -/
theorem phasePredictionError_ge_of_absLabelGap {ι : Type*} (S : Finset ι)
    (w q lo hi predict : ι → ℝ) {p e gap : ℝ} (hg : 0 ≤ gap)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hq : ∀ i ∈ S, 0 ≤ q i ∧ q i ≤ 1)
    (hp : 0 ≤ p ∧ p ≤ 1) (hnorm : ∑ i ∈ S, w i = 1)
    (hmean : ∑ i ∈ S, w i*q i = p) (hgap : ∑ i ∈ S, w i * |q i-p| ≤ e)
    (hsep : ∀ i ∈ S, gap ≤ hi i-lo i) :
    gap^2*(p*(1-p)-e) ≤
      ∑ i ∈ S, w i*(q i*(hi i-predict i)^2+(1-q i)*(lo i-predict i)^2) := by
  calc
    _ ≤ gap^2 * ∑ i ∈ S, w i*(q i*(1-q i)) := mul_le_mul_of_nonneg_left
      (bernoulliConditionalVariance_ge_of_absGap S w q hw hq hp hnorm hmean hgap) (sq_nonneg _)
    _ = ∑ i ∈ S, w i * (gap^2*(q i*(1-q i))) := by rw [mul_sum]; apply sum_congr rfl; intros; ring
    _ ≤ _ := sum_le_sum fun i hi' => mul_le_mul_of_nonneg_left
      (twoLabelPredictionError_ge (hq i hi').1 (hq i hi').2 hg (hsep i hi')) (hw i hi')

#print axioms twoLabelPredictionError_ge
#print axioms bernoulliConditionalVariance_ge_of_absGap
#print axioms phasePredictionError_ge_of_absLabelGap

end CollatzConjecture
