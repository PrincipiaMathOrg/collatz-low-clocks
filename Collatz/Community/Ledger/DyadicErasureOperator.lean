import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Normed

/-! The dyadic inverse mechanism only uses that the step has a contracting right inverse. -/
namespace CollatzConjecture.DyadicErasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The negative tail of the geometric series. -/
noncomputable def inverseTail (V : E →L[ℝ] E) : E →L[ℝ] E :=
  -∑' k : ℕ, V^(k+1)

theorem inverseTail_right {T V : E →L[ℝ] E} (hTV : T*V=1) (small : ‖V‖ < 1) :
    (1-T)*inverseTail V=1 := by
  rw [inverseTail,←geom_series_mul_shift V small,mul_neg,←mul_assoc,sub_mul,one_mul,hTV,
    ←neg_mul,neg_sub,mul_neg_geom_series V small]

theorem inverseTail_norm {V : E →L[ℝ] E} (small : ‖V‖ < 1) :
    ‖inverseTail V‖ ≤ ‖V‖/(1-‖V‖) := by
  have nonneg : 0 ≤ ‖V‖ := norm_nonneg _
  have small' : ‖(‖V‖ : ℝ)‖ < 1 := by simpa [Real.norm_of_nonneg nonneg] using small
  have summableBound : Summable (fun k : ℕ => ‖V‖^(k+1)) := by
    simpa only [pow_succ] using (summable_geometric_of_norm_lt_one small').mul_right ‖V‖
  have bound (k : ℕ) := norm_pow_le' V (Nat.zero_lt_succ k)
  have summableNorm : Summable (fun k : ℕ => ‖V^(k+1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bound summableBound
  rw [inverseTail,norm_neg]
  calc
    _ ≤ ∑' k : ℕ, ‖V^(k+1)‖ := norm_tsum_le_tsum_norm summableNorm
    _ ≤ ∑' k : ℕ, ‖V‖^(k+1) := summableNorm.tsum_le_tsum bound summableBound
    _ = _ := by
      rw [←geom_series_mul_shift (‖V‖ : ℝ) small',tsum_geometric_of_norm_lt_one small',div_eq_mul_inv]

#print axioms inverseTail_right
#print axioms inverseTail_norm

end CollatzConjecture.DyadicErasure
