import Mathlib.Tactic

namespace CollatzConjecture.LiftMeanAverage

/-- Lift mean = class average: if a quantity depends only on the
    class `i` (value `f i`) and each class has exactly `m` lifts,
    the total over all lifts is `m` times the class total. -/
theorem lift_sum {ι : Type*} (t : Finset ι) (f : ι → ℚ) (m : ℕ) :
    ∑ p ∈ t ×ˢ Finset.range m, f p.1 = m * ∑ i ∈ t, f i := by
  rw [Finset.sum_product]
  simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_comm]

/-- Average form: for `m > 0` and nonempty class set, the mean over
    lifts equals the mean over classes. -/
theorem lift_mean {ι : Type*} (t : Finset ι) (f : ι → ℚ) {m : ℕ}
    (hm : 0 < m) (ht : t.Nonempty) :
    (∑ p ∈ t ×ˢ Finset.range m, f p.1)
        / (t.card * m : ℚ)
      = (∑ i ∈ t, f i) / t.card := by
  rw [lift_sum]
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have htQ : (t.card : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ht).ne'
  field_simp

/-- Weighted SEL form: with class weights `w i` replicated over
    lifts, weighted lift total is `m` times weighted class total. -/
theorem lift_weighted_sum {ι : Type*} (t : Finset ι) (w f : ι → ℚ)
    (m : ℕ) :
    ∑ p ∈ t ×ˢ Finset.range m, w p.1 * f p.1
      = m * ∑ i ∈ t, w i * f i := by
  rw [Finset.sum_product]
  simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_comm]

end CollatzConjecture.LiftMeanAverage
