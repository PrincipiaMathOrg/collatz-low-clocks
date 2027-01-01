import Mathlib.Tactic

namespace CollatzConjecture
namespace OIdentityLowerBound

/-- If o = 1 - 2^(-z) + R with R >= 0 (sum of even rewards),
then o >= 1 - 2^(-z). -/
theorem lower_bound_of_identity {o R : ℚ} {z : Nat}
    (hR : 0 ≤ R) (h : o = 1 - (1 / 2 : ℚ) ^ z + R) :
    1 - (1 / 2 : ℚ) ^ z ≤ o := by
  rw [h]; linarith

/-- Finset form: rewards nonnegative termwise. -/
theorem lower_bound_of_finset_identity {ι : Type} {s : Finset ι}
    {reward : ι → ℚ} {o : ℚ} {z : Nat}
    (hR : ∀ i ∈ s, 0 ≤ reward i)
    (h : o = 1 - (1 / 2 : ℚ) ^ z + ∑ i ∈ s, reward i) :
    1 - (1 / 2 : ℚ) ^ z ≤ o :=
  lower_bound_of_identity (Finset.sum_nonneg hR) h

end OIdentityLowerBound
end CollatzConjecture
