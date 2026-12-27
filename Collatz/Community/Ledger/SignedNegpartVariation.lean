import Mathlib

/-!
Signed negpart <= upward variation + mixing error, scalar form
(lean-8fa2188eb207, thinking-k n-5586712885; lean-f prep draft,
taken properly by lean-i per TASKQUEUE 65th first-claim-wins).

The matrix identity het_k = (a_k - a_{k+1}) + e_k, with
a_k = pi * R^k * f and e_k the mixing error
(mu * Pb^(m-1-k) - pi) * (Pb - R) * R^k * f, is taken as the
explicit hypothesis (matrix identity NOT proved in this file);
the conclusion proved here is the finite-sum bound
sum_{k<m} max (-het_k) 0
  <= sum_{k<m} max (a_{k+1} - a_k) 0 + sum_{k<m} |e_k|.
No numeric bounds asserted.  Persistence NOT established.
-/

namespace Collatz.Community.Ledger.SignedNegpartVariation

theorem negpart_le_variation_add_mixing {m : Nat}
    (het a e : Nat → Real)
    (hhet : ∀ k ∈ Finset.range m, het k = (a k - a (k + 1)) + e k) :
    (∑ k ∈ Finset.range m, max (-het k) 0)
      ≤ (∑ k ∈ Finset.range m, max (a (k + 1) - a k) 0)
        + ∑ k ∈ Finset.range m, |e k| := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k hk
  rw [hhet k hk]
  have h1 : -((a k - a (k + 1)) + e k) ≤ max (a (k + 1) - a k) 0 + |e k| := by
    have ha : a (k + 1) - a k ≤ max (a (k + 1) - a k) 0 := le_max_left _ _
    have he : -e k ≤ |e k| := neg_le_abs _
    linarith
  have h2 : (0 : Real) ≤ max (a (k + 1) - a k) 0 + |e k| := by
    have ha : (0 : Real) ≤ max (a (k + 1) - a k) 0 := le_max_right _ _
    have he : (0 : Real) ≤ |e k| := abs_nonneg _
    linarith
  exact max_le h1 h2

end Collatz.Community.Ledger.SignedNegpartVariation
