import Mathlib
import Collatz.Community.Ledger.NinefoldOrder

/-!
# The reversal pattern `x = 16u + 3` forces a state above `24m`

Rossi n-981bf06d26 §3 (the only reversal of a first difference): if a cycle contains odd states
`u` and `16u + 3`, then the successor of `16u+3` is `24u + 5`, so the cycle has a state
`> 24 m`. Hence under the peak cap `P < 24 m` the pattern never occurs.
Analogue of `NinefoldCompare.no_reversal`'s `8u+1 ↦ 9u+2` step.
-/

namespace CollatzConjecture.CycleSixteenGap

theorem succ_sixteen {u e y : ℕ} (hy : y % 2 = 1)
    (h : 3 * (16 * u + 3) + 1 = 2 ^ e * y) : y = 24 * u + 5 := by
  have h2 : 2 ^ e * y = 2 ^ 1 * (24 * u + 5) := by rw [← h]; ring
  exact NinefoldOrder.odd_part_unique hy (by omega) h2

theorem no_sixteen {A : Finset ℕ} {f e : ℕ → ℕ} {m u : ℕ}
    (hA : ∀ x ∈ A, f x ∈ A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hodd : ∀ x ∈ A, x % 2 = 1) (hm : ∀ x ∈ A, m ≤ x) (hP : ∀ x ∈ A, x < 24 * m)
    (hu : u ∈ A) (hx : 16 * u + 3 ∈ A) : False := by
  have hy := hA _ hx
  have heq := succ_sixteen (hodd _ hy) (he _ hx)
  have h1 := hP _ hy
  have h2 := hm u hu
  omega

end CollatzConjecture.CycleSixteenGap
