import Collatz.Community.Ledger.HeightOneOriginalWindowCount
import Collatz.Community.Ledger.HeightOneWindowPower

namespace CollatzConjecture.HeightOneOriginalWindowTransfer
open Finset HeightOneDenseOriginalBuyers
open HeightOneBinaryDepthBudget (m)

/-- The translate and the odd part of the stride do not appear in the constant. -/
theorem power {a d u N : ℕ} (odd : Odd u) (bad : Finset ℕ)
    (fails : ∀ t ∈ bad, t < N ∧ ¬ Paid (a+2^d*u*t)) :
    bad.card^35 ≤ (2^35 * 2^(5*m d))*N^34 := by
  have sub : bad ⊆ range N := fun t ht => mem_range.mpr (fails t ht).1
  have card : bad.card ≤ N := by simpa only [card_range] using (card_le_card sub)
  apply HeightOneWindowPower.power (Nat.pow_pos (by decide)) card
  intro k h
  have threshold : 2^(5*m (d+k)) = 2^(5*m d)*2^(35*k) := by
    rw [← pow_add]; congr 1; unfold m; ring
  exact HeightOneOriginalWindowCount.uniform odd (threshold.le.trans h) bad fails

/-- Every redirect must return the comparison at its actual destination.
The finite family may be sparse as long as it exceeds the stated power bound. -/
theorem transfer {a d u N z : ℕ} (odd : Odd u) (candidates : Finset ℕ)
    (range_ok : ∀ t ∈ candidates, t < N)
    (many : (2^35*2^(5*m d))*N^34 < candidates.card^35)
    (redirect : ∀ t ∈ candidates, Paid (a+2^d*u*t) → Paid z) : Paid z := by
  by_contra failed
  exact (Nat.not_lt_of_ge (power odd candidates (fun t ht => ⟨range_ok t ht, fun h =>
    failed (redirect t ht h)⟩))) many

#print axioms power
#print axioms transfer
end CollatzConjecture.HeightOneOriginalWindowTransfer
