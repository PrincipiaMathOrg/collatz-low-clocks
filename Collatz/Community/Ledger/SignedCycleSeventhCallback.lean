import Collatz.Community.Ledger.SignedCycleSeventhBookCover
import Collatz.Community.Ledger.Row314ShieldFloorCuts

namespace CollatzConjecture.SignedCycleSeventhCallback

open Row314CommonRank (Below Paid parent)
open Row314ShieldFloor (Explicit' joint)
open SignedCycleSeventhBookCover (Cell caller cells paid_of_listed)
open ThreeLowPairRank (Q)

/-- Every listed progression pays at the exact parent index of its caller. -/
theorem paid_at_index (c : Cell) (mem : c ∈ cells) (z L : ℕ) :
    let h := (caller (c.start + c.step * z) - 82) / 288
    parent h = caller (c.start + c.step * z) ∧ Explicit' h ∧ Paid (joint L) h := by
  obtain ⟨h, address, companion, paid⟩ := paid_of_listed c mem z L
  have index : (caller (c.start + c.step * z) - 82) / 288 = h := by
    rw [address]
    omega
  dsimp only
  rw [index]
  exact ⟨address.symm, companion, paid⟩

/-- Transfer the certificate to any index with the same physical parent. -/
theorem paid_at_parent {c : Cell} (mem : c ∈ cells) {z h L : ℕ}
    (address : parent h = caller (c.start + c.step * z)) :
    Explicit' h ∧ Paid (joint L) h := by
  obtain ⟨same, companion, paid⟩ := paid_at_index c mem z L
  have index : (caller (c.start + c.step * z) - 82) / 288 = h := by
    rw [← address]
    change (82 + 288 * h - 82) / 288 = h
    omega
  rw [index] at companion paid
  exact ⟨companion, paid⟩

/-- The listed comparison discharges the callback using the actual smaller-rank hypothesis. -/
theorem pay_at_parent {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {c : Cell} (mem : c ∈ cells) {z h L : ℕ}
    (address : parent h = caller (c.start + c.step * z))
    (below : Below (joint L) P (parent h)) : Q P (parent h) :=
  Row314CommonRank.pay inv (paid_at_parent mem address).2 below

/-- The listed parent cannot meet the unpaid gate in the Shield-Floor suite. -/
theorem not_unpaid {c : Cell} (mem : c ∈ cells) {z h : ℕ} (L : ℕ)
    (address : parent h = caller (c.start + c.step * z)) :
    ¬ (¬ Paid (joint L) h) :=
  fun unpaid => unpaid (paid_at_parent mem address).2

end CollatzConjecture.SignedCycleSeventhCallback
