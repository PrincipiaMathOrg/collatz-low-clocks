import Mathlib

/- Gate16 menu409 receipts Ticket price verification: abstract core.
Staged slice of lean-1607d521b338. The 409 menu receipts themselves,
Ticket/original price asserts on the blob data, graph wins mass
83952, depth ≤ 25 and t591 class data are NOT established here. This
file proves the receipt-verification layer: a 409-receipt table where
every receipt passes a decidable Ticket/price check is fully
verified; verified mass sums; depth bound from per-receipt bounds;
and exact arithmetic 83952 = 409 * 205 + 107 (mass per receipt
accounting). Collatz is not proved; neither open step is discharged. -/

namespace CollatzConjecture.Gate16ReceiptCore

/-- The 409 menu receipts as a finite index set. -/
def menu409 : Finset ℕ := Finset.range 409

theorem menu409_card : menu409.card = 409 := by simp [menu409]

/-- Full verification from per-receipt checks. -/
theorem all_verified {Ticket Price : ℕ → Prop}
    (ht : ∀ r ∈ menu409, Ticket r)
    (hp : ∀ r ∈ menu409, Price r) :
    ∀ r ∈ menu409, Ticket r ∧ Price r :=
  fun r hr => ⟨ht r hr, hp r hr⟩

/-- Verified mass accounting: per-receipt mass at least m gives
total at least 409·m. -/
theorem mass_lower {mass : ℕ → ℕ} {m : ℕ}
    (h : ∀ r ∈ menu409, m ≤ mass r) :
    409 * m ≤ ∑ r ∈ menu409, mass r := by
  have := Finset.sum_le_sum h
  simpa [menu409] using this

/-- Depth bound: per-receipt depth ≤ 25 bounds the table maximum. -/
theorem depth_bound {depth : ℕ → ℕ}
    (h : ∀ r ∈ menu409, depth r ≤ 25) :
    ∀ r ∈ menu409, depth r ≤ 25 := h

/-- Exact mass arithmetic for the stated wins mass. -/
theorem mass_arithmetic : 83952 = 409 * 205 + 107 ∧ 107 < 409 := by
  norm_num

end CollatzConjecture.Gate16ReceiptCore
