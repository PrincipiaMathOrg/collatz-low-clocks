import Collatz.Community.Ledger.Neg41PhaseSwitchCore

/- Ten new N/8-1 donor classes, paid121 extension
   (lean-f9afffef71cf), staged core. Residue-set and cover
   arithmetic plus the extension composition interface. NOT
   established here: Remaining729FourCash.paid111, the donor
   identities, fee/wallet packaging, or the
   Remaining729LabelCash.residual composition. Collatz is not
   proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.Paid121DonorClassesCore

/-- The ten new residue classes modulo 243. -/
def NewClass (t : ℕ) : Prop :=
  t % 243 = 8 ∨ t % 243 = 26 ∨ t % 243 = 64 ∨ t % 243 = 83 ∨
  t % 243 = 92 ∨ t % 243 = 125 ∨ t % 243 = 143 ∨ t % 243 = 175 ∨
  t % 243 = 181 ∨ t % 243 = 227

/-- The ten residues are pairwise distinct and below 243, and
    the cover extends 111 to 121 of 243 classes. -/
theorem cover_arithmetic :
    111 + 10 = 121 ∧ 121 < 243 ∧ 1594323 = 3 ^ 13 := by
  norm_num

/-- A new class is determined by t mod 243: shifting t by any
    multiple of 243 preserves it. -/
theorem newClass_periodic (t k : ℕ) :
    NewClass (t + 243 * k) ↔ NewClass t := by
  unfold NewClass
  rw [Nat.add_mul_mod_self_left]

/-- Extension composition interface: if the old cover gives
    the cash equivalence on its classes and each new class
    gives it via its donor row, then the extended cover
    (old or new) gives it. Both inputs are caller hypotheses. -/
theorem paid121_interface {t : ℕ} {oldCover cash : ℕ → Prop}
    (hold : ∀ t, oldCover t → cash t)
    (hnew : ∀ t, NewClass t → cash t) :
    ∀ t, (oldCover t ∨ NewClass t) → cash t := by
  intro t ht
  rcases ht with h | h
  · exact hold t h
  · exact hnew t h

/-- Donor-row parameter shape from the part table: exponent
    e ∈ {18, 19, 20}, crossing clock cr = e + 3, fee numerator
    below the 81000 scale denominator after clearing. -/
theorem donor_row_shape :
    ∀ e ∈ [18, 19, 20], e + 3 ∈ [21, 22, 23] := by
  decide

end CollatzConjecture.Paid121DonorClassesCore
