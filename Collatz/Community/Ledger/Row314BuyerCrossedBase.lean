import Collatz.Community.Ledger.Row314BuyerFootprints
import Collatz.Community.Ledger.Row314RawOneDonor

/-! The crossed purchase rule on the base Buyer criterion, including the
independent-clock row-9 witness and the separate issue of donor eligibility. -/
namespace CollatzConjecture.Row314BuyerCrossedBase

open Function
open Row314TariffBottom (parent Goal)
open Row314BuyerFootprints (weight)
open Row314SmallerTransfers (Meets)
open TwoHelperBook (B E)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314BuyerFootprints.Explicit L h →
    ¬Row314CommonRank.Paid (weight L) h →
    ¬Original54CrossedRank.Swapped (weight L) (parent h) → Goal (weight L) P h

theorem remaining_iff (L : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314BuyerFootprints.Remaining L P ↔ Remaining L P := by
  constructor
  · intro old h ⟨tight, sp, six, checked⟩ paid _
    exact old h tight sp six paid checked
  · intro remaining h tight sp six paid checked
    by_cases crossed : Original54CrossedRank.Swapped (weight L) (parent h)
    · exact Original54CrossedRank.buy inv crossed
    · exact remaining h ⟨tight, sp, six, checked⟩ paid crossed

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (Row314BuyerFootprints.open_steps_iff_remaining big).trans (remaining_iff L invariant)

private def marker (n : ℕ) : ℕ := if n = 1 then 0 else 1

/-- At an arbitrary rank, Swapped can hold while every eligible site fails the price test. -/
theorem swapped_without_eligible :
    Original54CrossedRank.Swapped marker (parent 0) ∧
      ¬∃ d, (d % 576 = 82 ∨ d % 2304 = 2098) ∧ marker d < marker (parent 0) := by
  constructor
  · exact ⟨1, 89, 0, 70, 3, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · rintro ⟨d, eligible, cheap⟩
    have eq : d = 1 := by
      by_contra ne
      simp [marker, parent, ne] at cheap
    subst d
    rcases eligible with phase | phase <;> norm_num at phase

def rowNineIndex (t : ℕ) : ℕ := 6324749295 + 34359738368 * t

theorem row_nine_parent (t : ℕ) : parent (rowNineIndex t) = B 9 t := by
  change 82 + 288 * (6324749295 + 34359738368 * t) = 1821527797042 + 9895604649984 * t
  omega

theorem row_nine_donor_phase (t : ℕ) : E 9 t % 576 = 82 := by
  change (115398711442 + 626913312768 * t) % 576 = 82
  omega

theorem row_nine_contacts (t : ℕ) :
    Meets (B 9 t) (9 * E 9 t - 1) ∧ Meets (9 * B 9 t - 1) (E 9 t) := by
  have smaller : E 9 t < B 9 t := by
    change 115398711442 + 626913312768 * t < 1821527797042 + 9895604649984 * t
    omega
  let mark (x : ℕ) : ℕ := if x = E 9 t then 0 else 1
  have cheap : mark (E 9 t) < mark (B 9 t) := by simp [mark, ne_of_gt smaller]
  obtain ⟨d, i, j, k, l, _, _, order, hi, lo⟩ := Row314RawOneDonor.row9_swapped t cheap
  have eq : d = E 9 t := by
    by_contra ne
    simp [mark, ne, ne_of_gt smaller] at order
  subst d
  exact ⟨⟨k, l, lo⟩, ⟨i, j, hi⟩⟩


#print axioms open_steps_iff_remaining
#print axioms swapped_without_eligible
#print axioms row_nine_contacts
end CollatzConjecture.Row314BuyerCrossedBase
