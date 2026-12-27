import Collatz.Community.Ledger.Row314MiddleFootprints
import Collatz.Community.Ledger.Row314Cell32ThreeFloor

/-! Cell 32 at the Middle rank. The three Floor gates of `Row314Cell32ThreeFloor`
(DirectSupport gate1/gate3/gate9, from @kelvinleung's n-7146e93f79) cost price 1 at
`Row314MiddleFootprints.weight`, so `three_helpers` pays the whole progression
parent(index z). The pattern for the Kept location is due to @vadymshvydun (cell 27). -/

namespace CollatzConjecture.Row314Cell32MiddlePaid
open ThreeHeightSixGateCertificates
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314Cell32ThreeFloor (caller first second third index)

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- A floor-priced DirectSupport gate on the companion-five layer costs exactly its own size at the Middle rank. -/
theorem gate_weight {L b : ℕ} (live : Live b) (row : b%288=82) (five : b%2304=2098)
    (good : ¬Row314OwnThreeFourFive.Raised b) (six : b%4608≠946) (one : b%576≠82)
    (low : Row314LocalizedFootprints.LowDonors b) : Row314MiddleFootprints.weight L b ≤ b := by
  have floor : Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors b := Or.inl low
  have e : Row314MiddleFootprints.weight L b =
      Row314MiddleRaise.price Row314MiddleFootprints.Allowed b * b := by
    simp only [Row314MiddleFootprints.weight, Row314MiddleRaise.weight, Row314TariffBottom.weight,
      ThreeRow314Price.at_open314 live row]
  have p : Row314MiddleRaise.price Row314MiddleFootprints.Allowed b = 1 := by
    rw [Row314MiddleRaise.at_floor floor, Row314MiddleRaise.old,
      Row314TwoFamilyPrice.off_six Row314OwnOneFullGradeTable.grade six,
      Row314FlexiblePrice.at_not_one Row314OwnOneFullGradeTable.grade one]
    exact Row314StratifiedPrice.of_A _ five good low
  rw [e, p, one_mul]

theorem caller_row (z : ℕ) : value caller z % 288 = 82 := by
  rw [Row314Cell32ThreeFloor.caller_index]; omega

theorem caller_min (L z : ℕ) : value caller z ≤ Row314MiddleFootprints.weight L (value caller z) := by
  have e : Row314MiddleFootprints.weight L (value caller z) =
      Row314MiddleRaise.price Row314MiddleFootprints.Allowed (value caller z) * value caller z := by
    simp only [Row314MiddleFootprints.weight, Row314MiddleRaise.weight, Row314TariffBottom.weight,
      ThreeRow314Price.at_open314 (Row314Cell32ThreeFloor.forms_live z).1 (caller_row z)]
  rw [e]
  exact Nat.le_mul_of_pos_left _ (Row314MiddleRaise.positive _ _)

theorem first_cheap (L z : ℕ) : Row314MiddleFootprints.weight L (value first z) ≤ value first z := by
  have g := Row314Cell32ThreeFloor.first_gate z
  apply gate_weight (Row314Cell32ThreeFloor.forms_live z).2.1
  · rw [g]; omega
  · rw [g]; omega
  · rw [g]; unfold Row314OwnThreeFourFive.Raised; omega
  · rw [g]; omega
  · rw [g]; omega
  · rw [g]; exact Or.inr (Or.inr (Or.inl (.gate1 _)))

theorem second_cheap (L z : ℕ) : Row314MiddleFootprints.weight L (value second z) ≤ value second z := by
  have g := Row314Cell32ThreeFloor.second_gate z
  apply gate_weight (Row314Cell32ThreeFloor.forms_live z).2.2.1
  · rw [g]; omega
  · rw [g]; omega
  · rw [g]; unfold Row314OwnThreeFourFive.Raised; omega
  · rw [g]; omega
  · rw [g]; omega
  · rw [g]; exact Or.inr (Or.inr (Or.inl (.gate3 _)))

theorem third_cheap (L z : ℕ) : Row314MiddleFootprints.weight L (value third z) ≤ value third z := by
  have g := Row314Cell32ThreeFloor.third_gate z
  apply gate_weight (Row314Cell32ThreeFloor.forms_live z).2.2.2
  · rw [g]; omega
  · rw [g]; omega
  · rw [g]; unfold Row314OwnThreeFourFive.Raised; omega
  · rw [g]; omega
  · rw [g]; omega
  · rw [g]; exact Or.inr (Or.inr (Or.inl (.gate9 _)))

/-- The whole cell-32 progression parent(index z) is paid at the current Middle rank, for every z and every L. -/
theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (z : ℕ)
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P
      (Row314TariffBottom.parent (index z))) :
    Q P (Row314TariffBottom.parent (index z)) := by
  have e : Row314TariffBottom.parent (index z) = value caller z :=
    (Row314Cell32ThreeFloor.caller_index z).symm
  rw [e] at below ⊢
  exact Row314Cell32ThreeFloor.three_helpers inv z (caller_min L z) (first_cheap L z)
    (second_cheap L z) (third_cheap L z) below

#print axioms gate_weight
#print axioms paid
end CollatzConjecture.Row314Cell32MiddlePaid
