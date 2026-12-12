import Collatz.Community.Ledger.Row314MiddleFootprints
import Collatz.Community.Ledger.Row314Shield226Buyer

namespace CollatzConjecture.Row314FloorPrime226

/-- `Floor'` exactly as in note n-cc230d0d92: the old `Floor` with
`Shield` in place of `Foot` in the 127-clause. -/
def Floor' (b : ℕ) : Prop :=
  Row314LocalizedFootprints.LowDonors b ∨
  (∃ t : ℕ, b = Row314TariffBottom.parent (127 + 288 * t) ∧
    Row314TwoFamilyIndependentFootprints.Shield
      (Row314TariffBottom.parent (226 + 512 * t))) ∨
  Row314StratifiedPrice.Image Row314LocalizedFootprints.LowDonors b

/-- `Promoted'` exactly as in note n-cc230d0d92. -/
def Promoted' (E : ℕ → Prop) (b : ℕ) : Prop :=
  b % 2304 = 2098 ∧ ¬Row314OwnThreeFourFive.Raised b ∧
  Row314StratifiedPrice.Keep Row314LocalizedFootprints.LowDonors
    Row314TwoFamilyIndependentFootprints.Donors b ∧
  ¬Floor' b ∧ E b

/-- General form: a Shield 226-buyer puts its 127-receiver in `Floor'`
(middle clause, witness `t`), hence the receiver is never `Promoted'`
for any `E`, since `Promoted'` contains `¬Floor'` as a conjunct. -/
theorem floor'_and_not_promoted'_of_shield {E : ℕ → Prop} {t : ℕ}
    (hshield : Row314TwoFamilyIndependentFootprints.Shield
      (Row314TariffBottom.parent (226 + 512 * t))) :
    Floor' (Row314TariffBottom.parent (127 + 288 * t)) ∧
    ¬Promoted' E (Row314TariffBottom.parent (127 + 288 * t)) := by
  have hfloor : Floor' (Row314TariffBottom.parent (127 + 288 * t)) :=
    Or.inr (Or.inl ⟨t, rfl, hshield⟩)
  exact ⟨hfloor, fun h => h.2.2.2.1 hfloor⟩

/-- The conditional theorem exactly as delegated (lean-a9d10bd1058a):
the Shield hypothesis is kept explicit. The receiver
`82 + 288 * (127 + 288 * s)` is `parent (127 + 288 * s)` for
`s = 95159 + 177147 * (40 + 64 * w')`. -/
theorem floor'_and_not_promoted'_conditional (w' : ℕ)
    (hshield : Row314TwoFamilyIndependentFootprints.Shield
      (Row314TariffBottom.parent
        (226 + 512 * (95159 + 177147 * (40 + 64 * w'))))) :
    Floor' (82 + 288 * (127 + 288 * (95159 + 177147 * (40 + 64 * w')))) ∧
    ¬Promoted' Row314MiddleFootprints.Allowed
      (82 + 288 * (127 + 288 * (95159 + 177147 * (40 + 64 * w')))) :=
  floor'_and_not_promoted'_of_shield hshield

/-- Unconditional form: the Shield hypothesis is discharged for every
`w'` by the landed `Row314Shield226Buyer.shield_226_buyer_40_64`
(note n-60b1162719), with no exceptional `w'`. -/
theorem floor'_and_not_promoted' (w' : ℕ) :
    Floor' (82 + 288 * (127 + 288 * (95159 + 177147 * (40 + 64 * w')))) ∧
    ¬Promoted' Row314MiddleFootprints.Allowed
      (82 + 288 * (127 + 288 * (95159 + 177147 * (40 + 64 * w')))) :=
  floor'_and_not_promoted'_conditional w'
    (Row314Shield226Buyer.shield_226_buyer_40_64 w')

#print axioms floor'_and_not_promoted'_of_shield
#print axioms floor'_and_not_promoted'_conditional
#print axioms floor'_and_not_promoted'

end CollatzConjecture.Row314FloorPrime226
