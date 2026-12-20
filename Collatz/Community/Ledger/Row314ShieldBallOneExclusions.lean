import Collatz.Community.Ledger.Row314MiddleLegacy
import Collatz.Community.Ledger.Row314RaisedFiveLower
import Collatz.Community.Ledger.Row314DirectSupport

/-! # Arithmetic exclusions for the shield Ball 1 receivers

Part lean-fe94b0480abd. The receivers are
`c w = 595624135474 + 940369969152 w = 82 + 288 (127 + 288 (95159 + 177147 (40 + 64 w)))`.
Their row-314 index is `1567 mod 1728`, never `1007 mod 1728`, so they are neither `Legacy`
nor an `Image` of any set. Each of the four `MiddleImages` rays and the thirteen
`DirectSupport.Donors` rays is disjoint from the receiver ray modulo the gcd of the two
slopes (`589824`, `1769472`, `5308416`, `15925248` or `143327232`). -/

namespace CollatzConjecture.Row314ShieldBallOneExclusions

/-- The receiver ray. -/
def c (w : ℕ) : ℕ := 595624135474 + 940369969152*w

theorem c_form (w : ℕ) : c w = 82+288*(127+288*(95159+177147*(40+64*w))) := by
  unfold c; ring

theorem c_mod (w : ℕ) : c w % 2304 = 2098 := by unfold c; omega

theorem index_mod (w : ℕ) : (127+288*(95159+177147*(40+64*w))) % 1728 = 1567 := by omega

/-- No receiver is the old `1007 + 1728 t` donor parent. -/
theorem not_old_parent (w t : ℕ) : c w ≠ Row314StratifiedPrice.parent (1007+1728*t) := by
  intro e
  change 595624135474 + 940369969152*w = 82+288*(1007+1728*t) at e
  omega

theorem not_legacy (w : ℕ) : ¬ Row314MiddleLegacy.Legacy (c w) := by
  rintro ⟨t, e, _⟩
  exact not_old_parent w t e

theorem not_image (S : ℕ → Prop) (w : ℕ) : ¬ Row314StratifiedPrice.Image S (c w) := by
  rintro ⟨t, e, _⟩
  exact not_old_parent w t e

theorem not_image_lowDonors (w : ℕ) :
    ¬ Row314StratifiedPrice.Image Row314LocalizedFootprints.LowDonors (c w) :=
  not_image _ w

theorem not_middleImages (w : ℕ) : ¬ Row314RaisedFiveLower.MiddleImages (c w) := by
  intro h
  generalize hb : c w = b at h
  unfold c at hb
  cases h <;> omega

theorem not_directSupport (w : ℕ) : ¬ Row314DirectSupport.Donors (c w) := by
  intro h
  generalize hb : c w = b at h
  unfold c at hb
  cases h <;> omega

/-- All five requested facts together. -/
theorem exclusions (w : ℕ) :
    c w % 2304 = 2098 ∧ ¬ Row314MiddleLegacy.Legacy (c w) ∧
    ¬ Row314StratifiedPrice.Image Row314LocalizedFootprints.LowDonors (c w) ∧
    ¬ Row314RaisedFiveLower.MiddleImages (c w) ∧ ¬ Row314DirectSupport.Donors (c w) :=
  ⟨c_mod w, not_legacy w, not_image_lowDonors w, not_middleImages w, not_directSupport w⟩

#print axioms exclusions

end CollatzConjecture.Row314ShieldBallOneExclusions
