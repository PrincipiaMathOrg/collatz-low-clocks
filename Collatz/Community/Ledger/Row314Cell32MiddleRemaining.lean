import Collatz.Community.Ledger.Row314Cell32MiddlePaid

/-! # Cell 32 wired into a Middle successor residual

`Extra' h := Checked h ∨ ∃ z, h = Row314Cell32ThreeFloor.index z`, where `Checked` is the
exclusion predicate used by `Row314MiddleFootprints.Remaining`
(`Row314TwoFamilyIndependentFootprints.Checked`). With @michaelcole's
`Row314Cell32MiddlePaid.paid` for the new disjunct, the residual
`Row314TariffBottom.Sparse (Row314MiddleFootprints.weight L) Shield Kept Extra' P` is equivalent to
`Row314MiddleFootprints.Remaining L P`, hence to Collatz and to the two open steps for `2^77 < L`.
-/

namespace CollatzConjecture.Row314Cell32MiddleRemaining
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314MiddleFootprints (Kept weight)

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000

/-- The successor exclusion: the old `Checked` cells or the whole cell-32 progression. -/
def Extra' (h : ℕ) : Prop := Checked h ∨ ∃ z, h = Row314Cell32ThreeFloor.index z

/-- The successor residual. -/
abbrev Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  Row314TariffBottom.Sparse (weight L) Shield Kept Extra' P

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314MiddleFootprints.Remaining L P ↔ Remaining L P := by
  constructor
  · intro old h tight sp six paid extra below
    exact old h tight sp six paid (fun c => extra (Or.inl c)) below
  · intro new h tight sp six paid checked below
    by_cases cut : ∃ z, h = Row314Cell32ThreeFloor.index z
    · obtain ⟨z,e⟩ := cut
      subst e
      exact Row314Cell32MiddlePaid.paid inv z below
    · exact new h tight sp six paid (by rintro (c|c); exacts [checked c, cut c]) below

theorem collatz_iff_remaining {L : ℕ} (big : 2^77 < L) :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔ Remaining L ReachesOne :=
  (Row314MiddleFootprints.collatz_iff_remaining big).trans
    (remaining_iff OneFamilyChainEndToEnd.reachesOne_shortcut_invariant L)

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (Row314MiddleFootprints.open_steps_iff_remaining big).trans
    (remaining_iff OneFamilyChainEndToEnd.reachesOne_shortcut_invariant L)

#print axioms remaining_iff
#print axioms collatz_iff_remaining
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314Cell32MiddleRemaining
