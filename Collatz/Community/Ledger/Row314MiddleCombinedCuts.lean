import Collatz.Community.Ledger.Row314Cell27AtMiddle
import Collatz.Community.Ledger.Row314Cell32MiddlePaid
import Collatz.Community.Ledger.Row314ShieldOutsideAtMiddle
import Collatz.Community.Ledger.Row314ThreeFloorCut

/-! # All landed Middle-rank progression cuts in one successor residual

`Cut h` collects every whole affine progression of row-314 indices that is already paid at the
current `Row314MiddleFootprints.weight L` by a landed file:
* `Row314Cell27AtMiddle.Selected` (cell-27 two-Floor, Explicit Kept);
* `∃ z, h = Row314Cell32ThreeFloor.index z` (cell-32 three-Floor, `Row314Cell32MiddlePaid.paid`);
* `Row314ShieldOutsideAtMiddle.CrossedCut` (H1 Shield crossed DirectSupport purchase, Explicit);
* `Row314DirectChainCut.Selected Row314ThreeFloorCut.book` (191 three-Floor DirectSupport chains).

`Extra h := Checked h ∨ Cut h`, and the successor residual
`Row314TariffBottom.Sparse (weight L) Shield Kept Extra P` is equivalent to
`Row314MiddleFootprints.Remaining L P`, hence to Collatz and to both open steps (`2^77 < L`).
`¬Paid` and every other guard stay explicit; no finite search is used to exclude `Paid`.
-/

namespace CollatzConjecture.Row314MiddleCombinedCuts
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314MiddleFootprints (Kept weight)
open Row314TariffBottom (parent)

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- Every landed whole-progression cut at the current Middle rank. -/
def Cut (h : ℕ) : Prop :=
  Row314Cell27AtMiddle.Selected h ∨ (∃ z, h = Row314Cell32ThreeFloor.index z) ∨
    Row314ShieldOutsideAtMiddle.CrossedCut h ∨ Row314DirectChainCut.Selected Row314ThreeFloorCut.book h

def Extra (h : ℕ) : Prop := Checked h ∨ Cut h

abbrev Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  Row314TariffBottom.Sparse (weight L) Shield Kept Extra P

/-- Every cut index is paid at the current rank. -/
theorem cut_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) {h : ℕ} (cut : Cut h)
    (below : TriplingAgreementBelowWith (weight L) P (parent h)) :
    P (parent h) ↔ P (9 * parent h - 1) := by
  rcases cut with ⟨z,e⟩|⟨z,e⟩|⟨z,e⟩|sel
  · subst e
    exact Row314Cell27AtMiddle.family inv Row314MiddleFootprints.Allowed L z below
  · subst e
    exact Row314Cell32MiddlePaid.paid inv z below
  · subst e
    exact Row314ShieldOutsideAtMiddle.crossed_buys inv Row314MiddleFootprints.Allowed L z below
  · exact Row314DirectChainCut.selected_pay Row314ThreeFloorCut.good inv Row314MiddleFootprints.Allowed L sel below

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314MiddleFootprints.Remaining L P ↔ Remaining L P := by
  constructor
  · intro old h tight sp six paid extra below
    exact old h tight sp six paid (fun c => extra (Or.inl c)) below
  · intro new h tight sp six paid checked below
    by_cases cut : Cut h
    · exact cut_pay inv L cut below
    · exact new h tight sp six paid (by rintro (c|c); exacts [checked c, cut c]) below

theorem collatz_iff_remaining {L : ℕ} (big : 2^77 < L) :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔ Remaining L ReachesOne :=
  (Row314MiddleFootprints.collatz_iff_remaining big).trans
    (remaining_iff OneFamilyChainEndToEnd.reachesOne_shortcut_invariant L)

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (Row314MiddleFootprints.open_steps_iff_remaining big).trans
    (remaining_iff OneFamilyChainEndToEnd.reachesOne_shortcut_invariant L)

/-- The cell-27 and H1 Shield cuts are non-vacuous: they meet the explicit obligation set. -/
theorem cuts_explicit (z : ℕ) :
    Row314MiddleFootprints.Explicit (Row314Cell27TwoFloor.index z) ∧
    Row314MiddleFootprints.Explicit (Row314ShieldCatalogueCoverage.index (2+2^119*z)) :=
  ⟨Row314Cell27AtMiddle.explicit_location z, Row314ShieldOutsideAtMiddle.explicit_location _⟩

#print axioms cut_pay
#print axioms remaining_iff
#print axioms open_steps_iff_remaining
#print axioms cuts_explicit
end CollatzConjecture.Row314MiddleCombinedCuts
