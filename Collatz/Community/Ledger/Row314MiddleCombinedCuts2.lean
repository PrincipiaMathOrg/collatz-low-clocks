import Collatz.Community.Ledger.Row314MiddleCombinedCuts
import Collatz.Community.Ledger.Cell28MiddleCriterion

/-! # Combined Middle cuts, with @kelvinleung's cell-28 criterion

Extends `Row314MiddleCombinedCuts.Cut` (cell 27, cell 32, H1 Shield crossed, 191 three-Floor
chains) by `Cell28MiddleCriterion.Cut` (registered crossed cell-28 rows and the whole crossed
cell-28 tower). The successor residual
`Row314TariffBottom.Sparse (weight L) Shield Kept (Checked ∨ Cut) P` is equivalent to
`Row314MiddleFootprints.Remaining L P`, hence to Collatz and to both open steps.
-/

namespace CollatzConjecture.Row314MiddleCombinedCuts2
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314MiddleFootprints (Kept weight)
open Row314TariffBottom (parent Goal)

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

def Cut (h : ℕ) : Prop := Row314MiddleCombinedCuts.Cut h ∨ Cell28MiddleCriterion.Cut h

def Extra (h : ℕ) : Prop := Checked h ∨ Cut h

abbrev Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  Row314TariffBottom.Sparse (weight L) Shield Kept Extra P

theorem cell28_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) {h : ℕ}
    (cut : Cell28MiddleCriterion.Cut h) : Goal (weight L) P h := by
  rcases cut with ⟨r,v,ok,reg,_,eq⟩ | ⟨t,j,ray,eq⟩
  · unfold Goal; rw [eq]; exact Cell28MiddleRows.buy L r ok reg v inv
  · unfold Goal; rw [eq]; exact Cell28MiddleCriterion.crossed L t j ray inv

theorem cut_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) {h : ℕ} (cut : Cut h)
    (below : TriplingAgreementBelowWith (weight L) P (parent h)) :
    P (parent h) ↔ P (9 * parent h - 1) := by
  rcases cut with c | c
  · exact Row314MiddleCombinedCuts.cut_pay inv L c below
  · exact cell28_goal inv L c below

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

#print axioms cut_pay
#print axioms remaining_iff
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314MiddleCombinedCuts2
