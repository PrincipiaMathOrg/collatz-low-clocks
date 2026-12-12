import Collatz.Community.Ledger.Row314B729CrossedClass23
import Collatz.Community.Ledger.Row314ShieldOutsideAtMiddle

/-! # The k ≡ 2798106 (mod 2^23) crossed cut on the current Middle rank

On the b729_591 H1 pencil `index k = 1382042+2985984k` (`Row314ShieldCatalogueCoverage`), every
index is in `Row314MiddleFootprints.Explicit` and the caller fee is `2^30` at every Middle promotion
(`Row314ShieldOutsideAtMiddle.explicit_location`, `middle_caller_weight`). On `k = 2798106+2^23 z`
the unit-price DirectSupport gate-0 helper of `Row314B729CrossedClass23` buys the caller crossed
(`buys`). The class is cut from `Row314ShieldOutsideAtMiddle.Remaining` (which already removes
`k = 2+2^119 z`), keeping `¬Paid` and all guards: `remaining_iff`, `open_steps_iff_remaining`.
-/

namespace CollatzConjecture.Row314B729CrossedClass23AtMiddle
open ThreeHeightSixGateCertificates (value)
open Row314ShieldCatalogueCoverage (index)
open Row314CommonRank (Paid)
open Row314TariffBottom (parent)

theorem caller_eq (z : ℕ) :
    value Row314B729CrossedClass23.caller z = parent (index (2798106+2^23*z)) := by
  rw [Row314B729CrossedClass23.chart]
  exact Row314ShieldCatalogueCoverage.owner _

theorem explicit (z : ℕ) : Row314MiddleFootprints.Explicit (index (2798106+2^23*z)) :=
  Row314ShieldOutsideAtMiddle.explicit_location _

theorem caller_weight (E : ℕ → Prop) (L z : ℕ) :
    Row314MiddleRaise.weight E L (value Row314B729CrossedClass23.caller z) =
      2^30*value Row314B729CrossedClass23.caller z := by
  rw [Row314B729CrossedClass23.chart]
  exact Row314ShieldOutsideAtMiddle.middle_caller_weight E L (2798106+2^23*z)

theorem swapped (E : ℕ → Prop) (L z : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleRaise.weight E L)
      (parent (index (2798106+2^23*z))) := by
  rw [← caller_eq]
  apply Row314B729CrossedClass23.swapped_at_middle
  rw [caller_weight]
  exact Nat.mul_le_mul_right _ (by norm_num)

theorem buys {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L z : ℕ)
    (below : TriplingAgreementBelowWith (Row314MiddleRaise.weight E L) P
      (parent (index (2798106+2^23*z)))) :
    P (parent (index (2798106+2^23*z))) ↔ P (9 * parent (index (2798106+2^23*z)) - 1) :=
  Original54CrossedRank.buy inv (swapped E L z) below

def Cut23 (h : ℕ) : Prop := ∃ z, h = index (2798106+2^23*z)

def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314MiddleFootprints.Explicit h → ¬ Paid (Row314MiddleFootprints.weight L) h →
    ¬ Row314ShieldOutsideAtMiddle.CrossedCut h → ¬ Cut23 h →
    TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (parent h) →
      (P (parent h) ↔ P (9 * parent h - 1))

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314ShieldOutsideAtMiddle.Remaining L P ↔ Remaining L P := by
  constructor
  · intro old h ex paid cut _ below
    exact old h ex paid cut below
  · intro next h ex paid cut below
    by_cases c : Cut23 h
    · obtain ⟨z,rfl⟩ := c
      exact buys inv Row314MiddleFootprints.Allowed L z below
    · exact next h ex paid cut c below

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (Row314ShieldOutsideAtMiddle.open_steps_iff_remaining big).trans
    (remaining_iff OneFamilyChainEndToEnd.reachesOne_shortcut_invariant L)

#print axioms explicit
#print axioms buys
#print axioms remaining_iff
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314B729CrossedClass23AtMiddle
