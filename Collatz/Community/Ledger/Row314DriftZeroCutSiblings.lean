import Collatz.Community.Ledger.Row314DriftZeroCutC7
import Collatz.Community.Ledger.Row314DriftZeroCutC9
import Collatz.Community.Ledger.Row314DriftZeroC10

/-! # One remaining obligation with every minimal drift-zero sibling family removed

Union of `Row314DriftZeroCutC7.FusedAllC7` (16 clock-5 + 48 c=6 + 64 c=7
cells, `L mod 11 ∈ {2,6,0,3,4,7,8}`), `Row314DriftZeroCutC9.FusedC9`
(c=9, `L mod 11 ∈ {1,5,10}`) and `Row314DriftZeroC10.Cell`
(c=10, `L mod 11 = 9`). Together these are the minimal-offset drift-zero
fusion families for every `L mod 11` class (classification n-582d507a5d).
Every member self-meets, hence is paid at every rank. -/

namespace CollatzConjecture.Row314DriftZeroCutSiblings
open Row314TariffBottom (parent Goal Tight)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314CommonRank (Paid)

/-- Every minimal drift-zero sibling family, written on `h`. -/
def FusedSiblings (h : ℕ) : Prop :=
  Row314DriftZeroCutC7.FusedAllC7 h ∨ Row314DriftZeroCutC9.FusedC9 h ∨
    Row314DriftZeroC10.Cell h

theorem fusedSiblings_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} {h : ℕ} (hit : FusedSiblings h) : Goal W P h := by
  rcases hit with hit | hit | hit
  · exact Row314DriftZeroCutC7.fusedAllC7_goal inv hit
  · exact Row314DriftZeroCutC9.fusedC9_goal inv hit
  · intro _
    exact Row314DriftZeroC10.goal inv hit

/-- The Middle-footprint obligation with every minimal drift-zero sibling
family removed. -/
def CutSiblings (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, ¬FusedSiblings h → Tight Shield Row314MiddleFootprints.Kept h → h%32768≠20871 →
    ¬Row314CompSixCuts.Six h → ¬Paid (Row314MiddleFootprints.weight L) h → ¬Checked h →
    Goal (Row314MiddleFootprints.weight L) P h

theorem remaining_iff_cutSiblings {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314MiddleFootprints.Remaining L P ↔ CutSiblings L P := by
  constructor
  · intro rem h _ t s x p c
    exact rem h t s x p c
  · intro cut h t s x p c
    by_cases hit : FusedSiblings h
    · exact fusedSiblings_goal inv hit
    · exact cut h hit t s x p c

theorem open_steps_iff_cutSiblings {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ CutSiblings L ReachesOne := by
  have inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact (Row314MiddleFootprints.open_steps_iff_remaining big).trans
    (remaining_iff_cutSiblings inv L)

#print axioms fusedSiblings_goal
#print axioms remaining_iff_cutSiblings
#print axioms open_steps_iff_cutSiblings
end CollatzConjecture.Row314DriftZeroCutSiblings
