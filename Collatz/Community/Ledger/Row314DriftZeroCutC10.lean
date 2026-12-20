import Collatz.Community.Ledger.Row314DriftZeroCutC6
import Collatz.Community.Ledger.Row314DriftZeroC10

/-! # Cutting the c=10 sibling drift-zero family (m = L mod 11 = 9) out of Remaining

`Row314DriftZeroC10.Cell` (all 256 cells `(L mod 2816, w mod 1024)` by one generic lemma)
self-meets at clock `L+15`, paid at every rank. Extends `Row314DriftZeroCutC6.FusedAllC6`. -/

namespace CollatzConjecture.Row314DriftZeroCutC10
open Row314TariffBottom (parent Goal Tight)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314CommonRank (Paid)

/-- Clock-5, c=6 and c=10 fused cells. -/
def FusedAllC10 (h : ℕ) : Prop :=
  Row314DriftZeroCutC6.FusedAllC6 h ∨ Row314DriftZeroC10.Cell h

theorem fusedAllC10_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} {h : ℕ}
    (hit : FusedAllC10 h) : Goal W P h := by
  rcases hit with hit | hit
  · exact Row314DriftZeroCutC6.fusedAllC6_goal inv hit
  · intro _
    exact Row314DriftZeroC10.goal inv hit

/-- The Middle-footprint obligation with clock-5, c=6 and c=10 fused cells removed. -/
def CutC10 (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, ¬FusedAllC10 h → Tight Shield Row314MiddleFootprints.Kept h → h%32768≠20871 →
    ¬Row314CompSixCuts.Six h → ¬Paid (Row314MiddleFootprints.weight L) h → ¬Checked h →
    Goal (Row314MiddleFootprints.weight L) P h

theorem remaining_iff_cutC10 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314MiddleFootprints.Remaining L P ↔ CutC10 L P := by
  constructor
  · intro rem h _ t s x p c
    exact rem h t s x p c
  · intro cut h t s x p c
    by_cases hit : FusedAllC10 h
    · exact fusedAllC10_goal inv hit
    · exact cut h hit t s x p c

theorem open_steps_iff_cutC10 {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ CutC10 L ReachesOne := by
  have inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact (Row314MiddleFootprints.open_steps_iff_remaining big).trans (remaining_iff_cutC10 inv L)

#print axioms fusedAllC10_goal
#print axioms remaining_iff_cutC10
#print axioms open_steps_iff_cutC10
end CollatzConjecture.Row314DriftZeroCutC10
