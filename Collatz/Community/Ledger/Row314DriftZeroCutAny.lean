import Collatz.Community.Ledger.Row314DriftZeroCutC10
import Collatz.Community.Ledger.Row314DriftZeroAnyOffset

/-! # Cutting every drift-zero sibling fusion, at every offset and in every shell, out of Remaining

`Row314DriftZeroAnyOffset.Mm.Cell` (m = L mod 11, all offsets C) self-meets at clock `L+C+5`,
paid at every rank. Extends `Row314DriftZeroCutC10.FusedAllC10`; subsumes the c=7 and c=9 cuts. -/

namespace CollatzConjecture.Row314DriftZeroCutAny
open Row314TariffBottom (parent Goal Tight)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314CommonRank (Paid)

/-- A drift-zero fusion in some shell at some offset. -/
def AnyCell (h : ℕ) : Prop :=
  Row314DriftZeroAnyOffset.M0.Cell h ∨ Row314DriftZeroAnyOffset.M1.Cell h ∨
  Row314DriftZeroAnyOffset.M2.Cell h ∨ Row314DriftZeroAnyOffset.M3.Cell h ∨
  Row314DriftZeroAnyOffset.M4.Cell h ∨ Row314DriftZeroAnyOffset.M5.Cell h ∨
  Row314DriftZeroAnyOffset.M6.Cell h ∨ Row314DriftZeroAnyOffset.M7.Cell h ∨
  Row314DriftZeroAnyOffset.M8.Cell h ∨ Row314DriftZeroAnyOffset.M9.Cell h ∨
  Row314DriftZeroAnyOffset.M10.Cell h

theorem anyCell_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ}
    (hit : AnyCell h) : P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  unfold AnyCell at hit
  rcases hit with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · exact Row314DriftZeroAnyOffset.M0.goal inv hit
  · exact Row314DriftZeroAnyOffset.M1.goal inv hit
  · exact Row314DriftZeroAnyOffset.M2.goal inv hit
  · exact Row314DriftZeroAnyOffset.M3.goal inv hit
  · exact Row314DriftZeroAnyOffset.M4.goal inv hit
  · exact Row314DriftZeroAnyOffset.M5.goal inv hit
  · exact Row314DriftZeroAnyOffset.M6.goal inv hit
  · exact Row314DriftZeroAnyOffset.M7.goal inv hit
  · exact Row314DriftZeroAnyOffset.M8.goal inv hit
  · exact Row314DriftZeroAnyOffset.M9.goal inv hit
  · exact Row314DriftZeroAnyOffset.M10.goal inv hit

/-- Clock-5, c=6, c=10 and all-offset drift-zero fused cells. -/
def FusedAny (h : ℕ) : Prop :=
  Row314DriftZeroCutC10.FusedAllC10 h ∨ AnyCell h

theorem fusedAny_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} {h : ℕ}
    (hit : FusedAny h) : Goal W P h := by
  rcases hit with hit | hit
  · exact Row314DriftZeroCutC10.fusedAllC10_goal inv hit
  · intro _
    exact anyCell_iff inv hit

/-- The Middle-footprint obligation with every drift-zero fusion removed. -/
def CutAny (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, ¬FusedAny h → Tight Shield Row314MiddleFootprints.Kept h → h%32768≠20871 →
    ¬Row314CompSixCuts.Six h → ¬Paid (Row314MiddleFootprints.weight L) h → ¬Checked h →
    Goal (Row314MiddleFootprints.weight L) P h

theorem remaining_iff_cutAny {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314MiddleFootprints.Remaining L P ↔ CutAny L P := by
  constructor
  · intro rem h _ t s x p c
    exact rem h t s x p c
  · intro cut h t s x p c
    by_cases hit : FusedAny h
    · exact fusedAny_goal inv hit
    · exact cut h hit t s x p c

theorem open_steps_iff_cutAny {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ CutAny L ReachesOne := by
  have inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact (Row314MiddleFootprints.open_steps_iff_remaining big).trans (remaining_iff_cutAny inv L)

#print axioms anyCell_iff
#print axioms remaining_iff_cutAny
#print axioms open_steps_iff_cutAny
end CollatzConjecture.Row314DriftZeroCutAny
