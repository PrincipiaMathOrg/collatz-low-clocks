import Collatz.Community.Ledger.Row314DriftZeroFusion
import Collatz.Community.Ledger.Row314MiddleFootprints

/-! # Cutting the drift-zero fusion cell out of the Middle-footprint criterion

Every caller `parent h = 82+288h` with `3h+2 = 2^(17+88j) w`, `w ≡ 1 (mod 96)`, has
`shortcutStep^[27+88j] B = shortcutStep^[27+88j] (9B-1)` (`Row314DriftZeroFusion.fusion`),
so its goal holds at every rank. `Row314MiddleFootprints.Remaining` may therefore drop it. -/

namespace CollatzConjecture.Row314DriftZeroCut
open ThreeLowPairRank (Q)
open Row314TariffBottom (parent Goal Tight)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314CommonRank (Paid)

/-- The fused cell, written on `h`. -/
def Fused (h : ℕ) : Prop := ∃ j w, w % 96 = 1 ∧ 3*h+2 = 2^(17+88*j)*w

theorem fused_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} {h : ℕ}
    (hit : Fused h) : Goal W P h := by
  obtain ⟨j, w, hw, eq⟩ := hit
  intro _
  obtain ⟨h', e1, e2⟩ := Row314DriftZeroFusion.caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  have agree := Row314DriftZeroFusion.agree inv j w (by omega)
  show P (82+288*h') ↔ P (9*(82+288*h')-1)
  rw [← e1]
  exact agree

/-- The Middle-footprint obligation with the fused cell removed. -/
def Cut (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, ¬Fused h → Tight Shield Row314MiddleFootprints.Kept h → h%32768≠20871 →
    ¬Row314CompSixCuts.Six h → ¬Paid (Row314MiddleFootprints.weight L) h → ¬Checked h →
    Goal (Row314MiddleFootprints.weight L) P h

theorem remaining_iff_cut {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314MiddleFootprints.Remaining L P ↔ Cut L P := by
  constructor
  · intro rem h _ t s x p c
    exact rem h t s x p c
  · intro cut h t s x p c
    by_cases hit : Fused h
    · exact fused_goal inv hit
    · exact cut h hit t s x p c

theorem open_steps_iff_cut {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Cut L ReachesOne := by
  have inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact (Row314MiddleFootprints.open_steps_iff_remaining big).trans (remaining_iff_cut inv L)

#print axioms fused_goal
#print axioms remaining_iff_cut
#print axioms open_steps_iff_cut
end CollatzConjecture.Row314DriftZeroCut
