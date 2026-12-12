import Collatz.Community.Ledger.Row314DriftZeroCut
import Collatz.Community.Ledger.Row314DriftZeroCellsA
import Collatz.Community.Ledger.Row314DriftZeroCellsB1
import Collatz.Community.Ledger.Row314DriftZeroCellsB2

/-! # Cutting all 16 clock-5 drift-zero fusion cells out of the Middle-footprint criterion

The 16 cells `(L mod 88, w mod 32)` of n-51c36f53ee: (17,1) in
`Row314DriftZeroFusion`, five in `Row314DriftZeroCellsA`, ten in
`Row314DriftZeroCellsB1/B2`. Every caller in any cell self-meets at clock `L+10`,
so its goal holds at every rank with no rank comparison.
`Row314MiddleFootprints.Remaining` may therefore drop all of them. -/

namespace CollatzConjecture.Row314DriftZeroCutAll
open Row314TariffBottom (parent Goal Tight)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314CommonRank (Paid)

/-- The union of the 16 fused cells, written on `h`. -/
def FusedAll (h : ℕ) : Prop :=
  Row314DriftZeroCut.Fused h ∨
  Row314DriftZeroCellsA.C2_3.Cell h ∨
  Row314DriftZeroCellsA.C6_11.Cell h ∨
  Row314DriftZeroCellsA.C13_9.Cell h ∨
  Row314DriftZeroCellsA.C24_27.Cell h ∨
  Row314DriftZeroCellsA.C28_3.Cell h ∨
  Row314DriftZeroCellsB1.C35_17.Cell h ∨
  Row314DriftZeroCellsB1.C39_9.Cell h ∨
  Row314DriftZeroCellsB1.C46_19.Cell h ∨
  Row314DriftZeroCellsB1.C50_27.Cell h ∨
  Row314DriftZeroCellsB1.C57_25.Cell h ∨
  Row314DriftZeroCellsB2.C61_17.Cell h ∨
  Row314DriftZeroCellsB2.C68_11.Cell h ∨
  Row314DriftZeroCellsB2.C72_19.Cell h ∨
  Row314DriftZeroCellsB2.C79_1.Cell h ∨
  Row314DriftZeroCellsB2.C83_25.Cell h

theorem fusedAll_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} {h : ℕ}
    (hit : FusedAll h) : Goal W P h := by
  rcases hit with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · exact Row314DriftZeroCut.fused_goal inv hit
  all_goals
    intro _
    first
      | exact Row314DriftZeroCellsA.C2_3.goal inv hit
      | exact Row314DriftZeroCellsA.C6_11.goal inv hit
      | exact Row314DriftZeroCellsA.C13_9.goal inv hit
      | exact Row314DriftZeroCellsA.C24_27.goal inv hit
      | exact Row314DriftZeroCellsA.C28_3.goal inv hit
      | exact Row314DriftZeroCellsB1.C35_17.goal inv hit
      | exact Row314DriftZeroCellsB1.C39_9.goal inv hit
      | exact Row314DriftZeroCellsB1.C46_19.goal inv hit
      | exact Row314DriftZeroCellsB1.C50_27.goal inv hit
      | exact Row314DriftZeroCellsB1.C57_25.goal inv hit
      | exact Row314DriftZeroCellsB2.C61_17.goal inv hit
      | exact Row314DriftZeroCellsB2.C68_11.goal inv hit
      | exact Row314DriftZeroCellsB2.C72_19.goal inv hit
      | exact Row314DriftZeroCellsB2.C79_1.goal inv hit
      | exact Row314DriftZeroCellsB2.C83_25.goal inv hit

/-- The Middle-footprint obligation with all 16 fused cells removed. -/
def CutAll (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, ¬FusedAll h → Tight Shield Row314MiddleFootprints.Kept h → h%32768≠20871 →
    ¬Row314CompSixCuts.Six h → ¬Paid (Row314MiddleFootprints.weight L) h → ¬Checked h →
    Goal (Row314MiddleFootprints.weight L) P h

theorem remaining_iff_cutAll {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314MiddleFootprints.Remaining L P ↔ CutAll L P := by
  constructor
  · intro rem h _ t s x p c
    exact rem h t s x p c
  · intro cut h t s x p c
    by_cases hit : FusedAll h
    · exact fusedAll_goal inv hit
    · exact cut h hit t s x p c

theorem open_steps_iff_cutAll {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ CutAll L ReachesOne := by
  have inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact (Row314MiddleFootprints.open_steps_iff_remaining big).trans (remaining_iff_cutAll inv L)

#print axioms fusedAll_goal
#print axioms remaining_iff_cutAll
#print axioms open_steps_iff_cutAll
end CollatzConjecture.Row314DriftZeroCutAll
