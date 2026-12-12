import Collatz.Community.Ledger.Row314DriftZeroCutAll
import Collatz.Community.Ledger.Row314DriftZeroC6Cells1
import Collatz.Community.Ledger.Row314DriftZeroC6Cells2
import Collatz.Community.Ledger.Row314DriftZeroC6Cells3
import Collatz.Community.Ledger.Row314DriftZeroC6Cells4
import Collatz.Community.Ledger.Row314DriftZeroC6Cells5
import Collatz.Community.Ledger.Row314DriftZeroC6Cells6
import Collatz.Community.Ledger.Row314DriftZeroC6Cells7
import Collatz.Community.Ledger.Row314DriftZeroC6Cells8
import Collatz.Community.Ledger.Row314DriftZeroC6Cells9
import Collatz.Community.Ledger.Row314DriftZeroC6Cells10
import Collatz.Community.Ledger.Row314DriftZeroC6Cells11
import Collatz.Community.Ledger.Row314DriftZeroC6Cells12

/-! # Cutting the c=6 sibling drift-zero cells (m = L mod 11 in {0,3,4}) out of Remaining

48 cells `(L mod 176, w mod 64)` in `Row314DriftZeroC6Cells1..12`
(16 per m; the part's "32 cells per m" counts the two `w mod 128` lifts of each
`w mod 64` class). Every caller self-meets at clock `L+11`, paid at every rank.
Extends `Row314DriftZeroCutAll.FusedAll` (16 clock-5 cells). -/

namespace CollatzConjecture.Row314DriftZeroCutC6
open Row314TariffBottom (parent Goal Tight)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314CommonRank (Paid)

/-- The union of the 48 c=6 fused cells, written on `h`. -/
def FusedC6 (h : ℕ) : Prop :=
  Row314DriftZeroC6Cells1.C22_29.Cell h ∨
  Row314DriftZeroC6Cells1.C33_55.Cell h ∨
  Row314DriftZeroC6Cells1.C44_5.Cell h ∨
  Row314DriftZeroC6Cells1.C55_47.Cell h ∨
  Row314DriftZeroC6Cells2.C66_45.Cell h ∨
  Row314DriftZeroC6Cells2.C77_39.Cell h ∨
  Row314DriftZeroC6Cells2.C88_21.Cell h ∨
  Row314DriftZeroC6Cells2.C99_31.Cell h ∨
  Row314DriftZeroC6Cells3.C110_61.Cell h ∨
  Row314DriftZeroC6Cells3.C121_23.Cell h ∨
  Row314DriftZeroC6Cells3.C132_37.Cell h ∨
  Row314DriftZeroC6Cells3.C143_15.Cell h ∨
  Row314DriftZeroC6Cells4.C154_13.Cell h ∨
  Row314DriftZeroC6Cells4.C165_7.Cell h ∨
  Row314DriftZeroC6Cells4.C176_53.Cell h ∨
  Row314DriftZeroC6Cells4.C187_63.Cell h ∨
  Row314DriftZeroC6Cells5.C14_31.Cell h ∨
  Row314DriftZeroC6Cells5.C25_61.Cell h ∨
  Row314DriftZeroC6Cells5.C36_23.Cell h ∨
  Row314DriftZeroC6Cells5.C47_37.Cell h ∨
  Row314DriftZeroC6Cells6.C58_15.Cell h ∨
  Row314DriftZeroC6Cells6.C69_13.Cell h ∨
  Row314DriftZeroC6Cells6.C80_7.Cell h ∨
  Row314DriftZeroC6Cells6.C91_53.Cell h ∨
  Row314DriftZeroC6Cells7.C102_63.Cell h ∨
  Row314DriftZeroC6Cells7.C113_29.Cell h ∨
  Row314DriftZeroC6Cells7.C124_55.Cell h ∨
  Row314DriftZeroC6Cells7.C135_5.Cell h ∨
  Row314DriftZeroC6Cells8.C146_47.Cell h ∨
  Row314DriftZeroC6Cells8.C157_45.Cell h ∨
  Row314DriftZeroC6Cells8.C168_39.Cell h ∨
  Row314DriftZeroC6Cells8.C179_21.Cell h ∨
  Row314DriftZeroC6Cells9.C15_45.Cell h ∨
  Row314DriftZeroC6Cells9.C26_39.Cell h ∨
  Row314DriftZeroC6Cells9.C37_21.Cell h ∨
  Row314DriftZeroC6Cells9.C48_31.Cell h ∨
  Row314DriftZeroC6Cells10.C59_61.Cell h ∨
  Row314DriftZeroC6Cells10.C70_23.Cell h ∨
  Row314DriftZeroC6Cells10.C81_37.Cell h ∨
  Row314DriftZeroC6Cells10.C92_15.Cell h ∨
  Row314DriftZeroC6Cells11.C103_13.Cell h ∨
  Row314DriftZeroC6Cells11.C114_7.Cell h ∨
  Row314DriftZeroC6Cells11.C125_53.Cell h ∨
  Row314DriftZeroC6Cells11.C136_63.Cell h ∨
  Row314DriftZeroC6Cells12.C147_29.Cell h ∨
  Row314DriftZeroC6Cells12.C158_55.Cell h ∨
  Row314DriftZeroC6Cells12.C169_5.Cell h ∨
  Row314DriftZeroC6Cells12.C180_47.Cell h

theorem fusedC6_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} {h : ℕ}
    (hit : FusedC6 h) : Goal W P h := by
  rcases hit with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  all_goals
    intro _
    first
      | exact Row314DriftZeroC6Cells1.C22_29.goal inv hit
      | exact Row314DriftZeroC6Cells1.C33_55.goal inv hit
      | exact Row314DriftZeroC6Cells1.C44_5.goal inv hit
      | exact Row314DriftZeroC6Cells1.C55_47.goal inv hit
      | exact Row314DriftZeroC6Cells2.C66_45.goal inv hit
      | exact Row314DriftZeroC6Cells2.C77_39.goal inv hit
      | exact Row314DriftZeroC6Cells2.C88_21.goal inv hit
      | exact Row314DriftZeroC6Cells2.C99_31.goal inv hit
      | exact Row314DriftZeroC6Cells3.C110_61.goal inv hit
      | exact Row314DriftZeroC6Cells3.C121_23.goal inv hit
      | exact Row314DriftZeroC6Cells3.C132_37.goal inv hit
      | exact Row314DriftZeroC6Cells3.C143_15.goal inv hit
      | exact Row314DriftZeroC6Cells4.C154_13.goal inv hit
      | exact Row314DriftZeroC6Cells4.C165_7.goal inv hit
      | exact Row314DriftZeroC6Cells4.C176_53.goal inv hit
      | exact Row314DriftZeroC6Cells4.C187_63.goal inv hit
      | exact Row314DriftZeroC6Cells5.C14_31.goal inv hit
      | exact Row314DriftZeroC6Cells5.C25_61.goal inv hit
      | exact Row314DriftZeroC6Cells5.C36_23.goal inv hit
      | exact Row314DriftZeroC6Cells5.C47_37.goal inv hit
      | exact Row314DriftZeroC6Cells6.C58_15.goal inv hit
      | exact Row314DriftZeroC6Cells6.C69_13.goal inv hit
      | exact Row314DriftZeroC6Cells6.C80_7.goal inv hit
      | exact Row314DriftZeroC6Cells6.C91_53.goal inv hit
      | exact Row314DriftZeroC6Cells7.C102_63.goal inv hit
      | exact Row314DriftZeroC6Cells7.C113_29.goal inv hit
      | exact Row314DriftZeroC6Cells7.C124_55.goal inv hit
      | exact Row314DriftZeroC6Cells7.C135_5.goal inv hit
      | exact Row314DriftZeroC6Cells8.C146_47.goal inv hit
      | exact Row314DriftZeroC6Cells8.C157_45.goal inv hit
      | exact Row314DriftZeroC6Cells8.C168_39.goal inv hit
      | exact Row314DriftZeroC6Cells8.C179_21.goal inv hit
      | exact Row314DriftZeroC6Cells9.C15_45.goal inv hit
      | exact Row314DriftZeroC6Cells9.C26_39.goal inv hit
      | exact Row314DriftZeroC6Cells9.C37_21.goal inv hit
      | exact Row314DriftZeroC6Cells9.C48_31.goal inv hit
      | exact Row314DriftZeroC6Cells10.C59_61.goal inv hit
      | exact Row314DriftZeroC6Cells10.C70_23.goal inv hit
      | exact Row314DriftZeroC6Cells10.C81_37.goal inv hit
      | exact Row314DriftZeroC6Cells10.C92_15.goal inv hit
      | exact Row314DriftZeroC6Cells11.C103_13.goal inv hit
      | exact Row314DriftZeroC6Cells11.C114_7.goal inv hit
      | exact Row314DriftZeroC6Cells11.C125_53.goal inv hit
      | exact Row314DriftZeroC6Cells11.C136_63.goal inv hit
      | exact Row314DriftZeroC6Cells12.C147_29.goal inv hit
      | exact Row314DriftZeroC6Cells12.C158_55.goal inv hit
      | exact Row314DriftZeroC6Cells12.C169_5.goal inv hit
      | exact Row314DriftZeroC6Cells12.C180_47.goal inv hit

/-- Clock-5 fused cells together with the c=6 sibling cells. -/
def FusedAllC6 (h : ℕ) : Prop :=
  Row314DriftZeroCutAll.FusedAll h ∨ FusedC6 h

theorem fusedAllC6_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} {h : ℕ}
    (hit : FusedAllC6 h) : Goal W P h := by
  rcases hit with hit | hit
  · exact Row314DriftZeroCutAll.fusedAll_goal inv hit
  · exact fusedC6_goal inv hit

/-- The Middle-footprint obligation with clock-5 and c=6 fused cells removed. -/
def CutC6 (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, ¬FusedAllC6 h → Tight Shield Row314MiddleFootprints.Kept h → h%32768≠20871 →
    ¬Row314CompSixCuts.Six h → ¬Paid (Row314MiddleFootprints.weight L) h → ¬Checked h →
    Goal (Row314MiddleFootprints.weight L) P h

theorem remaining_iff_cutC6 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314MiddleFootprints.Remaining L P ↔ CutC6 L P := by
  constructor
  · intro rem h _ t s x p c
    exact rem h t s x p c
  · intro cut h t s x p c
    by_cases hit : FusedAllC6 h
    · exact fusedAllC6_goal inv hit
    · exact cut h hit t s x p c

theorem open_steps_iff_cutC6 {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ CutC6 L ReachesOne := by
  have inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact (Row314MiddleFootprints.open_steps_iff_remaining big).trans (remaining_iff_cutC6 inv L)

#print axioms fusedC6_goal
#print axioms remaining_iff_cutC6
#print axioms open_steps_iff_cutC6
end CollatzConjecture.Row314DriftZeroCutC6
