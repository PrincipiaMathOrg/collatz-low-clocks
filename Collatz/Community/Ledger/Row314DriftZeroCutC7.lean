import Collatz.Community.Ledger.Row314DriftZeroCutC6
import Collatz.Community.Ledger.Row314DriftZeroC7Cells1
import Collatz.Community.Ledger.Row314DriftZeroC7Cells2
import Collatz.Community.Ledger.Row314DriftZeroC7Cells3
import Collatz.Community.Ledger.Row314DriftZeroC7Cells4
import Collatz.Community.Ledger.Row314DriftZeroC7Cells5
import Collatz.Community.Ledger.Row314DriftZeroC7Cells6
import Collatz.Community.Ledger.Row314DriftZeroC7Cells7
import Collatz.Community.Ledger.Row314DriftZeroC7Cells8
import Collatz.Community.Ledger.Row314DriftZeroC7Cells9
import Collatz.Community.Ledger.Row314DriftZeroC7Cells10
import Collatz.Community.Ledger.Row314DriftZeroC7Cells11
import Collatz.Community.Ledger.Row314DriftZeroC7Cells12
import Collatz.Community.Ledger.Row314DriftZeroC7Cells13
import Collatz.Community.Ledger.Row314DriftZeroC7Cells14
import Collatz.Community.Ledger.Row314DriftZeroC7Cells15
import Collatz.Community.Ledger.Row314DriftZeroC7Cells16

/-! # Cutting the c=7 sibling drift-zero cells (m = L mod 11 in {7,8}) out of Remaining

64 cells `(L mod 352, w mod 128)` in `Row314DriftZeroC7Cells1..16`
(32 per m). Every caller self-meets at clock `L+12`, paid at every rank.
Extends `Row314DriftZeroCutC6.FusedAllC6` (16 clock-5 + 48 c=6 cells). -/

namespace CollatzConjecture.Row314DriftZeroCutC7
open Row314TariffBottom (parent Goal Tight)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314CommonRank (Paid)

/-- The union of the 64 c=7 fused cells, written on `h`. -/
def FusedC7 (h : ℕ) : Prop :=
  Row314DriftZeroC7Cells1.C18_51.Cell h ∨
  Row314DriftZeroC7Cells1.C29_121.Cell h ∨
  Row314DriftZeroC7Cells1.C40_11.Cell h ∨
  Row314DriftZeroC7Cells1.C51_1.Cell h ∨
  Row314DriftZeroC7Cells2.C62_35.Cell h ∨
  Row314DriftZeroC7Cells2.C73_73.Cell h ∨
  Row314DriftZeroC7Cells2.C84_123.Cell h ∨
  Row314DriftZeroC7Cells2.C95_81.Cell h ∨
  Row314DriftZeroC7Cells3.C106_19.Cell h ∨
  Row314DriftZeroC7Cells3.C117_25.Cell h ∨
  Row314DriftZeroC7Cells3.C128_107.Cell h ∨
  Row314DriftZeroC7Cells3.C139_33.Cell h ∨
  Row314DriftZeroC7Cells4.C150_3.Cell h ∨
  Row314DriftZeroC7Cells4.C161_105.Cell h ∨
  Row314DriftZeroC7Cells4.C172_91.Cell h ∨
  Row314DriftZeroC7Cells4.C183_113.Cell h ∨
  Row314DriftZeroC7Cells5.C194_115.Cell h ∨
  Row314DriftZeroC7Cells5.C205_57.Cell h ∨
  Row314DriftZeroC7Cells5.C216_75.Cell h ∨
  Row314DriftZeroC7Cells5.C227_65.Cell h ∨
  Row314DriftZeroC7Cells6.C238_99.Cell h ∨
  Row314DriftZeroC7Cells6.C249_9.Cell h ∨
  Row314DriftZeroC7Cells6.C260_59.Cell h ∨
  Row314DriftZeroC7Cells6.C271_17.Cell h ∨
  Row314DriftZeroC7Cells7.C282_83.Cell h ∨
  Row314DriftZeroC7Cells7.C293_89.Cell h ∨
  Row314DriftZeroC7Cells7.C304_43.Cell h ∨
  Row314DriftZeroC7Cells7.C315_97.Cell h ∨
  Row314DriftZeroC7Cells8.C326_67.Cell h ∨
  Row314DriftZeroC7Cells8.C337_41.Cell h ∨
  Row314DriftZeroC7Cells8.C348_27.Cell h ∨
  Row314DriftZeroC7Cells8.C359_49.Cell h ∨
  Row314DriftZeroC7Cells9.C19_3.Cell h ∨
  Row314DriftZeroC7Cells9.C30_105.Cell h ∨
  Row314DriftZeroC7Cells9.C41_91.Cell h ∨
  Row314DriftZeroC7Cells9.C52_113.Cell h ∨
  Row314DriftZeroC7Cells10.C63_115.Cell h ∨
  Row314DriftZeroC7Cells10.C74_57.Cell h ∨
  Row314DriftZeroC7Cells10.C85_75.Cell h ∨
  Row314DriftZeroC7Cells10.C96_65.Cell h ∨
  Row314DriftZeroC7Cells11.C107_99.Cell h ∨
  Row314DriftZeroC7Cells11.C118_9.Cell h ∨
  Row314DriftZeroC7Cells11.C129_59.Cell h ∨
  Row314DriftZeroC7Cells11.C140_17.Cell h ∨
  Row314DriftZeroC7Cells12.C151_83.Cell h ∨
  Row314DriftZeroC7Cells12.C162_89.Cell h ∨
  Row314DriftZeroC7Cells12.C173_43.Cell h ∨
  Row314DriftZeroC7Cells12.C184_97.Cell h ∨
  Row314DriftZeroC7Cells13.C195_67.Cell h ∨
  Row314DriftZeroC7Cells13.C206_41.Cell h ∨
  Row314DriftZeroC7Cells13.C217_27.Cell h ∨
  Row314DriftZeroC7Cells13.C228_49.Cell h ∨
  Row314DriftZeroC7Cells14.C239_51.Cell h ∨
  Row314DriftZeroC7Cells14.C250_121.Cell h ∨
  Row314DriftZeroC7Cells14.C261_11.Cell h ∨
  Row314DriftZeroC7Cells14.C272_1.Cell h ∨
  Row314DriftZeroC7Cells15.C283_35.Cell h ∨
  Row314DriftZeroC7Cells15.C294_73.Cell h ∨
  Row314DriftZeroC7Cells15.C305_123.Cell h ∨
  Row314DriftZeroC7Cells15.C316_81.Cell h ∨
  Row314DriftZeroC7Cells16.C327_19.Cell h ∨
  Row314DriftZeroC7Cells16.C338_25.Cell h ∨
  Row314DriftZeroC7Cells16.C349_107.Cell h ∨
  Row314DriftZeroC7Cells16.C360_33.Cell h

theorem fusedC7_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} {h : ℕ}
    (hit : FusedC7 h) : Goal W P h := by
  rcases hit with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  all_goals
    intro _
    first
      | exact Row314DriftZeroC7Cells1.C18_51.goal inv hit
      | exact Row314DriftZeroC7Cells1.C29_121.goal inv hit
      | exact Row314DriftZeroC7Cells1.C40_11.goal inv hit
      | exact Row314DriftZeroC7Cells1.C51_1.goal inv hit
      | exact Row314DriftZeroC7Cells2.C62_35.goal inv hit
      | exact Row314DriftZeroC7Cells2.C73_73.goal inv hit
      | exact Row314DriftZeroC7Cells2.C84_123.goal inv hit
      | exact Row314DriftZeroC7Cells2.C95_81.goal inv hit
      | exact Row314DriftZeroC7Cells3.C106_19.goal inv hit
      | exact Row314DriftZeroC7Cells3.C117_25.goal inv hit
      | exact Row314DriftZeroC7Cells3.C128_107.goal inv hit
      | exact Row314DriftZeroC7Cells3.C139_33.goal inv hit
      | exact Row314DriftZeroC7Cells4.C150_3.goal inv hit
      | exact Row314DriftZeroC7Cells4.C161_105.goal inv hit
      | exact Row314DriftZeroC7Cells4.C172_91.goal inv hit
      | exact Row314DriftZeroC7Cells4.C183_113.goal inv hit
      | exact Row314DriftZeroC7Cells5.C194_115.goal inv hit
      | exact Row314DriftZeroC7Cells5.C205_57.goal inv hit
      | exact Row314DriftZeroC7Cells5.C216_75.goal inv hit
      | exact Row314DriftZeroC7Cells5.C227_65.goal inv hit
      | exact Row314DriftZeroC7Cells6.C238_99.goal inv hit
      | exact Row314DriftZeroC7Cells6.C249_9.goal inv hit
      | exact Row314DriftZeroC7Cells6.C260_59.goal inv hit
      | exact Row314DriftZeroC7Cells6.C271_17.goal inv hit
      | exact Row314DriftZeroC7Cells7.C282_83.goal inv hit
      | exact Row314DriftZeroC7Cells7.C293_89.goal inv hit
      | exact Row314DriftZeroC7Cells7.C304_43.goal inv hit
      | exact Row314DriftZeroC7Cells7.C315_97.goal inv hit
      | exact Row314DriftZeroC7Cells8.C326_67.goal inv hit
      | exact Row314DriftZeroC7Cells8.C337_41.goal inv hit
      | exact Row314DriftZeroC7Cells8.C348_27.goal inv hit
      | exact Row314DriftZeroC7Cells8.C359_49.goal inv hit
      | exact Row314DriftZeroC7Cells9.C19_3.goal inv hit
      | exact Row314DriftZeroC7Cells9.C30_105.goal inv hit
      | exact Row314DriftZeroC7Cells9.C41_91.goal inv hit
      | exact Row314DriftZeroC7Cells9.C52_113.goal inv hit
      | exact Row314DriftZeroC7Cells10.C63_115.goal inv hit
      | exact Row314DriftZeroC7Cells10.C74_57.goal inv hit
      | exact Row314DriftZeroC7Cells10.C85_75.goal inv hit
      | exact Row314DriftZeroC7Cells10.C96_65.goal inv hit
      | exact Row314DriftZeroC7Cells11.C107_99.goal inv hit
      | exact Row314DriftZeroC7Cells11.C118_9.goal inv hit
      | exact Row314DriftZeroC7Cells11.C129_59.goal inv hit
      | exact Row314DriftZeroC7Cells11.C140_17.goal inv hit
      | exact Row314DriftZeroC7Cells12.C151_83.goal inv hit
      | exact Row314DriftZeroC7Cells12.C162_89.goal inv hit
      | exact Row314DriftZeroC7Cells12.C173_43.goal inv hit
      | exact Row314DriftZeroC7Cells12.C184_97.goal inv hit
      | exact Row314DriftZeroC7Cells13.C195_67.goal inv hit
      | exact Row314DriftZeroC7Cells13.C206_41.goal inv hit
      | exact Row314DriftZeroC7Cells13.C217_27.goal inv hit
      | exact Row314DriftZeroC7Cells13.C228_49.goal inv hit
      | exact Row314DriftZeroC7Cells14.C239_51.goal inv hit
      | exact Row314DriftZeroC7Cells14.C250_121.goal inv hit
      | exact Row314DriftZeroC7Cells14.C261_11.goal inv hit
      | exact Row314DriftZeroC7Cells14.C272_1.goal inv hit
      | exact Row314DriftZeroC7Cells15.C283_35.goal inv hit
      | exact Row314DriftZeroC7Cells15.C294_73.goal inv hit
      | exact Row314DriftZeroC7Cells15.C305_123.goal inv hit
      | exact Row314DriftZeroC7Cells15.C316_81.goal inv hit
      | exact Row314DriftZeroC7Cells16.C327_19.goal inv hit
      | exact Row314DriftZeroC7Cells16.C338_25.goal inv hit
      | exact Row314DriftZeroC7Cells16.C349_107.goal inv hit
      | exact Row314DriftZeroC7Cells16.C360_33.goal inv hit

/-- Clock-5 + c=6 fused cells together with the c=7 sibling cells. -/
def FusedAllC7 (h : ℕ) : Prop :=
  Row314DriftZeroCutC6.FusedAllC6 h ∨ FusedC7 h

theorem fusedAllC7_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} {h : ℕ}
    (hit : FusedAllC7 h) : Goal W P h := by
  rcases hit with hit | hit
  · exact Row314DriftZeroCutC6.fusedAllC6_goal inv hit
  · exact fusedC7_goal inv hit

/-- The Middle-footprint obligation with clock-5, c=6 and c=7 fused cells removed. -/
def CutC7 (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, ¬FusedAllC7 h → Tight Shield Row314MiddleFootprints.Kept h → h%32768≠20871 →
    ¬Row314CompSixCuts.Six h → ¬Paid (Row314MiddleFootprints.weight L) h → ¬Checked h →
    Goal (Row314MiddleFootprints.weight L) P h

theorem remaining_iff_cutC7 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314MiddleFootprints.Remaining L P ↔ CutC7 L P := by
  constructor
  · intro rem h _ t s x p c
    exact rem h t s x p c
  · intro cut h t s x p c
    by_cases hit : FusedAllC7 h
    · exact fusedAllC7_goal inv hit
    · exact cut h hit t s x p c

theorem open_steps_iff_cutC7 {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ CutC7 L ReachesOne := by
  have inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact (Row314MiddleFootprints.open_steps_iff_remaining big).trans (remaining_iff_cutC7 inv L)

#print axioms fusedC7_goal
#print axioms remaining_iff_cutC7
#print axioms open_steps_iff_cutC7
end CollatzConjecture.Row314DriftZeroCutC7
