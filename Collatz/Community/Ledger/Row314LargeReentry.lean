-- Community port of Collatz/Ledger/Row314LargeReentry.lean (core file by anton): only `Collatz.Ledger` imports switched to their Community copies.
import Collatz.Community.Ledger.Row314PrepaidFrontier

namespace CollatzConjecture.Row314LargeReentry

open Row314BatchRetainedShield (K stock)
open Row314BatchShieldCrossed (cost)
open Row314PrepaidFrontier (buyer old rank)
open Row314BatchRationalReturns (Returns)
open ThreeHeightSixGateCertificates (Form value)
open ThreeLowPairRank (Q)
open ThreeRow224Closed (scale)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314TwoFamilyIndependentPointed (fee Keep)
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private floor_old from Collatz.Community.Ledger.ThreeRow224Price
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private stopped from Collatz.Community.Ledger.Row314Ray12UnitReentry
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank

set_option maxRecDepth 30000

abbrev helper (t : ℕ) := 55060629584288395186+31128880624384868352*t
private def form : Form := ⟨55060629584288395186,31128880624384868352⟩

/-- The two orbit comparisons hold for every parameter on the original
    physical ray. The larger helper needs 33 more steps on either arm. -/
theorem clocks (t : ℕ) :
    shortcutStep^[27] (buyer t)=shortcutStep^[60] (helper t) ∧
    shortcutStep^[27] (9*buyer t-1)=shortcutStep^[60] (9*helper t-1) := by
  have left := stopped (f:=Row314Ray12UnitReentry.source) (lo:=Row314Ray12UnitReentry.lowerStop)
    (hi:=Row314Ray12UnitReentry.upperStop) (k:=27) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) t
  have right := stopped (f:=form) (lo:=Row314Ray12UnitReentry.lowerStop)
    (hi:=Row314Ray12UnitReentry.upperStop) (k:=60) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) t
  exact ⟨left.1.trans right.1.symm,left.2.trans right.2.symm⟩

theorem transfer (t : ℕ) {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) :
    Q P (buyer t) ↔ Q P (helper t) := by
  obtain ⟨lo,hi⟩ := clocks t
  exact iff_congr (meet_labels inv ⟨27,60,lo⟩) (meet_labels inv ⟨27,60,hi⟩)

theorem size (t : ℕ) :
    0<helper t ∧ helper t%9=1 ∧ helper t%576=370 ∧
      27*helper t=2^33*buyer t+775771621318 ∧
      318145725*buyer t<helper t ∧ helper t<318145726*buyer t := by
  unfold helper buyer
  omega

/-- Discounted and retained cases both charge at least the physical value
    everywhere on row 314, including each of its odd-index phases. -/
theorem physical (extra : ℕ → Prop) {x : ℕ} (row : x%288=82) : x≤cost extra x := by
  classical
  by_cases discount : Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra x
  · exact (show cost extra x=x from Row314CostlyTerminalLift.at_discount discount).ge
  have retained : cost extra x=K*stock x := Row314CostlyTerminalLift.at_retained discount
  have bound : x ≤ stock x := by
    by_cases live : ThreeRow224Price.Live x
    · have p : stock x=fee x*x := ThreeRow314Price.at_open314 live row
      rw [p]
      exact Nat.le_mul_of_pos_left _ (positive x)
    · have bot : TriplingNineStackedThree.Bottom x := Or.inr (Or.inr row)
      have raw := floor_old bot
      let m := Row314TariffBottom.ceiling Row314FootRank.high
      have p : stock x=m*(scale^4*ThreeRow303Closed.weight x) := by
        change ThreeRow314Price.weight scale _ m x=_
        rw [ThreeRow314Price.at_protected (fun yes => live yes.1)]
        simp only [Row224FourHeights.weight,ThreeRow224Price.W,ite_eq_right live]
      rw [p]
      exact (raw.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < scale^4))).trans
        (Nat.le_mul_of_pos_left _ (by decide +kernel : 0 < m))
  rw [retained]
  exact bound.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem rank_floor (t : ℕ) : helper t≤rank (helper t) := by
  apply Row314PrepaidRank.physical
  exact physical Extra (by unfold helper; omega)

/-- Both ordinary positive numerator pairs are on the two-cycle at clock 198. -/
theorem centers :
    Returns 1 (buyer 0 : ℤ) 198 2 1 ∧ Returns 1 (9*(buyer 0 : ℤ)-1) 198 2 1 ∧
    Returns 1 (helper 0 : ℤ) 198 2 1 ∧ Returns 1 (9*(helper 0 : ℤ)-1) 198 2 1 := by
  decide +kernel

#print axioms clocks
#print axioms transfer
#print axioms size
#print axioms physical
#print axioms rank_floor
#print axioms centers
end CollatzConjecture.Row314LargeReentry
