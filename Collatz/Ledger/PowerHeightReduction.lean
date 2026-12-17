import Collatz.Ledger.PowerOneHeight
import Collatz.Ledger.PowerOddReduction
import Collatz.Ledger.PowerThirtySecondRank

/-!
# Only the first tower height on the 26 modulo 64 rank

The exact version retains the old demand and all lower purchases of
the physical buyer. Each comparison selected at this buyer lies at
an odd cycle index congruent to seven modulo eight.
-/
namespace CollatzConjecture.PowerHeightReduction
open Row314CommonRank (Below)
open Row314CriticalTransfer (Active)
open PowerCycleSources (buyer)
open PowerCycleLine (Near)
open PowerOneHeight (Source Step Before After)
open PowerRayState (Stage)
open PowerPairTransfer (Inv)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 86000000
set_option maxRecDepth 95000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {j q : ℕ}

theorem height_one (inv : Inv P) (q : ℕ) : Near P (7+8*q) ↔ After P q := by
  have h:=PowerOddTower.at_ticket inv (PowerOddTower.height_one q)
  rw [show 7+8*q=1+2*(3+4*q) by omega,PowerCycleOdd.odd inv]
  unfold PowerOddTower.Last at h
  rw [show 9*(638+729*q)+2=5744+6561*q by omega] at h
  exact h

theorem within (inv : Inv P) (miss : ¬Before P j) :
    ∃ q, Source j q ∧ 7+8*q<7672*buyer j ∧ ¬Near P (7+8*q) := by
  obtain ⟨t,hit,m⟩:=PowerOneHeight.failure inv miss
  exact ⟨t,hit,(PowerOneHeight.bounds hit).2,fun a => m ((height_one inv t).mp a)⟩

def At (S : Stage) (P : ℕ → Prop) :=
  ∀ j, S.demand (buyer j) → Below S.level.cost P (buyer j) → Step P j

theorem at_stage (S : Stage) (onrow : ∀ ⦃d⦄, Active S.level.cost d → d%9216=7570) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ At S ReachesOne := by
  constructor
  · intro ok j _ _ t _ _
    have c:=collatz_of_open_steps ok.1 ok.2
    exact iff_of_true (c _ (by omega)) (c _ (by omega))
  intro each
  apply S.open_steps_iff.mpr
  intro d demand below
  have row:=onrow (S.exact_demand.mpr demand)
  obtain ⟨n,rfl⟩ : ∃ n,d=buyer n := ⟨d/9216,by unfold buyer;omega⟩
  apply (PowerSixteenthRank.normalize invariant n).mpr
  exact PowerOneHeight.solve invariant (each n demand below)

theorem original_row {d : ℕ} (a : Active PowerThirtySecondRank.rank d) : d%9216=7570 := by
  have z:=PowerThirtySecondRank.residue a
  omega

theorem even_index (h : PowerThirtySecondRank.Demand (buyer j)) : j%2=0 := by
  have v:=PowerThirtySecondRank.residue (PowerThirtySecondRank.exact_demand.mpr h)
  unfold buyer at v
  omega

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    At PowerThirtySecondRank.stage ReachesOne := at_stage _ (fun _ a => original_row a)

def Required (q : ℕ) :=
  ∃ j, j%2=0 ∧ PowerThirtySecondRank.Demand (buyer j) ∧ Source j q

theorem required_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ q, Required q → After ReachesOne q := by
  constructor
  · intro ok t _
    have c:=collatz_of_open_steps ok.1 ok.2
    exact iff_of_true (c _ (by omega)) (c _ (by omega))
  intro h
  apply open_steps_iff.mpr
  intro j a _ t s _
  exact h _ ⟨j,even_index a,a,s⟩

theorem line_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ∀ q, 0<q → After ReachesOne q := by
  constructor
  · intro ok t _
    have c:=collatz_of_open_steps ok.1 ok.2
    exact iff_of_true (c _ (by omega)) (c _ (by omega))
  intro h
  apply required_iff.mpr
  rintro t ⟨j,_,_,s⟩
  exact h _ s.2.1

theorem seventh_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ q, 0<q → Near ReachesOne (7+8*q) := by
  rw [line_iff]
  exact forall_congr' fun t => imp_congr_right fun _ => (height_one invariant t).symm

#print axioms height_one
#print axioms within
#print axioms at_stage
#print axioms original_row
#print axioms even_index
#print axioms open_steps_iff
#print axioms required_iff
#print axioms line_iff
#print axioms seventh_iff
end CollatzConjecture.PowerHeightReduction
