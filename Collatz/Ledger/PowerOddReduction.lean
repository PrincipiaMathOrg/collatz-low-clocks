import Collatz.Ledger.PowerCycleOdd
import Collatz.Ledger.PowerOddTower
import Collatz.Ledger.PowerCycleReduction

/-!
# The odd arm alone on the current three-profile rank

At each physical buyer initiate an inner induction on t using only
the actual odd calls at that buyer. The tower version gives the
address of a required comparison at the last unclosed residue.
-/
namespace CollatzConjecture.PowerOddReduction
open Row314CommonRank (Below)
open Row314CriticalTransfer (Active)
open PowerCycleOdd (Source One Step)
open PowerCycleSources (buyer)
open PowerCycleLine (Near Far)
open PowerRayState (Stage)
open PowerPairTransfer (Inv)
open PowerOddTower (Ticket Last)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 80000000
set_option maxRecDepth 95000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {j t w : ℕ}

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
  exact PowerCycleOdd.solve invariant (each n demand below)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    At PowerSixteenthRank.stage ReachesOne :=
  at_stage _ (fun _ a => PowerSixteenthRank.residue a)

theorem line_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ∀ t, 0<t → One ReachesOne t := by
  constructor
  · intro ok t _
    have c:=collatz_of_open_steps ok.1 ok.2
    exact iff_of_true (c _ (by omega)) (c _ (by omega))
  intro h
  apply open_steps_iff.mpr
  intro j _ _ t hit _
  exact h _ (PowerCycleOdd.bounds hit).1

theorem odd_only_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ t, 0<t → Near ReachesOne (1+2*t) := by
  rw [line_iff]
  exact forall_congr' fun t => imp_congr_right fun _ => (PowerCycleOdd.odd invariant t).symm

def Tail (j w : ℕ) := ∃ t, Source j t ∧ Ticket t w

theorem tail_failure (inv : Inv P) (miss : ¬Far P j) : ∃ w, Tail j w ∧ ¬Last P w := by
  obtain ⟨t,a,e⟩:=PowerCycleOdd.failure inv miss
  obtain ⟨w,ticket,bad⟩:=PowerOddTower.failure (t:=t) inv e
  exact ⟨w,⟨t,a,ticket⟩,bad⟩

def Terminal (S : Stage) (P : ℕ → Prop) :=
  ∀ j, S.demand (buyer j) → Below S.level.cost P (buyer j) →
    ∀ w, Tail j w → Last P w

theorem terminal_iff (S : Stage) (onrow : ∀ ⦃d⦄, Active S.level.cost d → d%9216=7570) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Terminal S ReachesOne := by
  constructor
  · intro ok j _ _ w h
    obtain ⟨t,_,p⟩:=h
    have pos:=(PowerOddTower.residue p).2
    have c:=collatz_of_open_steps ok.1 ok.2
    exact iff_of_true (c _ pos) (c _ (by omega))
  intro each
  apply (at_stage S onrow).mpr
  intro j a b t source _
  by_contra bad
  obtain ⟨w,p,h⟩:=PowerOddTower.failure (t:=t) invariant bad
  exact h (each j a b w ⟨t,source,p⟩)

theorem simple_tower_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ t w, 0<t → Ticket t w → Last ReachesOne w := by
  constructor
  · intro ok t w pos p
    exact (PowerOddTower.at_ticket invariant p).mp (line_iff.mp ok t pos)
  intro h
  apply line_iff.mpr
  intro t pos
  by_contra m
  obtain ⟨w,p,b⟩:=PowerOddTower.failure (t:=t) invariant m
  exact b (h t w pos p)

#print axioms at_stage
#print axioms open_steps_iff
#print axioms line_iff
#print axioms odd_only_iff
#print axioms tail_failure
#print axioms terminal_iff
#print axioms simple_tower_iff
end CollatzConjecture.PowerOddReduction
