import Collatz.Ledger.PowerHeightNineTable
import Collatz.Ledger.PowerHeightSlice

/-!
# Multiplication by nine on one odd progression

The direct slice is solved by the new walks. Both their actual addresses
and the physical buyer of the original reduction are retained.
The factor 2^73 is a size bound only. Smaller rank is used solely in
the proof discharging pairs that enter the available interval.
-/
namespace CollatzConjecture.PowerHeightNine
open PowerHeightNineTable (unit Nine Source)
open PowerHeightBand (Hit Live index)
open PowerHeightSlice (buyer)
open PowerThirtySecondRank (Demand rank)
open PowerPairTransfer (Inv)
open Row314CommonRank (Below)
open Row314PositiveFloor (line)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 148000000
set_option maxRecDepth 105000
set_option exponentiation.threshold 12000

variable {n k t B : ℕ} {P : ℕ → Prop}

def Close (B t : ℕ) := Hit B (unit t) ∧ Hit B (9*unit t)

def Call (n t : ℕ) :=
  ∃ k, Live (buyer n) (PowerHeightSliceTable.Source n) (2*k) ∧ Source k t

def Required (t : ℕ) :=
  ∃ n, Demand (buyer n) ∧ Call n t ∧ ¬Close (buyer n) t

def At (P : ℕ → Prop) :=
  ∀ n, Demand (buyer n) → Below rank P (buyer n) →
    ∀ t, Call n t → ¬Close (buyer n) t → Nine P t

theorem bounds (h : Call n t) :
    0 < t ∧ 991 < unit t ∧ unit t%1458=991 ∧ unit t < 2^73*buyer n := by
  obtain ⟨j,a,b⟩:=h
  have p:=PowerHeightSlice.bounds a.1
  have z:=PowerHeightNineTable.bounds b
  have e:=b.2.1
  unfold index at p
  unfold unit at *
  omega

theorem paid (inv : Inv P) (a : Demand B) (low : Below rank P B) (h : Close B t) :
    Nine P t := by
  obtain ⟨⟨i,x,e,p,b⟩,⟨j,y,f,r,c⟩⟩:=h
  have l:=line inv i (unit t)
  have q:=line inv j (9*unit t)
  rw [e] at l
  rw [f] at q
  have room : 2^4700*max x y ≤ B := by
    rcases le_total x y with xy|yx
    · rwa [max_eq_right xy]
    rwa [max_eq_left yx]
  have agree:=PowerHeightFloor.compare inv a low room p (le_max_left ..) r (le_max_right ..)
  exact l.trans (agree.trans q.symm)

theorem solve (inv : Inv P) (a : Demand (buyer n)) (low : Below rank P (buyer n))
    (ok : ∀ t, Call n t → ¬Close (buyer n) t → Nine P t) :
    PowerHeightBand.Remaining (buyer n) (PowerHeightSliceTable.Source n) P := by
  intro j h _
  have v:=PowerHeightSlice.bounds h.1
  obtain ⟨k,rfl⟩ : ∃ k,j=2*k := ⟨j/2,by unfold index at v;omega⟩
  rw [show index (2*k)=2+16*k by unfold index;omega, PowerHeightSliceTable.normalize inv]
  apply PowerHeightNineTable.solve inv
  intro t s
  by_cases c : Close (buyer n) t
  · exact paid inv a low c
  exact ok t ⟨k,h,s⟩ c

theorem all_of_open (ok : NoNontrivialCycle ∧ NoDivergentOrbit) (t : ℕ) :
    Nine ReachesOne t := by
  have c:=collatz_of_open_steps ok.1 ok.2
  unfold Nine unit
  exact iff_of_true (c _ (by omega)) (c _ (by omega))

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ At ReachesOne := by
  constructor
  · exact fun ok _ _ _ _ _ _ => all_of_open ok _
  intro ok
  exact PowerHeightSlice.open_steps_iff.mpr fun n a b => solve invariant a b (ok n a b)

theorem required_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ t, Required t → Nine ReachesOne t := by
  constructor
  · exact fun ok t _ => all_of_open ok t
  intro ok
  exact open_steps_iff.mpr fun n a _ t h e => ok t ⟨n,a,h,e⟩

theorem pure_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ t, 0 < t → (ReachesOne (991+1458*t) ↔ ReachesOne (9*(991+1458*t))) := by
  constructor
  · exact fun ok t _ => all_of_open ok t
  intro ok
  apply required_iff.mpr
  rintro t ⟨n,_,h,_⟩
  exact ok t (bounds h).1

theorem residue_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ x, 991 < x → x%1458=991 → (ReachesOne x ↔ ReachesOne (9*x)) := by
  constructor
  · intro ok x a _
    have c:=collatz_of_open_steps ok.1 ok.2
    exact iff_of_true (c _ (by omega)) (c _ (by omega))
  intro ok
  exact pure_iff.mpr fun t p => ok _ (by omega) (by omega)

#print axioms bounds
#print axioms paid
#print axioms solve
#print axioms all_of_open
#print axioms open_steps_iff
#print axioms required_iff
#print axioms pure_iff
#print axioms residue_iff
end CollatzConjecture.PowerHeightNine
