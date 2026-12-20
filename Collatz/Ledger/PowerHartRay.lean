import Collatz.Ledger.PowerHartSum
import Collatz.Ledger.PowerRayOneWay

/-!
# Any single power ray suffices

This is a specialization of the affine criterion of Matthew Hart.
The accelerated step on odd ternary units and the bounded-merger
argument suffice here. No external estimate is a hypothesis.
-/
namespace CollatzConjecture.PowerHart
open PowerPairTransfer (Inv)
open PowerRayUniversal (Period Ray Every Changes)
open PowerRayDirected (A Up)
open PowerRayOneWay (Down)
open PowerBoundaryQuartet (line changeAt)
open PowerBoundaryVariation (D)
open PowerBoundaryMeans (Small mass)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
noncomputable section
set_option maxRecDepth 56000
set_option maxHeartbeats 18000000

variable {P : ℕ → Prop} {q s k : ℕ}

def firstArm : Arm := ⟨1,1,by decide,by decide⟩
def nextArm : Arm := ⟨1,4,by decide,by decide⟩

theorem adjacent (P : ℕ → Prop) : loss P firstArm nextArm=changeAt P := by
  funext n
  simp only [loss,firstArm,nextArm,Arm.val,pow_one,changeAt,line]
  rw [show 3*n+1=1+3*n by omega,show 3*n+4=1+3*(n+1) by omega]

theorem summable_line (inv : Inv P) (p : 0<q) (fast : Rule P q) : Small (D P) := by
  have g:=(sum inv p fast firstArm nextArm).comp_injective
    (show Function.Injective (fun n : ℕ => 2*n) by intro i j e;dsimp at e;omega)
  have e : mass (D P)=frac P firstArm nextArm ∘ (fun n : ℕ => 2*n) := by
    funext n
    simp only [mass,D,Function.comp_apply,frac,adjacent,pow_mul]
    norm_num
  change Summable (mass (D P))
  rw [e]
  exact g

theorem from_rule (p : 0<q) (fast : Rule ReachesOne q) :
    NoNontrivialCycle ∧ NoDivergentOrbit :=
  open_steps_of_collatz (PowerBoundaryBasin.basin (summable_line invariant p fast))

theorem from_period (h : Period ReachesOne s) : NoNontrivialCycle ∧ NoDivergentOrbit :=
  from_rule (q:=s+1) (by omega) (extra invariant h (by omega))

theorem every : Every :=
  PowerRayUniversal.all_levels_iff.mpr (fun ⟨_,h⟩=>from_period h)

theorem ray_iff (k : ℕ) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Ray ReachesOne k := by
  refine ⟨?_,every k⟩
  rintro ⟨a,b⟩ n
  have all:=collatz_of_open_steps a b
  have p : 0 < PowerRayUniversal.buyer k n := by unfold PowerRayUniversal.buyer;omega
  exact iff_of_true (all _ p) (all _ (by omega))

theorem changes (bad : ¬ (NoNontrivialCycle ∧ NoDivergentOrbit)) : Changes ReachesOne :=
  PowerRayUniversal.obstruction_iff.mp every bad

theorem up (h : Up ReachesOne s) : NoNontrivialCycle ∧ NoDivergentOrbit := by
  obtain ⟨i,a⟩:=(PowerRayOneWay.iff_up invariant).mpr ⟨s,h⟩
  exact from_period a

theorem down (h : Down ReachesOne s) : NoNontrivialCycle ∧ NoDivergentOrbit := by
  obtain ⟨i,a⟩:=(PowerRayOneWay.iff_down invariant).mpr ⟨s,h⟩
  exact from_period a

theorem later (s d n : ℕ) : A P s (3^d*n) ↔ A P (s+d) n := by
  unfold A
  rw [pow_add,Nat.mul_assoc]

theorem tail_size (B n : ℕ) (p : 0<n) : B ≤ 3^B*n := by
  have a : B < 2^B := Nat.lt_two_pow_self
  have b : 2^B ≤ 3^B := Nat.pow_le_pow_left (by decide) _
  exact (a.le.trans b).trans (Nat.le_mul_of_pos_right _ p)

theorem up_tail (B : ℕ) (h : ∀ n≥B, A ReachesOne s n → A ReachesOne (s+1) n) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply up (s:=s+B)
  intro n
  by_cases z : n=0
  · simp [A,z]
  have g:=h _ (tail_size B n (by omega))
  rwa [later,later,show s+1+B=s+B+1 by omega] at g

theorem down_tail (B : ℕ) (h : ∀ n≥B, A ReachesOne (s+1) n → A ReachesOne s n) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply down (s:=s+B)
  intro n
  by_cases z : n=0
  · simp [A,z]
  have g:=h _ (tail_size B n (by omega))
  rwa [later,later,show s+1+B=s+B+1 by omega] at g

theorem both (bad : ¬ (NoNontrivialCycle ∧ NoDivergentOrbit)) (s B : ℕ) :
    (∃ n≥B, A ReachesOne s n ∧ ¬ A ReachesOne (s+1) n) ∧
    (∃ n≥B, ¬ A ReachesOne s n ∧ A ReachesOne (s+1) n) := by
  constructor
  · by_contra! h
    exact bad (up_tail (s:=s) B h)
  by_contra h
  exact bad (down_tail (s:=s) B fun n l a => Classical.byContradiction fun b =>
    h ⟨n,l,b,a⟩)

#print axioms summable_line
#print axioms from_rule
#print axioms from_period
#print axioms every
#print axioms ray_iff
#print axioms changes
#print axioms up_tail
#print axioms down_tail
#print axioms both
end
end CollatzConjecture.PowerHart
