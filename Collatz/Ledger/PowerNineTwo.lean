import Collatz.Ledger.PowerHeightUnit
import Collatz.Ledger.PowerNineLevel
import Collatz.Ledger.PowerHeightNineDirected

/-!
# One implication outside both long first-step runs

The original buyer is retained through two successive directed walks.
A high call only uses low calls at strictly lower auxiliary weight.
Their own availability and paid-interval tests still refer to the original buyer.
-/
namespace CollatzConjecture.PowerNineTwo
open PowerHeightNineTable (unit Nine)
open PowerHeightNine (Close)
open PowerHeightNineDirected (Reach)
open PowerNineGuard (Low)
open PowerNineFlow (Up Down)
open PowerNineLevel (Bill depth fee weight)
open PowerHeightSlice (buyer)
open PowerThirtySecondRank (Demand rank)
open Row314CommonRank (Below)
open PowerPairTransfer (Inv)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 119000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 12000

variable {P : ℕ → Prop} {j n t : ℕ}

def Received (n t : ℕ) :=
  Low depth t ∧ (Reach n t ∨ ∃ j, Reach n j ∧ ¬Close (buyer n) j ∧ ¬Low depth j ∧ Bill j t)

def Needed (t : ℕ) := ∃ n, Demand (buyer n) ∧ Received n t ∧ ¬Close (buyer n) t

def At (R : (ℕ → Prop) → ℕ → Prop) (P : ℕ → Prop) :=
  ∀ n, Demand (buyer n) → Below rank P (buyer n) →
    ∀ t, Received n t → ¬Close (buyer n) t → R P t

theorem residue (t : ℕ) :
    Low depth t ↔ t%256 ≠ 179 ∧ t%256 ≠ 223 := by
  constructor
  · rintro ⟨a,b⟩
    unfold depth at a b
    constructor
    · intro h
      exact a (by omega)
    intro h
    exact b (by omega)
  rintro ⟨a,b⟩
  constructor
  · intro h
    obtain ⟨n,e⟩:=PowerNineLevel.Left.covers h
    change t=179+2^depth*n at e
    unfold depth at e
    omega
  intro h
  obtain ⟨n,e⟩:=PowerNineLevel.Right.covers h
  change t=223+2^depth*n at e
  unfold depth at e
  omega

theorem physical (h : Low depth t) :
    ¬512 ∣ 3*unit t+1 ∧ ¬512 ∣ 27*unit t+1 := by
  obtain ⟨a,b⟩:=h
  unfold depth at a b
  unfold unit
  constructor
  · intro d
    exact a (by omega)
  intro d
  exact b (by omega)

theorem bounds (h : Received n t) :
    0<t ∧ unit t < 2^176*buyer n ∧ t%256 ≠ 179 ∧ t%256 ≠ 223 := by
  have r:=(residue t).mp h.1
  rcases h.2 with a|⟨j,a,_,_,b⟩
  · have x:=PowerHeightNineDirected.bounds a
    change 0<t ∧ unit t%1458=991 ∧ unit t < 2^126*buyer n at x
    omega
  have x : unit j < 2^126*buyer n := (PowerHeightNineDirected.bounds a).2.2
  obtain ⟨p,e,_⟩:=PowerNineLevel.price b
  have y : unit t < 2^50*unit j := by unfold unit;unfold fee at e;omega
  omega

theorem auxiliary (a : Reach n j) (f : ¬Close (buyer n) j) (q : ¬Low depth j)
    (h : Bill j t) : Received n t ∧ weight t < weight j :=
  ⟨⟨(PowerNineLevel.price h).2.2,.inr ⟨j,a,f,q,h⟩⟩,PowerNineLevel.cheaper h q⟩

theorem collect {R : (ℕ → Prop) → ℕ → Prop}
    (point : ∀ P t, Nine P t → R P t)
    (step : ∀ {P : ℕ → Prop} {j : ℕ}, Inv P → ¬Low depth j →
      (∀ t, Bill j t → R P t) → R P j)
    (inv : Inv P) (ok : At R P) : PowerHeightNineDirected.At R P := by
  intro n a l j r far
  by_cases q : Low depth j
  · exact ok _ a l _ ⟨q,.inl r⟩ far
  apply step inv q
  intro t b
  by_cases c : Close (buyer n) t
  · exact point _ _ (PowerHeightNine.paid inv a l c)
  exact ok _ a l _ (auxiliary r far q b).1 c

theorem up_required_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ t, Needed t → Up ReachesOne t := by
  constructor
  · exact fun ok t _ => (PowerHeightNine.all_of_open ok t).mp
  intro h
  have ready : At Up ReachesOne := fun n a _ t r f => h t ⟨n,a,r,f⟩
  exact PowerHeightNine.open_steps_iff.mpr (PowerHeightNineDirected.forward invariant
    (collect (R:=Up) (fun _ _ e => e.mp) PowerNineLevel.forward invariant ready))

theorem down_required_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ t, Needed t → Down ReachesOne t := by
  constructor
  · exact fun ok t _ => (PowerHeightNine.all_of_open ok t).mpr
  intro h
  have ready : At Down ReachesOne := fun n a _ t r f => h t ⟨n,a,r,f⟩
  exact PowerHeightNine.open_steps_iff.mpr (PowerHeightNineDirected.backward invariant
    (collect (R:=Down) (fun _ _ e => e.mpr) PowerNineLevel.backward invariant ready))

theorem forward_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ t, 0<t → t%256≠179 → t%256≠223 →
      ReachesOne (991+1458*t) → ReachesOne (9*(991+1458*t)) := by
  constructor
  · exact fun ok t _ _ _ => (PowerHeightNine.all_of_open ok t).mp
  intro h
  apply up_required_iff.mpr
  rintro t ⟨_,_,a,_⟩
  obtain ⟨p,_,b,c⟩:=bounds a
  exact h t p b c

theorem backward_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ t, 0<t → t%256≠179 → t%256≠223 →
      ReachesOne (9*(991+1458*t)) → ReachesOne (991+1458*t) := by
  constructor
  · exact fun ok t _ _ _ => (PowerHeightNine.all_of_open ok t).mpr
  intro h
  apply down_required_iff.mpr
  rintro t ⟨_,_,a,_⟩
  obtain ⟨p,_,b,c⟩:=bounds a
  exact h t p b c

#print axioms residue
#print axioms physical
#print axioms bounds
#print axioms auxiliary
#print axioms collect
#print axioms up_required_iff
#print axioms down_required_iff
#print axioms forward_iff
#print axioms backward_iff
/-- An implication between a unit and a power of three times that
unit is a single neighboring comparison after a binary lift. -/
theorem neighbors (inv : Inv P) {x : ℕ} (odd : x%2=1) (h : ℕ) :
    (P (4^(h+1)*x) ↔ P x) ∧ (P (4^(h+1)*x+1) ↔ P (3^h*x)) := by
  have a:=Row314TowerZero.zero_line inv (2*(h+1)) x
  rw [pow_mul,show (2:ℕ)^2=4 by decide] at a
  have b:=Row314PositiveFloor.line inv (2*(h+1)) (1+4^(h+1)*x)
  rw [PowerCycleLifts.laps (Or.inl rfl),
    show 3^(h+1)*x=3*(3^h*x) by rw [pow_succ',Nat.mul_assoc]] at b
  have o : Odd (3^h*x) :=
    Odd.mul (Odd.pow (show Odd (3:ℕ) by decide)) (Nat.odd_iff.mpr odd)
  refine ⟨a,?_⟩
  rw [Nat.add_comm]
  exact b.trans (PowerHeightUnit.odd_move inv (Nat.odd_iff.mp o)).symm

abbrev left (t : ℕ) := 1+729*(87+128*t)

theorem translate (inv : Inv P) (t : ℕ) :
    (P (left t) ↔ P (unit t)) ∧ (P (left t+1) ↔ P (9*unit t)) := by
  rw [show left t=4^(2+1)*unit t by unfold left unit;omega]
  exact neighbors inv (x:=unit t) (by unfold unit;omega) 2

theorem adjacent_required_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ t, Needed t → ReachesOne (left t) → ReachesOne (left t+1) := by
  rw [up_required_iff]
  exact forall_congr' fun t => imp_congr_right fun _ =>
    imp_congr (translate invariant t).1.symm (translate invariant t).2.symm

theorem adjacent_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ t, 0<t → t%256≠179 → t%256≠223 →
      ReachesOne (left t) → ReachesOne (left t+1) := by
  constructor
  · exact fun ok t _ _ _ _ => collatz_of_open_steps ok.1 ok.2 _ (by omega)
  intro h
  apply adjacent_required_iff.mpr
  rintro t ⟨_,_,a,_⟩
  obtain ⟨p,_,b,c⟩:=bounds a
  exact h t p b c

theorem opposite_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ t, Needed t → ReachesOne (left t+1) → ReachesOne (left t) := by
  rw [down_required_iff]
  exact forall_congr' fun t => imp_congr_right fun _ =>
    imp_congr (translate invariant t).2.symm (translate invariant t).1.symm

#print axioms neighbors
#print axioms translate
#print axioms adjacent_required_iff
#print axioms adjacent_iff
#print axioms opposite_iff
end CollatzConjecture.PowerNineTwo
