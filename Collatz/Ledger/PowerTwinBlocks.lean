import Collatz.Ledger.PowerTwinCover
import Collatz.Ledger.PowerLeftFocus

/-!
# Every odd cofactor admits simultaneous cheaper comparisons

Inside each interval of 67584 consecutive binary heights there is
one common height at which all three signed arms meet their
half-index copies. The meetings use ordinary dynamics alone.
The actual rank then pays L(2v), T(v) and R(2v).
-/
namespace CollatzConjecture.PowerTwinBlocks
open PowerCofactorJoins (A B C left turn right first_iff second_iff third_iff)
open PowerDoorFocus (rank)
open PowerDoorDrop (Drop pay_turn pay_right pay_left)
open PowerTwinRow (Works)
open PowerHalfIndex (half gate_one)
open Row314SmallerTransfers (Meets)
open Row314CriticalTransfer (Inv Active)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
set_option maxRecDepth 60000
set_option maxHeartbeats 6500000

variable {P : ℕ → Prop} {h w u v k d : ℕ}

def Triple (v : ℕ) :=
  Meets (A (2*v)) (A v) ∧ Meets (B (2*v)) (B v) ∧ Meets (C (2*v)) (C v)

theorem raw (p : 0 < w) (a : Works h w) : Triple (2^h*w) :=
  ⟨half (by decide : 1 < 2^40) p (gate_one p a.1),
    half (by decide : 5 < 2^63) p a.2.1,half (by decide : 17 < 2^67) p a.2.2⟩

theorem recurring (o : w%2=1) (H : ℕ) :
    ∃ h, H ≤ h ∧ h < H+67584 ∧ Triple (2^h*w) := by
  obtain ⟨i,a,b,g⟩:=PowerTwinCover.odd w o H
  exact ⟨i,a,b,raw (by omega) g⟩

theorem agreement (i : Inv P) (p : 0 < v) (g : Triple v) :
    (Q P (left (2*v)) ↔ Q P (left v)) ∧ (Q P (turn v) ↔ Q P (left v)) ∧
    (Q P (right (2*v)) ↔ Q P (right v)) := by
  have a : 0 < 2*v := by omega
  rw [first_iff i a,first_iff i p,third_iff i p,second_iff i a,second_iff i p,
    meet_labels i g.1,meet_labels i g.2.1,meet_labels i g.2.2]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

def Paid (d : ℕ) := ∀ P : ℕ → Prop, Inv P → Below rank P d → Q P d

theorem paid (p : 0 < v) (g : Triple v) :
    Paid (left (2*v)) ∧ Paid (turn v) ∧ Paid (right (2*v)) := by
  have a : Drop A (2*v) := ⟨0,v,p,by simp,g.1⟩
  have b : Drop B (2*v) := ⟨0,v,p,by simp,g.2.1⟩
  have c : Drop C (2*v) := ⟨0,v,p,by simp,g.2.2⟩
  exact ⟨fun _ => pay_left a b,fun _ => pay_turn a,fun _ => pay_right c⟩

theorem turn_half (p : 0 < w) (z : 3^h*w%4=3) : Paid (turn (2^h*w)) :=
  fun _ => pay_turn (PowerHalfIndex.dropA p z)

theorem block (o : w%2=1) (H : ℕ) :
    ∃ h, H ≤ h ∧ h < H+67584 ∧
      Paid (left (2^(h+1)*w)) ∧ Paid (turn (2^h*w)) ∧ Paid (right (2^(h+1)*w)) := by
  obtain ⟨h,a,b,t⟩:=recurring o H
  have p : 0 < w := by omega
  refine ⟨h,a,b,?_⟩
  rw [pow_succ',mul_assoc]
  exact paid (by positivity) t

theorem left_strict (p : 0 < v) (g : Triple (3^k*v)) :
    PowerLeftFocus.cost k (2*v) < PowerLeftFocus.toll k (2*v) := by
  apply (PowerLeftFocus.strict_iff k (by omega)).mpr
  intro P i l
  have m:=l v p (by omega)
  unfold PowerLeftWalk.edge at m ⊢
  rw [mul_left_comm]
  exact ((agreement i (by positivity) g).1).mpr m

theorem left_block (o : w%2=1) (k H : ℕ) :
    ∃ h, H ≤ h ∧ h < H+67584 ∧
      PowerLeftFocus.cost k (2^(h+1)*w) < PowerLeftFocus.toll k (2^(h+1)*w) := by
  obtain ⟨h,a,b,t⟩:=recurring (PowerRayUnit.odd w k o) H
  have p : 0 < w := by omega
  rw [mul_left_comm] at t
  refine ⟨h,a,b,?_⟩
  rw [pow_succ',mul_assoc]
  exact left_strict (by positivity) t

theorem left_iff (k : ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ u, 0 < u → ¬27 ∣ u → (∀ v, u=2*v → ¬Triple (3^k*v)) →
      PowerLeftFocus.cost k u < PowerLeftFocus.toll k u := by
  rw [PowerLeftFocus.criterion]
  refine ⟨fun f u p n _ => f u p n,?_⟩
  intro f u p n
  by_cases a : ∀ v, u=2*v → ¬Triple (3^k*v)
  · exact f u p n a
  push Not at a
  obtain ⟨v,rfl,g⟩:=a
  exact left_strict (by omega) g

#print axioms recurring
#print axioms agreement
#print axioms paid
#print axioms turn_half
#print axioms block
#print axioms left_strict
#print axioms left_block
#print axioms left_iff
end CollatzConjecture.PowerTwinBlocks
