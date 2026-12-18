import Collatz.Ledger.PowerRightReserve

/-!
# Paying the earlier contacts after changing the right price

The earlier proofs requested all three families at the level
of the cheapest pole. Only the C calculation uses the right
buyer. It has room even after the six remaining trits.
-/
namespace CollatzConjecture.PowerRightSupply
open PowerRightReserve (cap capL capT capR Tab)
open PowerCofactorPaths (Fits)
open PowerCofactorJoins (A B C right first second a_cycle b_cycle c_cycle)
open PowerDoorDrop (doorL doorT doorR Ladder ladder ladder_down)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
open private normalize switch from Collatz.Ledger.PowerCofactorPaths
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
set_option maxHeartbeats 5300000
set_option maxRecDepth 60000

variable {P : ℕ → Prop} {u v d k m x N : ℕ}

def Stock (v : ℕ) (P : ℕ → Prop) :=
  Ladder P (v/2^40) ∧ ∀ u, 0<u → 2^53*u≤v → Q P (right u)

theorem stock (h : Tab P d) : Stock (d/2^46) P := by
  have low : 8*d≤cap d := by unfold cap;split <;> omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro u p cost
    apply h _ (doorL p)
    rw [capL p]
    unfold PowerCofactorJoins.left
    omega
  · intro u p cost
    apply h _ (doorT p)
    rw [capT p]
    unfold PowerCofactorJoins.turn
    omega
  intro u p cost
  apply h _ (doorR p)
  rw [capR p]
  unfold right
  omega

theorem binary (inv : Inv P) (s : Ladder P N) (p : 0<u) (h : 2^(k+m)*u≤N) :
    P (A (2^k*(3^m*u))) ↔ P (A u) := by
  have f:=switch (P:=P) (f:=A) (a:=3) (b:=2) (fun _ z=>a_cycle inv z)
    (by decide) (by decide) m (Nat.mul_pos (Nat.two_pow_pos k) p)
  rw [show 3^m*(2^k*u)=2^k*(3^m*u) by ring,
      show 2^m*(2^k*u)=2^(k+m)*u by rw [pow_add];ring] at f
  exact f.trans (ladder inv (ladder_down s h) p).1

theorem beta (i : Inv P) (s : Ladder P N) (p : 0<u) (h : 2^k*(3^m*u)≤N) :
    P (B (2^k*(3^m*u))) ↔ P (A u) := by
  have a : 2^(k+m)*u≤2^k*(3^m*u) := by
    rw [pow_add,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) m))
  exact (first i (by positivity) (s.1 _ (by positivity) h)).trans (binary i s p (a.trans h))

theorem tail (inv : Inv P) (s : Stock v P) (p : 0<u) (r : m≤6) (h : 2^63*(2^k*u)≤v) :
    (P (B (2^k*(3^m*u))) ↔ P (A u)) ∧ (P (C (2^k*(3^m*u))) ↔ P (A u)) := by
  have t:=Nat.mul_le_mul_right (2^k*u) (Nat.pow_le_pow_right (show 0<3 by decide) r)
  have a : 2^53*(2^k*(3^m*u))≤v := by
    rw [show 2^k*(3^m*u)=3^m*(2^k*u) by ring]
    omega
  have b:=beta (k:=k) (m:=m) inv s.1 p (by omega)
  exact ⟨b,(second inv (by positivity) (s.2 _ (by positivity) a)).trans b⟩

theorem fit (inv : Inv P) (s : Stock v P) (p : 0<u) (a : Fits v u x) : P x ↔ P (A u) := by
  obtain ⟨k,m,⟨e,h⟩|⟨e,h⟩|⟨e,h⟩⟩:=a
  · exact (meet_labels inv e).trans (binary inv s.1 p (by omega))
  · have b:=normalize (P:=P) (f:=B) (i:=2) (l:=3) (fun _ z => b_cycle inv z) p k m
    exact (meet_labels inv e).trans (b.trans (tail inv s p (by omega) h).1)
  have c:=normalize (P:=P) (f:=C) (i:=7) (l:=11) (fun _ z => c_cycle inv z) p k m
  exact (meet_labels inv e).trans (c.trans (tail inv s p (by omega) (by omega)).2)

#print axioms stock
#print axioms binary
#print axioms beta
#print axioms fit
end CollatzConjecture.PowerRightSupply
