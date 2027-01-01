import Collatz.Ledger.PowerBridgeChain

/-!
# Replacing the first arm by the earlier L comparison

The zero-centre calculation uses no transfer from a ternary unit.
At R the replacement is a rational centre, and four ordinary
steps land at a positive integer centre. At T the replacement
already has a positive integer centre.
-/
namespace CollatzConjecture.PowerBridgeSwap
open PowerBridgeChain (Chain Test covered normalized joined)
open PowerBridgePorts (Port Join)
open PowerMixedRight (positive)
open PowerRightFive (Five port)
open PowerCofactorJoins (turn right)
open PowerCycleLifts (Ready)
open PowerRightReserve (rank)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 4500000
set_option maxRecDepth 55000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {u v t w H N : ℕ}

theorem right_swap (p : 0<u) (g : Chain (2048*u) (3^40*u-1) (3*(3^42*u)-25)) :
    Test (right u) :=
  ⟨.R,u,rfl,p,((normalized p (by omega)).trans g).more (PowerBridgeChain.enough .R p)⟩

theorem turn_swap (p : 0<u) (g : Chain u (3^42*u-5) (18*(3^40*u)-5)) :
    Test (turn u) :=
  ⟨.T,u,rfl,p,((normalized p le_rfl).symm.trans g).more (PowerBridgeChain.enough .T p)⟩

theorem four (e : 9*v=5+16*t) : shortcutStep^[4] (v-1)=1+t := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,shortcutStep,Nat.even_iff]
  split_ifs <;> omega

theorem ratio (k : 4≤H) (e : 3^42*u=5+2^H*w) :
    shortcutStep^[4] (3^40*u-1)=1+2^(H-4)*w := by
  apply four
  rw [show 9*(3^40*u)=3^42*u by ring,e,←mul_assoc 16,
    show (16:ℕ)=2^4 by decide,←pow_add,Nat.add_sub_of_le k]

theorem one (q : 0<w) (h : 420≤H) (e : 3^42*u=5+2^H*w) (l : 2^H*w≤3^42*N) :
    Chain N (3^40*u-1) (PowerCofactorJoins.A w) := by
  have k : 2^(H-4)*w≤3^42*N :=
    le_trans (Nat.mul_le_mul_right w
      (Nat.pow_le_pow_right (show 0<2 by decide) (Nat.sub_le H 4))) l
  have j:=positive (c:=1) (m:=1) (a:=0) (b:=0) (j:=0) q
    (by omega) k (by decide) (.inl rfl) (by decide) rfl
  rw [one_mul] at j
  exact (Chain.ordinary ⟨4,0,ratio (by omega) e⟩).trans (.attach q j)

theorem R (p : 0<u) (q : 0<w) (h : 420≤H) (e : 3^42*u=5+2^H*w) :
    Test (right u) := by
  have low : 2^H*w≤3^42*u := by rw [e];exact Nat.le_add_left _ _
  have room:=low.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left u (by decide : 0<2048)))
  have a : Five 10 1 H := by
    refine ⟨1,by decide,by omega,?_⟩
    change 63≤H-1+0
    omega
  refine right_swap p ((one q h e room).trans (Chain.attach q
    (port a (by decide) q ?_ (low.trans (Nat.le_mul_of_pos_left _ (by decide : 0<4))))).symm)
  rw [pow_one,mul_left_comm (2^H) 3 w,e]
  have:=Nat.le_mul_of_pos_right (2^H) q
  have:=Nat.pow_le_pow_right (by decide : 0<2) h
  clear e low room
  omega

theorem T (p : 0<u) (q : 0<w) (h : 425≤H) (e : 3^40*u=1+2^H*w) :
    Test (turn u) := by
  have room : 2^H*w≤3^42*u :=
    le_trans (by rw [e];exact Nat.le_add_left _ _ : 2^H*w≤3^40*u)
      (Nat.mul_le_mul_right u (by decide : 3^40≤3^42))
  refine turn_swap p (joined ⟨w,q,?_,?_⟩)
  · have a:=positive (j:=2) (c:=4) (m:=9) (a:=0) (b:=2) q
      (by omega) room (by decide) (by unfold Ready;decide) (by decide) rfl
    rw [show 3^42*u=9*(3^40*u) by ring,e,mul_add,mul_one,mul_left_comm 9 (2^H) w]
    rwa [show 9+2^H*(9*w)-5=4+2^H*(9*w) by clear e room;omega]
  have a:=positive (j:=9) (c:=13) (m:=18) (a:=1) (b:=2) q
    (by omega) room (by decide) (by unfold Ready;decide +kernel) (by decide) rfl
  rw [e,mul_add,mul_one,mul_left_comm 18 (2^H) w]
  rwa [show 18+2^H*(18*w)-5=13+2^H*(18*w) by clear e room;omega]

theorem paidR (p : 0<u) (q : 0<w) (h : 420≤H) (e : 3^42*u=5+2^H*w)
    (i : Inv P) (l : Below rank P (right u)) : Q P (right u) :=
  covered (R p q h e) i l

theorem paidT (p : 0<u) (q : 0<w) (h : 425≤H) (e : 3^40*u=1+2^H*w)
    (i : Inv P) (l : Below rank P (turn u)) : Q P (turn u) :=
  covered (T p q h e) i l

#print axioms right_swap
#print axioms turn_swap
#print axioms ratio
#print axioms R
#print axioms T
#print axioms paidR
#print axioms paidT
end CollatzConjecture.PowerBridgeSwap
