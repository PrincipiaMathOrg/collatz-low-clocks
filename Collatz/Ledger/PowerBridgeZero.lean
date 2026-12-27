import Collatz.Ledger.PowerMixedRight

/-!
# A zero centre at the first normalized input

A zero centre has no positive or negative cycle to transport.
The variable part is an ordinary relative of the cofactor itself.
It is a ternary unit in each of the cases below.
-/
namespace CollatzConjecture.PowerBridgeZero
open PowerBridgePorts (Port Test)
open PowerMixedRight (positive enough)
open PowerCofactorJoins (left turn right)
open PowerNormalizedDoors (Kind)
open PowerSignedClock (limit)
open PowerUnitFee (fee)
open PowerCycleLifts (Ready)
open PowerRightFive (Five port)
open PowerWindowDense (halves)
set_option maxHeartbeats 4000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 8192

variable {u w H N c a b : ℕ}

/-- Symbolic, never evaluated as a power of two. -/
def length := 500+2*limit 40

theorem large (h : length≤H) : 500≤H :=
  le_trans (Nat.le_add_right 500 _) h

private theorem bill (p : 0<w) (h : 500+2*b≤H) (e : 2^H*w≤3^42*N) :
    9*4^b*w<N := by
  apply (Nat.mul_lt_mul_left (by positivity : 0<3^42)).mp
  calc
    _ = (3^42*9)*(2^(2*b)*w) := by rw [pow_mul];ring
    _ < 2^500*(2^(2*b)*w) :=
      Nat.mul_lt_mul_of_pos_right (by decide +kernel) (by positivity)
    _ = 2^(500+2*b)*w := by rw [pow_add,mul_assoc]
    _ ≤ 2^H*w := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide) h)
    _ ≤ 3^42*N := e

theorem cost (s : ℕ) (p : 0<w) (h : 500+2*limit s≤H) (e : 2^H*w≤3^42*N) :
    fee s*w<N := bill (b:=limit s) p h e

theorem zero (p : 0<w) (h : length≤H) (e : 2^H*w≤3^42*N) (z : w%3≠0) :
    Port N w (2^H*w) :=
  .zero ⟨H,0,halves H w⟩ z (enough p (le_trans (by decide) (large h)) e) (cost 40 p h e)

theorem unit (g : ¬3∣c) (e : 3∣c+2^H*w) : w%3≠0 := by
  intro d
  have a:=dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero d) (2^H)
  exact g ((Nat.dvd_add_left a).mp e)

private theorem left_bounds (p : 0<w) (h : length≤H) (e : 3^40*u=1+2^H*w) :
    2^H*w≤3^42*(u/2) ∧ w%3≠0 := by
  have z:=Nat.le_mul_of_pos_right (2^H) p
  have a:=Nat.pow_le_pow_right (by decide : 0<2) (large h)
  refine ⟨?_,unit (H:=H) (by decide : ¬3∣1) ?_⟩
  · have up : 2≤u := by
      by_contra! sm
      have b:=Nat.mul_le_mul_left (3^40) (show u≤1 by omega)
      rw [e] at b
      clear e
      omega
    calc
      _ ≤ 3^40*u := by rw [e];exact Nat.le_add_left _ _
      _ ≤ 3^40*(9*(u/2)) := Nat.mul_le_mul_left _ (by clear e;omega)
      _ = 3^42*(u/2) := by ring
  rw [←e]
  exact dvd_mul_of_dvd_left (by decide : 3∣3^40) _

theorem L (p : 0<u) (q : 0<w) (h : length≤H)
    (e : 3^40*u=1+2^H*w) : Test (left u) := by
  obtain ⟨l,z⟩:=left_bounds q h e
  refine ⟨.L,u,rfl,p,w,q,?_,?_⟩
  · change Port (u/2) w (3^40*u-1)
    rw [e,add_comm,Nat.add_sub_cancel]
    exact zero q h l z
  change Port (u/2) w (9*(3^40*u)-5)
  have j:=large h
  have a:=positive (j:=2) (c:=4) (m:=9) (a:=0) (b:=2) q
    (by omega) l (by decide) (by unfold Ready;decide) (by decide) rfl
  rw [e,mul_add,mul_one,mul_left_comm 9 (2^H) w]
  rwa [show 9+2^H*(9*w)-5=4+2^H*(9*w) by clear e l;omega]

theorem T (p : 0<u) (q : 0<w) (h : length≤H)
    (e : 3^40*u=1+2^H*w) : Test (turn u) := by
  obtain ⟨l,z⟩:=left_bounds q h e
  have room:=l.trans (Nat.mul_le_mul_left _ (Nat.div_le_self u 2))
  refine ⟨.T,u,rfl,p,w,q,?_,?_⟩
  · change Port u w (3^40*u-1)
    rw [e,add_comm,Nat.add_sub_cancel]
    exact zero q h room z
  change Port u w (18*(3^40*u)-5)
  have j:=large h
  have a:=positive (j:=9) (c:=13) (m:=18) (a:=1) (b:=2) q
    (by omega) room (by decide) (by unfold Ready;decide +kernel) (by decide) rfl
  rw [e,mul_add,mul_one,mul_left_comm 18 (2^H) w]
  rwa [show 18+2^H*(18*w)-5=13+2^H*(18*w) by clear e l room;omega]

theorem R (p : 0<u) (q : 0<w) (h : length≤H)
    (e : 3^42*u=5+2^H*w) : Test (right u) := by
  have low : 2^H*w≤3^42*u := by rw [e];exact Nat.le_add_left _ _
  have room:=low.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left u (by decide : 0<2048)))
  refine ⟨.R,u,rfl,p,w,q,?_,?_⟩
  · change Port (2048*u) w (3^42*u-5)
    rw [e,add_comm,Nat.add_sub_cancel]
    apply zero q h room
    apply unit (by decide : ¬3∣5) (H:=H)
    rw [←e]
    exact dvd_mul_of_dvd_left (by decide : 3∣3^42) _
  change Port (2048*u) w (3*(3^42*u)-25)
  have j:=large h
  have a : Five 10 1 H := by
    refine ⟨1,by decide,by omega,?_⟩
    change 63≤H-1+0
    omega
  apply port a (by decide) q _ (low.trans (Nat.le_mul_of_pos_left _ (by decide : 0<4)))
  rw [pow_one,mul_left_comm (2^H) 3 w,e]
  have:=Nat.le_mul_of_pos_right (2^H) q
  have:=Nat.pow_le_pow_right (by decide : 0<2) j
  clear e low room
  omega

#print axioms zero
#print axioms L
#print axioms T
#print axioms R
end CollatzConjecture.PowerBridgeZero
