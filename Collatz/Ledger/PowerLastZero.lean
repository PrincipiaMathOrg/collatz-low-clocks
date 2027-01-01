import Collatz.Ledger.PowerBridgeSwap

/-!
# A zero centre on the second arm

The left and right comparisons admit this boundary. At the turn
comparison the second normalized value is odd. In the two cases
below the other arm reaches a positive centre after a short clock.
-/
namespace CollatzConjecture.PowerLastZero
open PowerBridgeChain (Chain Test)
open PowerBridgePorts (Port)
open PowerBridgeZero (zero length large unit)
open PowerSignedClock (limit)
open PowerUnitFee (fee)
open PowerMixedRight (positive)
open PowerCofactorJoins (A left turn right)
open PowerCycleLifts (Ready)
set_option maxHeartbeats 4500000
set_option maxRecDepth 55000
set_option exponentiation.threshold 8192

variable {u v t w H N : ℕ}

theorem two (e : 3*v=25+4*t) : shortcutStep^[2] (v-5)=3+t := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,shortcutStep,Nat.even_iff]
  split_ifs <;> omega

theorem ratio (k : 2≤H) (e : 3^43*u=25+2^H*w) :
    shortcutStep^[2] (3^42*u-5)=3+2^(H-2)*w := by
  apply two
  rw [show 3*(3^42*u)=3^43*u by ring,e,←mul_assoc 4,
    show (4:ℕ)=2^2 by decide,←pow_add,Nat.add_sub_of_le k]

theorem other (q : 0<w) (h : 422≤H) (e : 3^43*u=25+2^H*w) (l : 2^H*w≤3^42*N) :
    Chain N (3^42*u-5) (A w) := by
  have k : 2^(H-2)*w≤3^42*N :=
    le_trans (Nat.mul_le_mul_right w
      (Nat.pow_le_pow_right (show 0<2 by decide) (Nat.sub_le H 2))) l
  have j:=positive (c:=3) (m:=1) (a:=0) (b:=0) (j:=4) q
    (by omega) k (by decide) (by unfold Ready;decide +kernel) (by decide) rfl
  rw [one_mul] at j
  exact (Chain.ordinary ⟨2,0,ratio (by omega) e⟩).trans (.attach q j)

private theorem fee_bound (s : ℕ) (p : 0<w) (h : 500+2*limit s≤H)
    (e : 2^H*w≤3^45*N) : fee s*w<N := by
  unfold fee
  apply (Nat.mul_lt_mul_left (by positivity : 0<3^45)).mp
  calc
    _ = (3^45*9)*(2^(2*limit s)*w) := by rw [pow_mul];ring
    _ < 2^500*(2^(2*limit s)*w) :=
      Nat.mul_lt_mul_of_pos_right (by decide +kernel) (by positivity)
    _ = 2^(500+2*limit s)*w := by rw [pow_add,mul_assoc]
    _ ≤ 2^H*w := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide) h)
    _ ≤ 3^45*N := e

private theorem half_room {x : ℕ} (p : 0<u) (a : 2^500≤x) (e : 3^42*u=5+x) :
    x≤3^45*(u/2) ∧ 16≤x ∧ 0<u/2 := by
  have b : 2≤u := by
    by_contra! k
    have d : u=1 := by omega
    rw [d] at e
    omega
  have r : u≤27*(u/2) := by clear e;omega
  exact ⟨le_trans (by rw [e];omega : x≤3^42*u)
    ((Nat.mul_le_mul_left (3^42) r).trans_eq (by ring)),
    (show 16≤2^500 by decide).trans a,by clear e;omega⟩

private theorem ready_half (e : 3^42*u=5+2^H*w) (p : 0<u) (q : 0<w)
    (h : 500≤H) : 2^(H-4)*w≤3^42*(u/2) ∧ 2^300*w<u/2 := by
  have c:=Nat.mul_le_mul_right w (Nat.pow_le_pow_right (show 0<2 by decide) h)
  have a:=le_trans (Nat.le_mul_of_pos_right (2^500) q) c
  have j:=(half_room p a e).2.2
  have d : 2^H*w=16*(2^(H-4)*w) := by
    rw [←mul_assoc,show (16:ℕ)=2^4 by decide,←pow_add,Nat.add_sub_of_le (by omega : 4≤H)]
  have f : 2^H*w≤3^42*(3*(u/2)) :=
    le_trans (by rw [e];exact Nat.le_add_left _ _ : 2^H*w≤3^42*u)
      (Nat.mul_le_mul_left _ (by clear e;omega))
  clear e
  rw [d] at f c
  clear d
  constructor <;> omega

theorem L (p : 0<u) (q : 0<w) (h : length≤H) (e : 3^42*u=5+2^H*w) :
    Test (left u) := by
  have st:=large h
  have m:=Nat.pow_le_pow_right (show 0<2 by decide) st
  have cost:=(half_room p (m.trans (Nat.le_mul_of_pos_right (2^H) q)) e).1
  obtain ⟨j',size⟩:=ready_half e p q st
  have z : w%3≠0 := by
    apply unit (by decide : ¬3∣5) (H:=H)
    rw [←e]
    exact dvd_mul_of_dvd_left (by decide : 3∣3^42) _
  have d : Chain (u/2) (9*(3^40*u)-5) (A w) := by
    rw [show 9*(3^40*u)=3^42*u by ring,e,add_comm,Nat.add_sub_cancel]
    exact .attach q (.zero ⟨H,0,PowerWindowDense.halves H w⟩ z size (fee_bound 40 q h cost))
  have f : Chain (u/2) (3^40*u-1) (A w) := by
    have m:=positive (c:=1) (m:=1) (a:=0) (b:=0) (j:=0) q
      (le_trans (by decide) (Nat.sub_le_sub_right st 4)) j' (by decide) (.inl rfl) (by decide) rfl
    rw [one_mul] at m
    exact (Chain.ordinary ⟨4,0,PowerBridgeSwap.ratio (le_trans (by decide) st) e⟩).trans (.attach q m)
  exact ⟨.L,u,rfl,p,(f.trans d.symm).more (PowerBridgeChain.enough .L p)⟩

theorem R (p : 0<u) (q : 0<w) (h : length≤H) (e : 3^43*u=25+2^H*w) :
    Test (right u) := by
  have low : 2^H*w≤3^43*u := by rw [e];exact Nat.le_add_left _ _
  have room : 2^H*w≤3^42*(2048*u) :=
    low.trans (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ (by decide))
  have z : w%3≠0 := by
    apply unit (by decide : ¬3∣25) (H:=H)
    rw [←e]
    exact dvd_mul_of_dvd_left (by decide : 3∣3^43) _
  have a:=other q (le_trans (by decide) (large h)) e room
  have b : Chain (2048*u) (3*(3^42*u)-25) (A w) := by
    rw [show 3*(3^42*u)=3^43*u by ring,e,add_comm,Nat.add_sub_cancel]
    exact .attach q (zero q h room z)
  exact ⟨.R,u,rfl,p,(a.trans b.symm).more (PowerBridgeChain.enough .R p)⟩

theorem no_turn (h : 1≤H) : 18*(3^40*u)≠5+2^H*w := by
  have a : 2^H*w=2*(2^(H-1)*w) := by
    rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel h]
  rw [a]
  omega

#print axioms ratio
#print axioms L
#print axioms R
#print axioms no_turn
end CollatzConjecture.PowerLastZero
