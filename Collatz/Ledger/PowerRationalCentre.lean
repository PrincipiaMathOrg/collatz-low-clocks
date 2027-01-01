import Collatz.Ledger.PowerPositiveContact

/-!
# Any positive centre, including a rational index in a door

Use a common clock k at which the two arm centres are each on
one of the positive phases. Extra returns bring both displacements
to the trit threshold and pay for the signed left helper. No
integrality of the centre as a parameter of the buyer is required.
-/
namespace CollatzConjecture.PowerRationalCentre
open PowerLeftAdjacent (ask)
open PowerPositiveContact (Hit Join Test covered)
open PowerNormalizedDoors (Kind)
open PowerCycleLifts (Ready orbit stable)
open PowerDoorFocus (rank)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 5200000
set_option maxRecDepth 65000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {u z t k w c m a b r i j : ℕ}

theorem fits (p : 0<w) (l : z≤36*(2^k*w))
    (h : 2^k*(4^(208+t)*w)≤3^42*u) : ask (3^(38+t)*z)<u := by
  have g : 0<2^k*(4^t*w) := by positivity
  have a : 3^t*z ≤ 36*(2^k*(4^t*w)) := by
    calc
      _ ≤ 4^t*(36*(2^k*w)) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) l
      _ = _ := by ring
  have f : 3^42*(2804+2^281*(3^38*36))<4^208 := by decide +kernel
  apply (Nat.mul_lt_mul_left (by positivity : 0<3^42)).mp
  calc
    _ ≤ 3^42*((2804+2^281*(3^38*36))*(2^k*(4^t*w))) := by
      apply Nat.mul_le_mul_left
      unfold ask
      rw [pow_add 3,mul_assoc (3^38),add_mul,mul_assoc (2^281),mul_assoc (3^38) 36]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ g)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a))
    _ = 3^42*(2804+2^281*(3^38*36))*(2^k*(4^t*w)) := by rw [mul_assoc (3^42)]
    _ < 4^208*(2^k*(4^t*w)) := Nat.mul_lt_mul_of_pos_right f g
    _ = 2^k*(4^(208+t)*w) := by rw [pow_add 4];ring
    _ ≤ _ := h

theorem small (p : 0<c) (g : Ready c k) (l : m≤18) :
    shortcutSlope k c*(m*w) ≤ 36*(2^k*w) := by
  have e : shortcutSlope k c ≤ 2^k*2 :=
    le_trans (Nat.le_mul_of_pos_right _ p) (le_trans (shortcutSlope_mul_le_shortcutIterate k c)
      (Nat.mul_le_mul_left _ (by unfold Ready at g;omega)))
  exact le_trans (Nat.mul_le_mul e (Nat.mul_le_mul_right w l)) (le_of_eq (by ring))

theorem arm (p : 0<c) (g : Ready c k) (l : m≤18) (e : m=2^a*3^b) (wp : 0<w)
    (h : 2^k*(4^(208+t)*w)≤3^42*u) :
    Hit u w (c+2^k*(4^(208+t)*(m*w))) := by
  let j:=38+t+shortcutOddCount k c+b
  have z : 2^a*(3^j*w)=3^(38+t)*(shortcutSlope k c*(m*w)) := by
    rw [e,shortcutSlope_eq_three_pow]
    unfold j
    ring
  refine ⟨2*(208+t)+k,a,j,shortcutStep^[k] c,g,?_,?_⟩
  · rw [orbit g,z,show 208+t=170+(38+t) by omega,pow_add 3 170]
    ring
  rw [z]
  exact fits wp (small p g l) h

theorem smooth (D : Kind) : ∃ a b, D.m=2^a*3^b := by
  cases D
  · exact ⟨0,2,rfl⟩
  · exact ⟨1,2,rfl⟩
  exact ⟨0,1,rfl⟩

structure Center (D : Kind) (r k : ℕ) : Prop where
  first : 0 < D.x r
  second : 0 < D.y r
  one : Ready (D.x r) k
  two : Ready (D.y r) k

theorem clocks {D : Kind} (a : 0 < D.x r) (b : 0 < D.y r)
    (f : Ready (D.x r) i) (g : Ready (D.y r) j) : Center D r (max i j) :=
  ⟨a,b,stable f (le_max_left ..),stable g (le_max_right ..)⟩

theorem test {D : Kind} (c : Center D r k) (p : 0<w)
    (e : 3^D.depth*u=r+2^k*(4^(208+t)*w)) : Test (D.buyer u) := by
  have h : 2^k*(4^(208+t)*w)≤3^42*u :=
    le_trans ((Nat.le_add_left _ _).trans_eq e.symm)
      (Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide) D.range.1))
  have up : 0<u := by
    by_contra! no
    rw [show u=0 by omega,mul_zero] at h
    exact (not_le.mpr (by positivity)) h
  refine ⟨D,u,rfl,up,w,p,?_,?_⟩
  · have z:=arm (a:=0) (b:=0) c.first c.one (by decide : 1≤18) (rfl : 1=2^0*3^0) p h
    rw [one_mul] at z
    have f:=c.first
    unfold Kind.x at f z ⊢
    rw [e,show r+2^k*(4^(208+t)*w)-D.p=r-D.p+2^k*(4^(208+t)*w) by omega]
    exact z
  obtain ⟨a,b,m⟩:=smooth D
  have z:=arm c.second c.two D.range.2.2 m p h
  have f:=c.second
  unfold Kind.y at f z ⊢
  rw [e,mul_add,show D.m*(2^k*(4^(208+t)*w))=2^k*(4^(208+t)*(D.m*w)) by ring]
  rw [show D.m*r+2^k*(4^(208+t)*(D.m*w))-D.q=
    D.m*r-D.q+2^k*(4^(208+t)*(D.m*w)) by omega]
  exact z

theorem paid {D : Kind} (c : Center D r k) (p : 0<w)
    (e : 3^D.depth*u=r+2^k*(4^(208+t)*w))
    (i : Inv P) (l : Below rank P (D.buyer u)) : Q P (D.buyer u) :=
  covered (test c p e) i l

#print axioms fits
#print axioms arm
#print axioms test
#print axioms paid
end CollatzConjecture.PowerRationalCentre
