import Collatz.Ledger.PowerRightFive

/-!
# From a positive centre on one arm to a negative one on the other

At n = 6 + 2^H w the normalized right pair is
1 + 2^H w, -7 + 3 * 2^H w. The negative end uses the signed
five-cycle and the positive end uses the two positive phases.
-/
namespace CollatzConjecture.PowerMixedRight
open PowerBridgePorts (Port Test budget covered)
open PowerNormalizedDoors (Kind)
open PowerCofactorJoins (left turn right)
open PowerRationalCentre (arm)
open PowerCycleLifts (Ready stable)
open PowerRightFive (Five port)
open PowerRightReserve (rank)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 3800000
set_option maxRecDepth 55000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {N w m a b c k j H u : ℕ}

theorem enough (p : 0<w) (l : 416≤H) (e : 2^H*w≤3^42*N) : 2^300*w<N := by
  have b:=Nat.mul_le_mul_right w (Nat.pow_le_pow_right (show 0<2 by decide) l)
  omega

theorem positive (p : 0<w) (h : 416+j≤H) (e : 2^H*w≤3^42*N)
    (q : 0<c) (g : Ready c j) (l : m≤18) (f : m=2^a*3^b) :
    Port N w (c+2^H*(m*w)) := by
  have r : 416≤H := by omega
  have d : 2^H=2^(H-416)*4^(208+0) := by
    rw [show (4:ℕ)^(208+0)=2^416 by decide +kernel,←pow_add,Nat.sub_add_cancel r]
  apply Port.plus _ (enough p r e)
  rw [d,mul_assoc]
  rw [d,mul_assoc] at e
  exact arm q (stable g (by omega : j≤H-416)) l f p e

theorem mixed (p : 0<u) (q : 0<w) (h : 416≤H)
    (e : 3^42*u=6+2^H*w) : Test (right u) := by
  have lo : 2^H*w≤3^42*u := by rw [e];omega
  have h1 : 2^H*w≤3^42*(2048*u) :=
    lo.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide)))
  refine ⟨.R,u,rfl,p,w,q,?_,?_⟩
  · have a:=positive (j:=0) (c:=1) (m:=1) (a:=0) (b:=0)
      q (by omega) h1 (by decide) (.inl rfl) (by decide) rfl
    rw [one_mul] at a
    change Port (2048*u) w (3^42*u-5)
    rw [e,show 6+2^H*w-5=1+2^H*w by clear e h1 lo;omega]
    exact a
  have f : Five 7 1 H := by
    refine ⟨2,by decide,by omega,?_⟩
    change 63≤H-2+3*1
    omega
  change Port (2048*u) w (3*(3^42*u)-25)
  have room:=lo.trans (Nat.le_mul_of_pos_left _ (by decide : 0<4))
  apply port f (by decide) q _ room
  rw [pow_one,mul_left_comm (2^H) 3 w,e]
  clear e lo room h1
  have a:=Nat.le_mul_of_pos_right (2^H) q
  have b:=Nat.pow_le_pow_right (show 0<2 by decide) h
  omega

theorem paid (p : 0<u) (q : 0<w) (h : 416≤H) (e : 3^42*u=6+2^H*w)
    (i : Inv P) (l : Below rank P (right u)) : Q P (right u) :=
  covered (mixed p q h e) i l

#print axioms enough
#print axioms positive
#print axioms mixed
#print axioms paid
end CollatzConjecture.PowerMixedRight
