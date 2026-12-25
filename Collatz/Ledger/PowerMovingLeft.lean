import Collatz.Ledger.PowerLeftDifference
import Collatz.Ledger.PowerMovingBlocks

/-!
# Moving either zero at an arbitrary shift of the left ray
-/

namespace CollatzConjecture.PowerMovingLeft
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
open PowerLeftWalk (edge)
open PowerMovingIndex (Fits atIndex scale Uses)
open PowerUniformRotation (Base)
set_option maxHeartbeats 5200000
set_option maxRecDepth 54000

def Ask (k : ℕ) (P : ℕ → Prop) (u : ℕ) := Q P (edge k u)

variable {P : ℕ → Prop} {u v k e b z p a : ℕ}

theorem arms (i : Inv P) (q : 0<u) :
    Ask k P u ↔ (P (3^(40+k)*u-1) ↔ P (3^(42+k)*u-5)) := by
  have h:=PowerNormalizedDoors.pair .L i (show 0<3^k*u by positivity)
  change Ask k P u ↔ (P (3^40*(3^k*u)-1) ↔ P (9*(3^40*(3^k*u))-5)) at h
  rw [show 3^(40+k)*u=3^40*(3^k*u) by rw [pow_add,mul_assoc],
      show 3^(42+k)*u=9*(3^40*(3^k*u)) by rw [pow_add];ring]
  exact h

theorem phase (i : Inv P) (e b z : ℕ) :
    P (1+2^(e+2*b)*z) ↔ P (Base (2^e) (3^b*z)) := by
  rw [Base,pow_add,pow_mul 2 2 b,
    show 2^e*((2:ℕ)^2)^b*z=4^b*(2^e*z) by rw [show (2:ℕ)^2=4 by decide];ring,
    PowerRayUniversal.transport i]
  rw [mul_left_comm]

theorem first (i : Inv P) (q : 0<u) (h : 3^(40+k)*u=1+2^(2+e+2*b)*z) :
    Ask k P u ↔ (P z ↔ P (Base (2^e) (3^(b+2)*z))) := by
  have y : 3^(42+k)*u-5=2^2*(1+2^(e+2*b)*(9*z)) := by
    rw [show 3^(42+k)*u=9*(3^(40+k)*u) by rw [pow_add,pow_add];ring,h,
      Nat.add_assoc 2 e (2*b),pow_add 2 2]
    have x : 9*(1+2^2*2^(e+2*b)*z)=5+2^2*(1+2^(e+2*b)*(9*z)) := by ring
    rw [x,Nat.add_sub_cancel_left]
  rw [arms i q,y,h,Nat.add_sub_cancel_left,PowerRayUnit.powers i,PowerRayUnit.powers i,
    phase i,show 3^(b+2)*z=3^b*(9*z) by rw [pow_add];ring]

theorem second (i : Inv P) (q : 0<u) (h : 3^(42+k)*u=5+2^(4+e+2*b)*z) :
    Ask k P u ↔ (P (Base (2^e) (3^b*z)) ↔ P z) := by
  have x : 9*(3^(40+k)*u)=5+16*(2^(e+2*b)*z) := by
    rw [show 9*(3^(40+k)*u)=3^(42+k)*u by rw [pow_add,pow_add];ring,h,
      Nat.add_assoc 4 e (2*b),pow_add 2 4]
    ring
  have c:=PowerLeftRay.iterate i 4 (3^(40+k)*u-1)
  rw [PowerBridgeSwap.four x] at c
  rw [arms i q,c,h,Nat.add_sub_cancel_left,PowerRayUnit.powers i,phase i]

theorem carry (p b z n : ℕ) :
    3^(b+2*p*n)*z=scale p (3^b*z) n := by
  rw [scale,← pow_mul,pow_add];ring

theorem usesFirst (q : 0<u) (l : 0<z) (f : Fits (40+k) p)
    (h : 3^(40+k)*u=1+2^(2+e+2*b)*z) :
    Uses (Ask k) (atIndex (40+k) p (2^(2+e+2*b)*z) u) (Base (2^e)) p (3^(b+2)*z) := by
  have norm (P : ℕ → Prop) (i : Inv P) (n : ℕ) :
      Ask k P (atIndex (40+k) p (2^(2+e+2*b)*z) u n) ↔
        (P z ↔ P (Base (2^e) (scale p (3^(b+2)*z) n))) := by
    have c:=PowerMovingIndex.signed f h n
    rw [show PowerMovingIndex.height p (2+e+2*b) n=2+e+2*(b+2*p*n)
      by unfold PowerMovingIndex.height;ring] at c
    rw [first i (PowerMovingIndex.first _ _ _ _ _ q) c,
        show b+2*p*n+2=b+2+2*p*n by omega,carry]
  refine ⟨PowerMovingIndex.strict f (by positivity) u,fun P i n m t => ?_⟩
  exact (norm P i n).trans ((iff_congr Iff.rfl t).trans (norm P i m).symm)

theorem usesSecond (q : 0<u) (l : 0<z) (f : Fits (42+k) p)
    (h : 3^(42+k)*u=5+2^(4+e+2*b)*z) :
    Uses (Ask k) (atIndex (42+k) p (2^(4+e+2*b)*z) u) (Base (2^e)) p (3^b*z) := by
  have norm (P : ℕ → Prop) (i : Inv P) (n : ℕ) :
      Ask k P (atIndex (42+k) p (2^(4+e+2*b)*z) u n) ↔
        (P (Base (2^e) (scale p (3^b*z) n)) ↔ P z) := by
    have c:=PowerMovingIndex.signed f h n
    rw [show PowerMovingIndex.height p (4+e+2*b) n=4+e+2*(b+2*p*n)
      by unfold PowerMovingIndex.height;ring] at c
    rw [second i (PowerMovingIndex.first _ _ _ _ _ q) c,carry]
  refine ⟨PowerMovingIndex.strict f (by positivity) u,fun P i n m t => ?_⟩
  exact (norm P i n).trans ((iff_congr t Iff.rfl).trans (norm P i m).symm)

#print axioms arms
#print axioms phase
#print axioms first
#print axioms second
#print axioms usesFirst
#print axioms usesSecond
end CollatzConjecture.PowerMovingLeft
