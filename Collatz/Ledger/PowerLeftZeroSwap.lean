import Collatz.Ledger.PowerLeftDifference

/-!
# Left zero by two strictly smaller left comparisons

At 3v, cancel 2v. If n is close to 9 in the binary metric,
the remaining two arms halve to the positive pair with centres 2 and 1.
The other granted index is the one from PowerLeftAdjacent.
-/

namespace CollatzConjecture.PowerLeftZeroSwap
open PowerLeftDifference (n Gap at_three at_rank)
open PowerCofactorJoins (left)
open PowerLeftWalk (edge)
open PowerLeftFocus (Prior cost toll)
open PowerLeftAdjacent (ask Near identity)
open PowerPositiveContact (Hit Join agree)
open PowerCycleLifts (Ready stable)
open PowerBoundaryQuartet (halves)
open PowerTradedRank (rank)
open Row314CriticalTransfer (Inv Active)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 5200000
set_option maxRecDepth 65000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {v t w k b H j c N : ℕ}

theorem change (i : Inv P) (e : n k v=9+2*(4^t*w)) :
    Gap P k v ↔ (P (2+3^t*w) ↔ P (1+3^t*w)) := by
  rw [Gap,e,show 9+2*(4^t*w)-5=2*(2+4^t*w) by omega,
    show 9+2*(4^t*w)-7=2*(1+4^t*w) by omega,halves i,halves i,
    PowerPositivePair.two i,PowerRayUniversal.transport i]

theorem request (i : Inv P) (e : n k v=9+2*(4^(170+t)*w)) :
    Gap P k v ↔ Q P (left (ask (3^t*w))) := by
  rw [change i e,identity i,Near,pow_add,mul_assoc]
  exact iff_comm

theorem fit (p : 0<w) (e : n 0 v=9+2*(4^(190+t)*w)) :
    ask (3^(20+t)*w)<3*v := by
  have a : 3^t*w≤4^t*w:=Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  have g : 0<4^t*w := by positivity
  have b : 3^42*(2804+2^281*3^20)<2*4^190 := by decide +kernel
  apply (Nat.mul_lt_mul_left (by positivity : 0<3^42)).mp
  rw [show 3^42*(3*v)=n 0 v by unfold n;ring,e,pow_add 4]
  calc
    _ ≤ 3^42*((2804+2^281*3^20)*(4^t*w)) := by
      apply Nat.mul_le_mul_left
      unfold ask
      rw [pow_add 3,Nat.add_mul,mul_assoc (3^20),mul_assoc (2^281)]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ g)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a))
    _ = 3^42*(2804+2^281*3^20)*(4^t*w) := by rw [mul_assoc (3^42)]
    _ < 2*4^190*(4^t*w) := Nat.mul_lt_mul_of_pos_right b g
    _ ≤ _ := by rw [mul_assoc 2,←mul_assoc (4^190)];exact Nat.le_add_left _ _

theorem two_calls (i : Inv P) (p : 0<v) (e : n 0 v=9+2*(4^(190+t)*w))
    (f : Q P (left (2*v))) :
    Q P (left (3*v)) ↔ Q P (left (ask (3^(20+t)*w))) := by
  have a:=PowerLeftDifference.cancel (k:=0) i p
  simp only [edge,pow_zero,one_mul,iff_true_intro f,iff_true] at a
  rw [a,request i (t:=20+t) (by rw [show 170+(20+t)=190+t by omega];exact e)]

theorem short (p : 0<v) (q : 0<w) (e : n 0 v=9+2*(4^(190+t)*w)) :
    cost 0 (3*v)<toll 0 (3*v) := by
  apply (PowerLeftFocus.strict_iff 0 (by omega : 0<3*v)).mpr
  intro P i l
  simp only [Prior,edge,pow_zero,one_mul] at l ⊢
  apply (two_calls i p e (l (2*v) (by omega) (by omega))).mpr
  exact l _ (by unfold ask;positivity) (fit q e)

theorem actual (p : 0<v) (q : 0<w) (e : n 0 v=9+2*(4^(190+t)*w))
    (i : Inv P) (l : Below rank P (left (3*v))) : Q P (left (3*v)) :=
  (at_rank i p l).mpr
    ((PowerLeftDifference.strict 0 p).mp (short p q e) P i
      (PowerLeftDifference.left_prior (by omega : 0<3*v) l))

theorem zero (p : 0<v) (q : 0<w) (h : 381≤H) (e : 3^40*(3*v)=1+2^H*w) :
    cost 0 (3*v)<toll 0 (3*v) := by
  apply short (t:=0) (w:=9*(2^(H-381)*w)) p (by positivity)
  rw [show n 0 v=9*(3^40*(3*v)) by unfold n;ring,e,
      show 2^H=2^381*2^(H-381) by rw [←pow_add,Nat.add_sub_of_le h]]
  ring

theorem hit (q : 0<w) (h : 416+j≤H) (e : 2^H*w≤3^42*N)
    (p : 0<c) (g : Ready c j) : Hit N w (c+2^H*w) := by
  have r : 416≤H := by omega
  have d : 2^H=2^(H-416)*4^(208+0) := by
    rw [show (4:ℕ)^(208+0)=2^416 by decide +kernel,←pow_add,Nat.sub_add_cancel r]
  rw [d,mul_assoc] at e ⊢
  simpa only [one_mul] using
    PowerRationalCentre.arm p (stable g (by omega : j≤H-416)) (by decide : 1≤18)
      (by decide : 1=2^0*3^0) q e

theorem shifted (q : 0<w) (h : 416+j≤H) (e : n 0 v=b+2^H*w)
    (l : 8≤b) (f : Ready (b-5) j) (g : Ready (b-7) j) :
    Join (3*v) (n 0 v-5) (n 0 v-7) := by
  have a : 2^H*w≤3^42*(3*v) := by
    rw [show 3^42*(3*v)=n 0 v by unfold n;ring,e]
    exact Nat.le_add_left _ _
  rw [e,show b+2^H*w-5=b-5+2^H*w by omega,show b+2^H*w-7=b-7+2^H*w by omega]
  exact ⟨w,q,hit q h a (by omega) f,hit q h a (by omega) g⟩

theorem contacts (p : 0<v) (g : Join (3*v) (n 0 v-5) (n 0 v-7)) :
    cost 0 (3*v)<toll 0 (3*v) :=
  (PowerLeftDifference.strict 0 p).mpr (fun _ i l => agree i l g)

theorem pay (p : 0<v) (s : cost 0 (3*v)<toll 0 (3*v))
    (i : Inv P) (l : Below rank P (left (3*v))) : Q P (left (3*v)) :=
  (at_rank i p l).mpr ((PowerLeftDifference.strict 0 p).mp s P i
    (PowerLeftDifference.left_prior (by omega : 0<3*v) l))

#print axioms change
#print axioms request
#print axioms fit
#print axioms two_calls
#print axioms short
#print axioms actual
#print axioms zero
#print axioms shifted
#print axioms contacts
#print axioms pay
end CollatzConjecture.PowerLeftZeroSwap
