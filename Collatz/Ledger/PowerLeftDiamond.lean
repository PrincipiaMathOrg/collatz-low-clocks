import Collatz.Ledger.PowerTurnZeroSwap

/-!
# Two cheaper left grants with an ordinary meeting between the remaining arms

The matched arms need not be the two paid by the original caller. In the
example their meeting takes place at clock 33, before either positive phase.
-/

namespace CollatzConjecture.PowerLeftDiamond
open PowerLeftDifference (n left_prior)
open PowerTurnDifference (diamond)
open PowerLeftFocus (Prior cost toll strict_iff)
open PowerLeftWalk (edge)
open PowerCofactorJoins (left)
open PowerLeftAdjacent (ask)
open PowerTradedRank (rank)
open PowerDoorDrop (connect)
open Row314CriticalTransfer (Inv Active)
open Row314CommonRank (Below)
open Row314SmallerTransfers (Meets)
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (Form value endpoint)
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
open private label endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxHeartbeats 6000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {k u v w : ℕ}

def Cross (u : ℕ) := Meets (3^42*u-7) (3^41*u-1)

theorem strict (p : 0<v) (h : Cross (3^k*(9*v))) :
    cost k (9*v)<toll k (9*v) := by
  apply (strict_iff _ (by omega : 0<9*v)).mpr
  intro P i l
  apply (diamond i p l).mpr
  unfold Cross at h
  rw [show 3^42*(3^k*(9*v))=n k (3*v) by unfold n;ring,
      show 3^41*(3^k*(9*v))=3*(3^42*(3^k*v)) by ring] at h
  exact meet_labels i h

theorem paid (p : 0<v) (h : Cross (9*v))
    (i : Inv P) (l : Below rank P (left (9*v))) : Q P (left (9*v)) := by
  have a:=strict (k:=0) p (by simpa using h)
  simpa only [edge,pow_zero,one_mul] using
    (strict_iff 0 (by omega : 0<9*v)).mp a P i (left_prior (by omega : 0<9*v) l)

private def x : Form := ⟨3^42*2804-7,2^33*3^42⟩
private def y : Form := ⟨3^41*2804-1,2^33*3^41⟩

theorem cross (e : u=2804+2^33*w) : Cross u := by
  apply connect
  intro P i
  have a:=label i 33 (value x w)
  have b:=label i 33 (value y w)
  have c : endpoint x 33=endpoint y 33 := by decide +kernel
  rw [endpoint_value _ _ _ (by exact dvd_mul_right _ _),c] at a
  rw [endpoint_value _ _ _ (by exact dvd_mul_right _ _)] at b
  rw [show 3^42*u-7=value x w by rw [e];unfold value x;dsimp;omega,
      show 3^41*u-1=value y w by rw [e];unfold value y;dsimp;omega]
  exact a.trans b.symm

theorem row (p : 0<v) (e : 3^k*(9*v)=2804+2^33*w) :
    cost k (9*v)<toll k (9*v) :=
  strict p (cross e)

theorem asked (a : w%9=8) : cost 0 (ask w)<toll 0 (ask w) := by
  have d : 9∣ask w := by unfold ask;omega
  have p : 0<ask w := by unfold ask;positivity
  have t : Cross (ask w) := cross (w:=2^248*w) (by unfold ask;ring)
  obtain ⟨v,e⟩:=d
  rw [e] at t p ⊢
  exact strict (by omega) (by simpa using t)

#print axioms strict
#print axioms paid
#print axioms cross
#print axioms row
#print axioms asked
end CollatzConjecture.PowerLeftDiamond
