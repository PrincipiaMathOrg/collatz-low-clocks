import Collatz.Ledger.PowerTradedReplay

/-!
# Independent drop tests at the new prices

The left and turn checks only use their own two kinds. The
right check needs only earlier binary divisors at the new cost.
-/
namespace CollatzConjecture.PowerTradedDrops
open PowerTradedRank (rank Tab table)
open PowerTradedPrice (capL capT twice multiple)
open PowerCofactorJoins (A B C left turn right first second second_iff first_iff third_iff)
open PowerDoorDrop (doorL doorT doorR Ladder Drop ladder stops Unpaid ladder_down)
open Row314CriticalTransfer (Inv Active)
open ThreeLowPairRank (Q)
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
set_option maxHeartbeats 2200000
set_option maxRecDepth 40000

variable {P : ℕ → Prop} {u v w k d : ℕ}

theorem before_left (p : 0 < v) (l : Tab P (left (2*v))) : Ladder P v := by
  constructor
  · intro w a b
    apply l _ (doorL a)
    rw [capL a,capL (by omega)]
    unfold left
    omega
  intro w a b
  apply l _ (doorT a)
  rw [capT a,capL (by omega)]
  unfold left turn
  omega

theorem before_turn (p : 0 < u) (l : Tab P (turn u)) :
    Ladder P u ∧ Q P (left (2*u)) := by
  have f (w : ℕ) (a : 0 < w) (b : w ≤ 2*u) : Q P (left w) := by
    apply l _ (doorL a)
    rw [capL a,capT p]
    unfold left turn
    omega
  refine ⟨⟨fun v a b => f v a (by omega),?_⟩,f _ (by omega) le_rfl⟩
  intro w a b
  apply l _ (doorT a)
  rw [capT a,capT p]
  unfold turn
  omega

theorem pay_left (f : Drop A u) (g : Drop B u) (i : Inv P)
    (l : Tab P (left u)) : Q P (left u) := by
  obtain ⟨k,w,p,rfl,m⟩:=f
  obtain ⟨j,z,q,b,n⟩:=g
  have a : 0 < 2^k*w := by positivity
  have h:=before_left a l
  have c:=(ladder i h p).1
  have d:=(stops i h q (show 2^k*w=2^j*z by omega))
  apply (first_iff i (by omega)).mpr
  exact (meet_labels i n).trans ((first i q (h.1 _ q (by
    have:=Nat.le_mul_of_pos_left z (show 0 < 2^j by positivity)
    omega))).trans (d.1.symm.trans (c.trans (meet_labels i m).symm)))

theorem pay_turn (f : Drop A (2*u)) (i : Inv P)
    (l : Tab P (turn u)) : Q P (turn u) := by
  obtain ⟨k,w,p,e,m⟩:=f
  have a : 0 < 2^k*w := by positivity
  have b : 0 < u := by omega
  obtain ⟨h,q⟩:=before_turn b l
  have c:=stops i h p (show u=2^k*w by omega)
  exact (third_iff i b).mpr ((first i (by omega) q).trans ((meet_labels i m).trans c.1.symm))

theorem pay_right (f : Drop C u) (i : Inv P) (l : Tab P (right u)) : Q P (right u) := by
  obtain ⟨k,w,p,rfl,m⟩:=f
  have a : 0<2^k*w := by positivity
  have b : 0<2*(2^k*w) := by omega
  have s:=PowerTradedReplay.full (D:=.R) b l
  have h:=ladder_down s (show 2*(2^k*w)≤PowerBridgeChain.room .R (2*(2^k*w)) by
    change 2*(2^k*w)≤4096*(2*(2^k*w))-1;omega)
  have r:=l _ (doorR p) (lt_of_le_of_lt (multiple p k) (twice a))
  have z:=Nat.le_mul_of_pos_left w (show 0<2^k by positivity)
  have c:=stops i h p (show 2*(2^k*w)=2^(k+1)*w by rw [pow_succ',mul_assoc])
  apply (second_iff i b).mpr
  exact (meet_labels i m).trans ((second i p r).trans
    ((first i p (h.1 _ p (by omega))).trans c.2.symm))

theorem unpaid (a : Active rank d) : Unpaid d := by
  have aa:=a
  obtain ⟨_,P,i,l,no⟩:=aa
  have b:=table a l
  exact ⟨fun _ e f g => no (e.symm ▸ pay_left f g i (e ▸ b)),
    fun _ e f => no (e.symm ▸ pay_turn f i (e ▸ b)),
    fun _ e f => no (e.symm ▸ pay_right f i (e ▸ b))⟩

#print axioms pay_left
#print axioms pay_turn
#print axioms pay_right
#print axioms unpaid
end CollatzConjecture.PowerTradedDrops
