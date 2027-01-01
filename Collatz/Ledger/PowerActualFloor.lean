import Collatz.Ledger.PowerSixtyFourthRank
import Collatz.Ledger.PowerHeightFloor
import Collatz.Ledger.Row314SharperInterval

/-!
# Physical intervals using actual table factors

At a selected offer use its certified factor. A stay costs no extra
physical size. At the base use the specific row in the even cover.
-/
namespace CollatzConjecture.PowerActualFloor
open Row314CommonRank (Below)
open Row314CriticalTransfer (Active Inv)
open PowerOwnerRelease (price)
open PowerHeightFloor (Back join)
open Row314SharperInterval (A)
set_option maxRecDepth 95000
set_option maxHeartbeats 140000000
set_option exponentiation.threshold 12000

variable {P : ℕ → Prop} {d x y N : ℕ}

open PowerRayPrice in
theorem ray (R : Plan) (k : ℕ) (size : R.sheet.spec.factor=2^k) :
    Back (weight R) R.previous.cost k := by
  intro d act P low
  rcases chosen R d with e|⟨v,a,e⟩
  · refine ⟨d,(stay act e).flip.active,?_,Nat.le_mul_of_pos_left _ (by positivity)⟩
    intro c p u lt
    apply low c p u
    apply strict
    rw [e]
    exact (ceiling R c).trans_lt (Nat.mul_lt_mul_of_pos_left lt (by decide))
  refine ⟨v,a.1,?_,(R.sheet.at_call a.2.1).2.1.le.trans (Nat.mul_le_mul_right _ size.le)⟩
  intro c p u lt
  apply low c p u
  apply strict
  rw [e]
  apply (ceiling R c).trans_lt
  unfold M
  omega

open PowerDirectBid in
theorem direct : Back PowerHalfRank.rank price 54 := by
  intro d act P low
  change Active (weight PowerHalfRank.rule) d at act
  change Below (weight PowerHalfRank.rule) P d at low
  rcases chosen PowerHalfRank.rule d with e|⟨v,a,e⟩
  · refine ⟨d,(stay act e).flip.active,?_,Nat.le_mul_of_pos_left _ (by positivity)⟩
    intro c p u lt
    apply low c p u
    apply strict
    rw [e]
    exact (ceiling _ c).trans_lt (Nat.mul_lt_mul_of_pos_left lt (by decide))
  refine ⟨v,a.1,?_,(PowerHalfTable.at_call a.2.1.2).2.1.le⟩
  intro c p u lt
  apply low c p u
  apply strict
  rw [e]
  apply (ceiling _ c).trans_lt
  unfold M
  omega

theorem to_old : Back PowerThirtySecondRank.rank price 381 := by
  have a : Back PowerQuarterRank.rank PowerHalfRank.rank 68 :=
    ray PowerQuarterRank.push.plan _ rfl
  have b : Back PowerEighthRank.rank PowerQuarterRank.rank 87 :=
    ray PowerEighthRank.push.plan _ rfl
  have c : Back PowerSixteenthRank.rank PowerEighthRank.rank 84 :=
    ray PowerSixteenthRank.push.plan _ rfl
  have e : Back PowerThirtySecondRank.rank PowerSixteenthRank.rank 88 :=
    ray PowerThirtySecondRank.push.plan _ rfl
  exact join e (join c (join b (join a direct)))

theorem to_current : Back PowerSixtyFourthRank.rank price 469 := by
  have e : Back PowerSixtyFourthRank.rank PowerThirtySecondRank.rank 88 :=
    ray PowerSixtyFourthRank.push.plan _ rfl
  exact join e to_old

theorem cap (k : ℕ) : price (10+288*k) ≤ A*(10+288*k) := by
  by_cases r : PowerOwnerTariff.Changed PowerOwnerRelease.Eligible (10+288*k)
  · rw [price,PowerOwnerTariff.raised r]
    exact Nat.mul_le_mul_right _ (by decide +kernel)
  rw [price,PowerOwnerTariff.kept r]
  exact Row314SharperInterval.low_price Row314SharperInterval.old k

theorem from_back {U : ℕ → ℕ} {k : ℕ} (back : Back U price k)
    (inv : Inv P) (act : Active U d) (low : Below U P d) (room : 2^(k+2131)*N ≤ d)
    (xp : 0 < x) (xb : x ≤ N) (yp : 0 < y) (yb : y ≤ N) : P x ↔ P y := by
  obtain ⟨v,a,p,h⟩:=back act low
  have enough : A*(196609*N) ≤ price v := by
    apply le_trans _ (PowerDirectBid.band a).1
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
    rw [←Nat.mul_assoc A,←Nat.mul_assoc]
    rw [pow_add] at room
    exact (Nat.mul_le_mul_right N (Nat.mul_le_mul_left _ Row314SharperInterval.arithmetic.2.2.2)).trans
      (room.trans h)
  exact Row314GlobalLinearPrice.compare inv cap Row314SharperInterval.posA enough p xp xb yp yb

theorem compare (inv : Inv P) (act : Active PowerSixtyFourthRank.rank d)
    (low : Below PowerSixtyFourthRank.rank P d) (room : 2^2600*N ≤ d)
    (xp : 0 < x) (xb : x ≤ N) (yp : 0 < y) (yb : y ≤ N) : P x ↔ P y :=
  from_back to_current inv act low room xp xb yp yb

theorem bound {U : ℕ → ℕ} {k : ℕ} (back : Back U price k)
    (inv : Inv P) (one : P 1) (act : Active U d) (low : Below U P d)
    (p : 0<x) (f : ¬P x) : d < 2^(k+2131)*x := by
  by_contra! j
  exact f ((from_back back inv act low j (show 0<1 by decide) p p le_rfl).mp one)

#print axioms ray
#print axioms direct
#print axioms to_old
#print axioms to_current
#print axioms cap
#print axioms from_back
#print axioms compare
#print axioms bound
end CollatzConjecture.PowerActualFloor
