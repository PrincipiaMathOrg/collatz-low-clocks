import Collatz.Ledger.PowerThirtySecondRank
import Collatz.Ledger.Row314GlobalLinearPrice

/-!
# A physical interval paid below the actual height-one buyer

Weights are squared when a transfer is applied. Comparing these
large weights by a linear estimate would lose the interval.
Instead follow the winning address back at every stage. Both its
relative price order and its physical lower bound survive.
-/
namespace CollatzConjecture.PowerHeightFloor
open Row314CommonRank (Below)
open Row314CriticalTransfer (Active Inv)
open PowerOwnerRelease (price)
set_option maxRecDepth 95000
set_option maxHeartbeats 140000000
set_option exponentiation.threshold 22000

variable {P : ℕ → Prop} {d x y N : ℕ}

def Back (W U : ℕ → ℕ) (k : ℕ) :=
  ∀ ⦃b⦄, Active W b → ∀ ⦃P⦄, Below W P b →
    ∃ v, Active U v ∧ Below U P v ∧ b ≤ 2^k*v

theorem join {W U V : ℕ → ℕ} {i j : ℕ} (a : Back W U i) (b : Back U V j) :
    Back W V (i+j) := by
  intro d act P low
  obtain ⟨c,h,l,p⟩:=a act low
  obtain ⟨v,g,q,r⟩:=b h l
  refine ⟨v,g,q,?_⟩
  rw [pow_add,Nat.mul_assoc]
  exact p.trans (Nat.mul_le_mul_left _ r)

open PowerRayPrice in
theorem ray (R : Plan) : Back (weight R) R.previous.cost 128 := by
  intro d act P low
  rcases chosen R d with e|⟨v,a,e⟩
  · refine ⟨d,(stay act e).flip.active,?_,Nat.le_mul_of_pos_left _ (by decide)⟩
    intro c p u lt
    apply low c p u
    apply strict
    rw [e]
    exact (ceiling R c).trans_lt (Nat.mul_lt_mul_of_pos_left lt (by decide))
  refine ⟨v,a.1,?_,a.2.2.2.le⟩
  intro c p u lt
  apply low c p u
  apply strict
  rw [e]
  apply (ceiling R c).trans_lt
  unfold M
  omega

open PowerDirectBid in
theorem direct : Back PowerHalfRank.rank price 72 := by
  intro d act P low
  change Active (weight PowerHalfRank.rule) d at act
  change Below (weight PowerHalfRank.rule) P d at low
  rcases chosen PowerHalfRank.rule d with e|⟨v,a,e⟩
  · refine ⟨d,(stay act e).flip.active,?_,Nat.le_mul_of_pos_left _ (by decide)⟩
    intro c p u lt
    apply low c p u
    apply strict
    rw [e]
    exact (ceiling _ c).trans_lt (Nat.mul_lt_mul_of_pos_left lt (by decide))
  refine ⟨v,a.1,?_,a.2.2.2.le⟩
  intro c p u lt
  apply low c p u
  apply strict
  rw [e]
  apply (ceiling _ c).trans_lt
  unfold M
  omega

theorem all_layers : Back PowerThirtySecondRank.rank price 584 := by
  have a : Back PowerQuarterRank.rank PowerHalfRank.rank 128 := ray PowerQuarterRank.push.plan
  have b : Back PowerEighthRank.rank PowerQuarterRank.rank 128 := ray PowerEighthRank.push.plan
  have c : Back PowerSixteenthRank.rank PowerEighthRank.rank 128 := ray PowerSixteenthRank.push.plan
  have e : Back PowerThirtySecondRank.rank PowerSixteenthRank.rank 128 :=
    ray PowerThirtySecondRank.push.plan
  exact join e (join c (join b (join a direct)))

theorem bound (c : ℕ) : price c ≤ 2^4096*c := by
  by_cases r : PowerOwnerTariff.Changed PowerOwnerRelease.Eligible c
  · rw [price,PowerOwnerTariff.raised r]
    exact Nat.mul_le_mul_right c (by decide +kernel)
  rw [price,PowerOwnerTariff.kept r]
  exact Row314GlobalLinearPrice.old_price c

theorem compare (inv : Inv P) (demand : PowerThirtySecondRank.Demand d)
    (low : Below PowerThirtySecondRank.rank P d) (room : 2^4700*N ≤ d)
    (xp : 0 < x) (xb : x ≤ N) (yp : 0 < y) (yb : y ≤ N) : P x ↔ P y := by
  obtain ⟨v,a,p,h⟩:=all_layers (PowerThirtySecondRank.exact_demand.mpr demand) low
  have enough : 2^4096*(196609*N) ≤ price v := by
    apply le_trans _ (PowerDirectBid.band a).1
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^584 by decide)
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right N (show 2^584*2^4096*196609 ≤ (2:ℕ)^4700 by decide +kernel)).trans
      (room.trans h)
  exact Row314GlobalLinearPrice.compare inv (fun _ => bound _) (by decide) enough p xp xb yp yb

#print axioms join
#print axioms ray
#print axioms direct
#print axioms all_layers
#print axioms bound
#print axioms compare
end CollatzConjecture.PowerHeightFloor
