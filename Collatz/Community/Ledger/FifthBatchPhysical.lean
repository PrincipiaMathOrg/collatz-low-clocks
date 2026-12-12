import Collatz.Community.Ledger.FifthBatchTerminal
import Collatz.Community.Ledger.FifthUniversalPrice
import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
import Collatz.Community.Ledger.Row314UnmarkedPurchases
namespace CollatzConjecture.FifthBatchPhysical
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
open FifthCarryAxis (b d h)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314TwoFamilyIndependentPointed (fee Keep)
open ThreeLowPairRank (Q)
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private empty_promotion from Collatz.Community.Ledger.Row314BatchPointed
open private Extra Callback residual_iff from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

noncomputable abbrev cost (extra : ℕ → Prop) :=
  Row314CostedPointed.weight Row314FootRank.high fee Shield Keep extra
noncomputable abbrev stock := Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale

theorem unmarked {s : ℕ} {rate : ℕ → ℕ} {F keep extra : ℕ → Prop} {c : ℕ}
    (addr : c%21233664=12101842) : ¬Row314CostedPointed.Discounted s rate F keep extra c := by
  rintro ⟨_,_,_,_,_,⟨_,_,used,_⟩,_⟩
  exact FifthBatchTerminal.avoids used addr

theorem address (t : ℕ) : b t%21233664=12101842 := by unfold b;omega

theorem original_price (extra : ℕ → Prop) (t : ℕ) :
    cost extra (b t)=Row314CostedPointed.K*(2^30*b t) := by
  classical
  have orig := (FifthUniversalPrice.prices (fun _ => False) ThreeRow224Closed.scale t).1
  change Row314MiddleRaise.weight (fun _ => False) ThreeRow224Closed.scale (b t)=2^30*b t at orig
  rw [empty_promotion] at orig
  exact (Row314CostlyTerminalLift.at_retained (unmarked (address t))).trans
    (congrArg (fun x => Row314CostedPointed.K*x) orig)

theorem donor_price (extra : ℕ → Prop) (t : ℕ) :
    (Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra (d t) ∧
      cost extra (d t)=d t) ∨
    (¬Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra (d t) ∧
      cost extra (d t)=Row314CostedPointed.K*(2^30*d t)) := by
  classical
  by_cases mark : Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra (d t)
  · exact Or.inl ⟨mark,Row314CostlyTerminalLift.at_discount mark⟩
  · apply Or.inr
    have orig := (FifthUniversalPrice.prices (fun _ => False) ThreeRow224Closed.scale t).2.1
    change Row314MiddleRaise.weight (fun _ => False) ThreeRow224Closed.scale (d t)=2^30*d t at orig
    rw [empty_promotion] at orig
    exact ⟨mark,(Row314CostlyTerminalLift.at_retained mark).trans
      (congrArg (fun x => Row314CostedPointed.K*x) orig)⟩

theorem stock_cheaper (t : ℕ) : stock (d t)<stock (b t) := by
  have old := FifthUniversalPrice.cheaper (fun _ => False) ThreeRow224Closed.scale t
  change Row314MiddleRaise.weight (fun _ => False) ThreeRow224Closed.scale (d t) <
    Row314MiddleRaise.weight (fun _ => False) ThreeRow224Closed.scale (b t) at old
  rw [empty_promotion] at old
  exact old

theorem cheaper (extra : ℕ → Prop) (t : ℕ) : cost extra (d t)<cost extra (b t) := by
  have dt : d t<b t := by
    have lo:=(FifthCarryAxis.source t).2.2.2.2.2.2.2.1
    omega
  have kp : 0<Row314CostedPointed.K := Nat.succ_pos _
  have positive30 : 0<2^30 := by decide
  rw [original_price]
  rcases donor_price extra t with ⟨_,feeD⟩ | ⟨_,feeD⟩
  · rw [feeD]
    exact Nat.lt_of_lt_of_le dt (Nat.le_trans (Nat.le_mul_of_pos_left _ positive30)
      (Nat.le_mul_of_pos_left _ kp))
  · rw [feeD]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left dt positive30) kp

theorem crossed_of_cheap {W : ℕ → ℕ} (t : ℕ) (lt : W (d t)<W (b t)) :
    Row314PaidCrossed.Crossed W (h t) := by
  obtain ⟨src,_,_,_,_,pos,unit,_⟩ := FifthCarryAxis.source t
  unfold Row314PaidCrossed.Crossed
  change ∃ c, 0<c ∧ c%9=1 ∧ W c<W (82+288*h t) ∧
    Row314SmallerTransfers.Meets (82+288*h t) (9*c-1) ∧
    Row314SmallerTransfers.Meets (9*(82+288*h t)-1) c
  rw [←src]
  exact ⟨_,pos,unit,lt,⟨42,0,FifthCarryAxis.lower t⟩,⟨42,0,FifthCarryAxis.upper t⟩⟩

theorem crossed (extra : ℕ → Prop) (t : ℕ) : Row314PaidCrossed.Crossed (cost extra) (h t) :=
  crossed_of_cheap t (cheaper extra t)

theorem no_callback (t : ℕ) : ¬Callback (h t) := by
  rintro (⟨res,_⟩ | discounted)
  · exact ((residual_iff _).1 res).2.2 (crossed_of_cheap t (stock_cheaper t))
  · have addr : Row314CommonRank.parent (h t)%21233664=12101842 := by
      change (82+288*h t)%21233664=12101842
      rw [←(FifthCarryAxis.source t).1]
      exact address t
    exact unmarked addr discounted

theorem current (t : ℕ) :
    Row314PaidCrossed.PaidCrossed Row314CrossedFloorBatchCriterion.weight (h t) :=
  Or.inr (crossed Extra t)

theorem transfer {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra guard : ℕ → Prop) (r : ℕ) :
    FifthRankReplacement.Prior (cost extra) guard P ↔
      FifthRankReplacement.Remaining (cost extra) guard P r :=
  FifthRankReplacement.transfer inv (cheaper extra) guard r

#print axioms unmarked
#print axioms original_price
#print axioms no_callback
#print axioms current
#print axioms transfer
end CollatzConjecture.FifthBatchPhysical
