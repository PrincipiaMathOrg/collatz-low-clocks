import Collatz.Community.Ledger.PureGradeNineteen
import Collatz.Community.Ledger.Zero81LiveClasses
namespace CollatzConjecture.PureGradePayment
open Zero81HeightThreeCells (Cell B C physical)
open Zero81RankPurchases (Safe successorPrice floor)
open PureGradeReversal
open TriplingNineStackedThree
set_option maxHeartbeats 1400000

theorem original {w : Cell} (ok : good w=true) {P : ℕ→Prop}
    (inv : ∀ n,P n↔P (shortcutStep n)) (n : ℕ)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B w n)) :
    P (B w n)↔P (9*B w n-1) := by
  obtain ⟨pos,small,unit,dc,bc⟩:=values ok n
  apply transfer ok inv n
  apply below _ pos unit
  rw [MersenneAdjacentPrice.exact_fee dc,MersenneAdjacentPrice.exact_fee bc]
  exact Nat.mul_lt_mul_of_pos_left small (by decide)

theorem successor {w : Cell} (ok : good w=true) {P : ℕ→Prop}
    (inv : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) (safe : Safe (C w n))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (B w n)) :
    P (B w n)↔P (9*B w n-1) := by
  obtain ⟨pos,small,unit,_,_⟩:=values ok n
  obtain ⟨_,_,_,_,base,step,_⟩:=of_decide_eq_true ok
  have ds : w.dc*n%1152=0 := by rw [Nat.mul_mod,step];simp
  have phase : C w n%1152=w.c%1152 := by unfold C;rw [Nat.add_mod,ds];simp
  have bot : Bottom (B w n) := Or.inl (by rw [physical];omega)
  apply transfer ok inv n
  apply below _ pos unit
  rw [successorPrice _ (phase ▸ base) safe]
  exact (Nat.mul_lt_mul_of_pos_left small (by decide : 0<81)).trans_le (floor _ bot)

def Removed (x : ℕ) : Prop := ∃ w n,good w=true ∧ x=B w n ∧ Safe (C w n)
open PureGradeNineteen

theorem full (side : Bool) (n : ℕ) :
    Removed (244+576*((if side then 252552 else 382719)+531441*n)) := by
  refine ⟨entry side,n,checked side,?_,Zero81LiveClasses.safe_of_residue _ (clean side n)⟩
  rw [physical];cases side <;> rfl

theorem pure (side : Bool) (u : ℕ) {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) :
    let b:=2^(812+66*index side u)-12
    Removed b ∧
    (TriplingAgreementBelowWith EvenCoverActualParent.W P b → (P b↔P (9*b-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P b → (P b↔P (9*b-1))) := by
  obtain ⟨n,e⟩:=PureGradeNineteen.lift side u
  have safe:=Zero81LiveClasses.safe_of_residue _ (clean side n)
  dsimp only
  rw [e]
  exact ⟨⟨entry side,n,checked side,rfl,safe⟩,original (checked side) inv n,successor (checked side) inv n safe⟩
#print axioms original
#print axioms successor
#print axioms full
#print axioms pure
end CollatzConjecture.PureGradePayment
