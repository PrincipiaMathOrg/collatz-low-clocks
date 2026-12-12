import Collatz.Community.Ledger.EvenCoverActualParent
namespace CollatzConjecture.EvenCoverStrictPrice
open Function TriplingNineStackedThree EvenCoverActualParent
open private cap_rank off_rank from Collatz.Community.Ledger.ThreeLow224RankWindow

/-- A specific even-index parent required by the bounded even-index lemma
fails the *actual* strict helper price. The proof compares both actual W
values and does not infer failure from an upper estimate of the helper. -/
theorem blocked_helper {B x : ℕ} (bot : Bottom B) (px : 0<x) (room : B ≤ 2^28*x) :
    let c:=10+288*x
    0<c ∧ c%9=1 ∧ c<196609*x ∧ W B<W c := by
  let c:=10+288*x
  have off : ¬Bottom c := by unfold Bottom;dsimp [c];omega
  have expensive : weight 5*c ≤ rank c := by
    unfold rank
    split
    · have row : c%144=10 := by dsimp [c];omega
      simp [tier,row]
    · have l : c ≤ 152*c := by omega
      exact Nat.mul_le_mul_left _ l
  have gt : B < weight 5*c := by
    have base:=Nat.mul_le_mul_right x (by decide +kernel : (2:ℕ)^28 ≤ weight 5)
    have small : x<c := by dsimp [c];omega
    exact (room.trans base).trans_lt (Nat.mul_lt_mul_of_pos_left small (by decide : 0<weight 5))
  have large:=off_rank 1 c off
  have cap:=cap_rank 1 B (by decide)
  rw [ThreeOriginalPrices.rank_bottom B bot] at cap
  refine ⟨by omega,by omega,by omega,?_⟩
  change W B < W c
  rw [show W c=(2097152000*1)*rank c from large]
  exact cap.trans_lt (Nat.mul_lt_mul_of_pos_left (gt.trans_le expensive) (by decide))

#print axioms blocked_helper
end CollatzConjecture.EvenCoverStrictPrice
