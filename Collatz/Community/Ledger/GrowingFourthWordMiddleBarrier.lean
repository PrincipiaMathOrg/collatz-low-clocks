import Collatz.Community.Ledger.Row314MiddleFootprints

namespace CollatzConjecture.GrowingFourthWordMiddleBarrier
open ThreeRow224Price (Live)
open TriplingNineStackedThree (Bottom rank)
open private cap off_price from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private factor_old old_floor from Collatz.Community.Ledger.ThreeLowPairRank
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

private theorem factor_pos : 1 < ThreeLowPairRank.step ThreeRow303Closed.budget *
    ThreeLowPairRank.step ThreeRow303Closed.budget := by decide +kernel

private theorem rank_floor (n : ℕ) : n ≤ rank n := by
  unfold rank
  split
  · have hp : 0<TriplingNineStackedThree.weight (TriplingNineStackedThree.tier n) := by
      unfold TriplingNineStackedThree.tier
      split_ifs <;> decide
    exact Nat.le_mul_of_pos_left _ hp
  · have h : n ≤ 152*n := Nat.le_mul_of_pos_left _ (by decide)
    exact h.trans (Nat.le_mul_of_pos_left _ (by decide))

theorem gate_old_floor {d : ℕ} (row : d%288=10) (pos : 0<d) : d<ThreeRow303Closed.weight d := by
  have no : ¬Bottom d := by unfold Bottom; omega
  have cheap : ¬ThreeCompanionSevenRank.Cheap7 d := by
    rintro (⟨a,_⟩|⟨a,_,_,_⟩|⟨a,_,_,_⟩) <;> omega
  have format : ThreeRow303Closed.weight d =
      (ThreeLowPairRank.step ThreeRow303Closed.budget*ThreeLowPairRank.step ThreeRow303Closed.budget) *
        (cap*rank d) := by
    unfold ThreeRow303Closed.weight ThreeLowPairRank.W
    rw [factor_old _ _ (Or.inl cheap), off_price d no]
  have lower : d≤cap*rank d := (rank_floor d).trans (Nat.le_mul_of_pos_left _ (by decide +kernel))
  rw [format]
  calc
    d = 1*d := (one_mul _).symm
    _ < _ * d := Nat.mul_lt_mul_of_pos_right factor_pos pos
    _ ≤ _ := Nat.mul_le_mul_left _ lower

theorem parent_old_floor {b : ℕ} (row : b%288=91) (pos : 0<b) : b<ThreeRow303Closed.weight b := by
  have physical : Bottom b := Or.inr (Or.inl (by omega))
  have lower := old_floor b physical
  classical
  have factor : ThreeLowPairRank.factor ThreeRow303Closed.budget b =
      ThreeLowPairRank.step ThreeRow303Closed.budget*ThreeLowPairRank.step ThreeRow303Closed.budget := by
    unfold ThreeLowPairRank.factor
    split
    · rename_i hit
      exact False.elim (hit.2.2 row)
    · rfl
  unfold ThreeRow303Closed.weight ThreeLowPairRank.W
  rw [factor]
  calc
    b = 1*b := (one_mul _).symm
    _ < _ * b := Nat.mul_lt_mul_of_pos_right factor_pos pos
    _ ≤ _ := Nat.mul_le_mul_left _ lower

/-- A direct helper outside the live rows cannot be bought at this physical size. -/
theorem old_helper_dearer {L b x : ℕ} (lp : 0<L) (live : Live b) (row : b%288=82)
    (outside : ¬Live x) (old : x<ThreeRow303Closed.weight x) (size : b≤L^4*x) :
    Row314MiddleFootprints.weight L b<Row314MiddleFootprints.weight L x := by
  let S := Row314TariffBottom.ceiling Row314FootRank.high
  have tariff := Row314MiddleRaise.protected_tariff Row314MiddleFootprints.Allowed
  have s : 0<S := by unfold S; decide +kernel
  have bh : Row314MiddleFootprints.weight L b=Row314MiddleRaise.price Row314MiddleFootprints.Allowed b*b :=
    ThreeRow314Price.at_open314 live row
  have xh : Row314MiddleFootprints.weight L x=(S*L^4)*ThreeRow303Closed.weight x := by
    change ThreeRow224Price.W _ (S*L^4) x=_
    unfold ThreeRow224Price.W
    rw [ite_eq_right outside]
  rw [bh,xh]
  calc
    _ ≤ S*b := Nat.mul_le_mul_right _ (tariff.bounded _)
    _ ≤ S*(L^4*x) := Nat.mul_le_mul_left _ size
    _ = (S*L^4)*x := (Nat.mul_assoc ..).symm
    _ < _ := Nat.mul_lt_mul_of_pos_left old (Nat.mul_pos s (Nat.pow_pos lp))

theorem physical_helper_dearer {L b x : ℕ} (lp : 0<L) (live : Live b) (row : b%288=82)
    (position : x%288=10 ∨ x%288=91) (pos : 0<x) (size : b≤L^4*x) :
    Row314MiddleFootprints.weight L b<Row314MiddleFootprints.weight L x := by
  apply old_helper_dearer lp live row _ _ size
  · intro on
    rcases on.2 with h|h <;> rcases position with h'|h' <;> omega
  exact position.elim (fun h=>gate_old_floor h pos) (fun h=>parent_old_floor h pos)

#print axioms gate_old_floor
#print axioms parent_old_floor
#print axioms old_helper_dearer
#print axioms physical_helper_dearer
end CollatzConjecture.GrowingFourthWordMiddleBarrier
