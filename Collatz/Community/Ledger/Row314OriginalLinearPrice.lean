import Collatz.Community.Ledger.Row314CriticalOriginal

namespace CollatzConjecture.Row314OriginalLinearPrice

open private rank_cap from Collatz.Community.Ledger.TriplingNineStackedThree
open private cap cap_bound from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private factor_bound from Collatz.Community.Ledger.ThreeLowPairRank
open private bound from Collatz.Community.Ledger.ThreeRow224Price
open private tariff positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private Discounted stock from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option autoImplicit false
set_option exponentiation.threshold 4096
set_option maxRecDepth 40000
set_option maxHeartbeats 1000000

private abbrev C := Row314TariffBottom.ceiling Row314FootRank.high
private abbrev L := ThreeRow224Closed.scale
private abbrev s := ThreeLowPairRank.step ThreeRow303Closed.budget
private abbrev m := TriplingNineStackedThree.weight 5 * 152

/-- A uniform pointwise upper coefficient for the original, terminal-repriced rank. -/
def coefficient : ℕ := Row314CostedPointed.K * (C * (L^4 * ((s*s) * (cap*m))))

private theorem rank_le (c : ℕ) : TriplingNineStackedThree.rank c ≤ m*c := by
  unfold TriplingNineStackedThree.rank
  split
  · exact Nat.mul_le_mul_right c ((rank_cap c).trans
      (Nat.le_mul_of_pos_right _ (by decide : 0 < 152)))
  · exact (Nat.mul_assoc (TriplingNineStackedThree.weight 5) 152 c).symm.le

/-- Composing scalar coefficients without simplifying either weight or its support. -/
private theorem chain {v w c A B : ℕ} (p : v ≤ A*w) (q : w ≤ B*c) :
    v ≤ (A*B)*c :=
  (p.trans (Nat.mul_le_mul_left A q)).trans_eq (Nat.mul_assoc A B c).symm

private theorem height_le (c : ℕ) : ThreeHeightSixRank.W c ≤ (cap*m)*c :=
  chain (A := cap) (B := m) (cap_bound c) (rank_le c)

private theorem low_le (c : ℕ) : ThreeRow303Closed.weight c ≤ ((s*s)*(cap*m))*c := by
  have p : ThreeRow303Closed.weight c ≤ (s*s)*ThreeHeightSixRank.W c :=
    Nat.mul_le_mul_right (ThreeHeightSixRank.W c) (factor_bound ThreeRow303Closed.budget c)
  exact chain (A := s*s) (B := cap*m) p (height_le c)

private theorem row_le (c : ℕ) : Row224FourHeights.weight L c ≤
    (L^4*((s*s)*(cap*m)))*c := by
  have hg (b : ℕ) : L^(Row224FourHeights.grade b) ≤ L^4 :=
    Nat.pow_le_pow_right (by decide : 0 < L) (Row224FourHeights.grade_le b)
  have p : Row224FourHeights.weight L c ≤ L^4*ThreeRow303Closed.weight c :=
    bound (fun b => L^(Row224FourHeights.grade b)) (L^4) hg c
  exact chain (A := L^4) (B := (s*s)*(cap*m)) p (low_le c)

private theorem stock_le (c : ℕ) : stock c ≤ (C*(L^4*((s*s)*(cap*m))))*c := by
  have p : stock c ≤ C*Row224FourHeights.weight L c :=
    ThreeRow314Price.weight_le (L := L) (price := Row314TwoFamilyIndependentPointed.fee)
      (multiplier := C) tariff.bounded c
  exact chain (A := C) (B := L^4*((s*s)*(cap*m))) p (row_le c)

theorem old_le (c : ℕ) : Row314CriticalOriginal.old c ≤ coefficient*c := by
  classical
  by_cases hit : Discounted c
  · have hd : Row314CriticalOriginal.old c = c := Row314CostlyTerminalLift.at_discount hit
    exact hd.le.trans (Nat.le_mul_of_pos_left c (by decide +kernel : 0 < coefficient))
  · have hr : Row314CriticalOriginal.old c = Row314CostedPointed.K * stock c :=
      Row314CostlyTerminalLift.at_retained hit
    exact chain (A := Row314CostedPointed.K) (B := C*(L^4*((s*s)*(cap*m))))
      hr.le (stock_le c)

theorem original_bound (c : ℕ) : Row314CriticalOriginal.old c ≤ 2^2121*c :=
  (old_le c).trans (Nat.mul_le_mul_right c (by decide +kernel : coefficient ≤ 2^2121))

theorem below_funds {P : ℕ → Prop} {b c : ℕ}
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P b)
    (pos : 0 < c) (row : c % 9 = 1)
    (budget : 2^2121*c < Row314CriticalOriginal.old b) : ThreeLowPairRank.Q P c :=
  below c pos row ((original_bound c).trans_lt budget)

#print axioms old_le
#print axioms original_bound
#print axioms below_funds

end CollatzConjecture.Row314OriginalLinearPrice
