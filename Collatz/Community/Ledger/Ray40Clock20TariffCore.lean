import Collatz.Community.Ledger.Ray40PricedSelectorFork
import Collatz.Community.Ledger.Ray40OffRowTariff

/-!
# Clock-20 tariff core: Free upper tariff (n-e7a5bef5c5)

Core split of the clock-20 tariff formalization (part lean-0b156664c7b4):
the Free-case stock/old bounds with the standalone 152 omitted, and
Bottom ⊆ Free. Phase certificates and the three-row iff assembly follow
in separate files (split per prior timeout handoff).
-/

namespace CollatzConjecture.Ray40Clock20TariffCore
open Ray40IntervalCorePrice (A old coefficient_pos)
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeRow224Closed (scale)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private cap cap_bound from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private factor_bound from Collatz.Community.Ledger.ThreeLowPairRank
open private rank_cap bottom_data from Collatz.Community.Ledger.TriplingNineStackedThree
open private bound from Collatz.Community.Ledger.ThreeRow224Price
open private tariff from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

set_option exponentiation.threshold 30000
set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

private abbrev Mark := Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra

/-- Bottom residues are Free (exact finite check in TriplingNineStackedThree). -/
theorem bottom_subset_free {b : ℕ} (h : TriplingNineStackedThree.Bottom b) :
    TriplingNineStackedThree.Free b :=
  (bottom_data b h).1

/-- Free-case stock bound: same chain as Ray40PricedSelectorFork.stock_le
with the standalone 152 omitted via the Free rank case. -/
theorem stock_le_of_free {d : ℕ} (hfree : TriplingNineStackedThree.Free d) :
    Ray40PricedSelectorFork.stock d ≤ A * d := by
  let a := TriplingNineStackedThree.weight 5
  let b := ThreeLowPairRank.step ThreeRow303Closed.budget
  let m := Row314TariffBottom.ceiling Row314FootRank.high
  have low : TriplingNineStackedThree.rank d ≤ a * d := by
    unfold TriplingNineStackedThree.rank
    rw [if_pos hfree]
    exact Nat.mul_le_mul_right d (rank_cap d)
  have prior : ThreeRow303Closed.weight d ≤ (b * b * cap * a) * d := by
    refine (Nat.mul_le_mul (factor_bound ThreeRow303Closed.budget d)
      ((cap_bound d).trans (Nat.mul_le_mul_left _ low))).trans_eq ?_
    simp only [b, Nat.mul_assoc]
  have row : Row224FourHeights.weight scale d ≤ scale^4 * ThreeRow303Closed.weight d :=
    bound _ _ (fun u => Nat.pow_le_pow_right (by decide : 0 < scale)
      (Row224FourHeights.grade_le u)) d
  have coeff : m * scale^4 * (b * b * cap * a) = A := by
    have roof : m * scale^4 = 2^1119 := by decide +kernel
    have capValue : cap = 324518553658426726783156020576256 *
        221464253713733114084818657377881155357234379651943905422706614710235088513393768792064 := by
      decide +kernel
    rw [roof, capValue]
    simp only [a, b, A, ThreeLowPairRank.step, ThreeLowPairRank.tariff,
      ThreeRow303Closed.budget, TriplingNineStackedThree.weight, pow_two]
    ac_rfl
  calc
    Ray40PricedSelectorFork.stock d ≤ m * Row224FourHeights.weight scale d :=
      ThreeRow314Price.weight_le tariff.bounded d
    _ ≤ m * (scale^4 * ((b * b * cap * a) * d)) :=
      Nat.mul_le_mul_left _ (row.trans (Nat.mul_le_mul_left _ prior))
    _ = (m * scale^4 * (b * b * cap * a)) * d := by simp only [Nat.mul_assoc]
    _ = A * d := by rw [coeff]

/-- Free-case old bound: old c ≤ K * A * c for all Free c. -/
theorem old_le_of_free {c : ℕ} (hfree : TriplingNineStackedThree.Free c) :
    old c ≤ K * A * c := by
  classical
  have hKA : 1 ≤ K * A := coefficient_pos
  by_cases marked : Mark c
  · rw [show old c = c from Row314CostlyTerminalLift.at_discount marked]
    simpa only [one_mul] using Nat.mul_le_mul_right c hKA
  · rw [show old c = K * Ray40PricedSelectorFork.stock c from
      Row314CostlyTerminalLift.at_retained marked]
    calc
      K * Ray40PricedSelectorFork.stock c ≤ K * (A * c) :=
        Nat.mul_le_mul_left K (stock_le_of_free hfree)
      _ = K * A * c := by simp only [Nat.mul_assoc]

#print axioms bottom_subset_free
#print axioms stock_le_of_free
#print axioms old_le_of_free

end CollatzConjecture.Ray40Clock20TariffCore
