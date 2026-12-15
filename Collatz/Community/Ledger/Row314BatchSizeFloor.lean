import Collatz.Community.Ledger.HelperWalkNodup

/-!
# Unconditional size floor at the Batch buyer weight

Proves `c ≤ Row314BatchPointed.weight c` unconditionally for all `c : ℕ` (and specifically for
`0 < c`, `c % 9 = 1`), and instantiates `HelperWalkNodup.batch_helpers` with this floor.

Every tier down the rank stack scales positively above `id`:
1. `Discounted c`: `Row314CostlyTerminalLift.at_discount` gives `weight c = c`.
2. `¬ Discounted c`: `at_retained` scales `ThreeRow314Price.weight` by `Row314CostedPointed.K > 0`.
3. `ThreeRow314Price.weight`: either `fee c * c` (`0 < fee c`) or `ceiling * Row224FourHeights.weight`.
4. `Row224FourHeights.weight`: either `L^(grade c) * c` or `L^4 * ThreeRow303Closed.weight`.
5. `ThreeRow303Closed.weight`: `factor * ThreeHeightSixRank.W`, above `c` via `earlier_floor` on
   bottom callers and `cap * TriplingNineStackedThree.rank c` off-bottom.
-/

namespace CollatzConjecture.Row314BatchSizeFloor

open TriplingNineStackedThree
open ThreeRow224Price (Live)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TariffBottom (ceiling)
open Row314CostedPointed (Discounted K)
open Row314CostlyTerminalLift (at_discount at_retained)
open private tariff positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private cap off_price earlier_floor from Collatz.Community.Ledger.ThreeHeightSixFullRank

private theorem tripling_weight_pos : ∀ k : ℕ, 0 < TriplingNineStackedThree.weight k
  | 0 | 1 | 2 | 3 | 4 | 5 => by decide
  | _ + 6 => by simp [TriplingNineStackedThree.weight]

/-- Every natural number is bounded above by its baseline `TriplingNineStackedThree.rank`. -/
theorem id_le_tripling_rank (c : ℕ) : c ≤ TriplingNineStackedThree.rank c := by
  unfold TriplingNineStackedThree.rank
  split_ifs
  · exact Nat.le_mul_of_pos_left c (tripling_weight_pos _)
  · have hw := tripling_weight_pos 5
    nlinarith

private theorem id_le_heightSix_W (c : ℕ) : c ≤ ThreeHeightSixRank.W c := by
  by_cases hb : Bottom c
  · have h81 : 81 * c ≤ ThreeCompanionSevenRank.W c := earlier_floor c hb
    have hcomp : c ≤ ThreeCompanionSevenRank.W c := by omega
    have hK : 0 < ThreeCompanionSevenRank.K := by
      change 0 < (324518553658426726783156020576256 : ℕ)
      omega
    unfold ThreeHeightSixRank.W
    split_ifs
    · exact hcomp
    · exact hcomp.trans (Nat.le_mul_of_pos_left _ hK)
  · rw [off_price c hb]
    have hK : 0 < ThreeCompanionSevenRank.K := by
      change 0 < (324518553658426726783156020576256 : ℕ)
      omega
    have hcap : 0 < cap := Nat.mul_pos hK (by norm_num)
    exact (id_le_tripling_rank c).trans (Nat.le_mul_of_pos_left _ hcap)

private theorem id_le_row303_weight (c : ℕ) : c ≤ ThreeRow303Closed.weight c := by
  classical
  have hpos : 0 < ThreeLowPairRank.factor ThreeRow303Closed.budget c := by
    unfold ThreeLowPairRank.factor
    split_ifs <;> decide
  rw [ThreeRow303Closed.weight, ThreeLowPairRank.W]
  exact (id_le_heightSix_W c).trans (Nat.le_mul_of_pos_left _ hpos)

private theorem id_le_row224_weight (c : ℕ) : c ≤ Row224FourHeights.weight ThreeRow224Closed.scale c := by
  classical
  have hL : 0 < ThreeRow224Closed.scale := by decide +kernel
  unfold Row224FourHeights.weight ThreeRow224Price.W
  split_ifs
  · exact Nat.le_mul_of_pos_left c (pow_pos hL _)
  · exact (id_le_row303_weight c).trans (Nat.le_mul_of_pos_left _ (pow_pos hL _))

private theorem id_le_row314_price_weight (c : ℕ) :
    c ≤ ThreeRow314Price.weight ThreeRow224Closed.scale fee (ceiling Row314FootRank.high) c := by
  by_cases act : Live c ∧ c % 288 = 82
  · rw [ThreeRow314Price.at_open314 act.1 act.2]
    exact Nat.le_mul_of_pos_left c (positive c)
  · rw [ThreeRow314Price.at_protected act]
    have hC : 0 < ceiling Row314FootRank.high := Nat.mul_pos tariff.positive (by decide)
    exact (id_le_row224_weight c).trans (Nat.le_mul_of_pos_left _ hC)

private noncomputable local instance :
    DecidablePred (Discounted Row314FootRank.high fee Shield Keep Row314BatchPointed.Extra) :=
  fun _ => Classical.propDecidable _

/-- Pointwise identity floor at `Row314BatchPointed.weight`. -/
theorem floor_all (c : ℕ) : c ≤ Row314BatchPointed.weight c := by
  by_cases disc : Discounted Row314FootRank.high fee Shield Keep Row314BatchPointed.Extra c
  · rw [Row314BatchPointed.weight, Row314CostedPointed.weight, at_discount disc]
  · rw [Row314BatchPointed.weight, Row314CostedPointed.weight, at_retained disc]
    exact (id_le_row314_price_weight c).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-- Size floor `c ≤ Row314BatchPointed.weight c` for every unit-residue positive helper. -/
theorem floor : ∀ c, 0 < c → c % 9 = 1 → c ≤ Row314BatchPointed.weight c :=
  fun c _ _ => floor_all c

/-- Unconditional distinct-helper reduction and length bound `(weight b + 7) / 9` at every Batch
buyer `b`. -/
theorem batch_helpers (b : ℕ) {x y : ℕ} {l : List (ℕ × Bool)} (w : HelperWalkNodup.HelperWalk x y l)
    (elig : ∀ e ∈ l, 0 < e.1 ∧ e.1 % 9 = 1 ∧
      Row314BatchPointed.weight e.1 < Row314BatchPointed.weight b) :
    ∃ l', HelperWalkNodup.HelperWalk x y l' ∧ (l'.map Prod.fst).Nodup ∧ l' ⊆ l ∧
      (∀ e ∈ l', 0 < e.1 ∧ e.1 % 9 = 1 ∧
        Row314BatchPointed.weight e.1 < Row314BatchPointed.weight b) ∧
      l'.length ≤ (Row314BatchPointed.weight b + 7) / 9 :=
  HelperWalkNodup.batch_helpers floor b w elig

#print axioms id_le_tripling_rank
#print axioms floor_all
#print axioms floor
#print axioms batch_helpers

end CollatzConjecture.Row314BatchSizeFloor
