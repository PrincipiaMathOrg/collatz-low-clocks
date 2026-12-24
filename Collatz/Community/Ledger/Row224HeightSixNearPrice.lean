import Collatz.Community.Ledger.EvenCoverActualParent

/-! # Price lemma for the row-224 height-6 helper

At `B = 244 + 288 k` with `56 + 72 k = 2^6 q`, the helper `n = 4 + 48 q = (3B+4)/16` is again a
row-224 value `244 + 288 k'`. Off the full-tariff window `2^19 ∣ 56+72k'`, `¬ 2^27 ∣ 56+72k'`,
`EvenCoverActualParent.W n ≤ 128000 n`, while every row-224 caller pays at least `60831 B`.
Since `16 n = 3 B + 4`, `128000 n < 60831 B`. This discharges `hW` in
`Row224HeightSixNearHalf.q224_height6_near`. Tariffs from n-f3a4c72348 section 2.
-/

namespace CollatzConjecture.Row224HeightSixNearPrice
open TriplingNineStackedThree
open private scale_bound special_value scaled224 from Collatz.Community.Ledger.ThreeLow224RankWindow
open private low224 high224 floor224 from Collatz.Community.Ledger.ThreeExtendedSkipRank

/-- Off the window `[19,27)`, a row-224 value costs at most `128000` per unit. -/
theorem helper_cap (k' : ℕ) (hk' : ¬(2 ^ 19 ∣ 56 + 72 * k' ∧ ¬2 ^ 27 ∣ 56 + 72 * k')) :
    EvenCoverActualParent.W (244 + 288 * k') ≤ 128000 * (244 + 288 * k') := by
  have old : ThreeExtendedSkipRank.W (244 + 288 * k') = residueRank (244 + 288 * k') := by
    by_cases lo : 2 ^ 19 ∣ 56 + 72 * k'
    · have hi : 2 ^ 27 ∣ 56 + 72 * k' := by
        by_contra hi
        exact hk' ⟨lo, hi⟩
      exact high224 k' hi
    · exact low224 k' lo
  have sb : ThreeLow224RankWindow.W 1 (244 + 288 * k') ≤
      1000 * 1 * ThreeExtendedSkipRank.W (244 + 288 * k') := scale_bound 1 _ le_rfl
  rw [old, residueRank_224] at sb
  clear hk' old
  show ThreeLow224RankWindow.W 1 (244 + 288 * k') ≤ _
  split at sb <;> omega

/-- Every row-224 caller pays at least `60831` per unit. -/
theorem caller_floor (k : ℕ) :
    60831 * (244 + 288 * k) ≤ EvenCoverActualParent.W (244 + 288 * k) := by
  show 60831 * (244 + 288 * k) ≤ ThreeLow224RankWindow.W 1 (244 + 288 * k)
  by_cases h39 : 2 ^ 39 ∣ 56 + 72 * k
  · exact le_of_eq (special_value 1 k h39).symm
  · have e := scaled224 1 k h39
    have fl := floor224 k
    rw [e]
    clear h39 e
    omega

/-- **Price lemma.** The height-6 helper `4 + 48 q` is ranked below its caller `244 + 288 k`. -/
theorem price (k q k' : ℕ) (hB : 56 + 72 * k = 2 ^ 6 * q) (hn : 4 + 48 * q = 244 + 288 * k')
    (hk' : ¬(2 ^ 19 ∣ 56 + 72 * k' ∧ ¬2 ^ 27 ∣ 56 + 72 * k')) :
    EvenCoverActualParent.W (4 + 48 * q) < EvenCoverActualParent.W (244 + 288 * k) := by
  have up := helper_cap k' hk'
  have lo := caller_floor k
  rw [← hn] at up
  rw [show (2 : ℕ) ^ 6 = 64 by norm_num] at hB
  clear hk'
  generalize EvenCoverActualParent.W (4 + 48 * q) = a at up ⊢
  generalize EvenCoverActualParent.W (244 + 288 * k) = b at lo ⊢
  omega

#print axioms price

end CollatzConjecture.Row224HeightSixNearPrice
