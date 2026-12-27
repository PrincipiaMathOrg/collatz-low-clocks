import Mathlib
import Collatz.Community.Ledger.CycleBlockAffine

/-!
# The balanced-block bound for closed Collatz words

Part lean-28a7b5c13476, last item of n-c320e555a9. A block has `L` ones and
then the drops `ds` (each at least `2`), with `t = ds.length`, `B = ds.sum`,
`k = L + t` and `s = L + B`. Its ratio is `T = F ds / (U * 3 ^ k)`, where `U ≥ 1`
is the odd part of `y + 1` (`CycleBlockAffine.valuation_block`), which is the
term `2 ^ (L + 1) * F / (3 ^ k * (y + 1))` of `CycleBlockAffine.product_identity_blocks`.

* `two_length_le_sum`: drops at least `2` give `2 * t ≤ B`.
* `three_sum_le`: with balance `3 * s ≤ 5 * k` this forces `t ≤ 2 * L` and `3 * B ≤ 4 * k`.
* `ratio_lt`: `T < 2 ^ B / 3 ^ k` (from `CycleBlockAffine.F_lt` and `U ≥ 1`).
* `balanced_cube_lt`: `T ^ 3 < (16 / 27) ^ k`.
* `balanced_block_lt`: the same in the product-identity form, given `2 ^ (L + 1) ≤ y + 1`.

The constant is sharp: at `t = 2 * L` with all drops `2` and `U = 1`,
`T ^ 3 / (16 / 27) ^ k` tends to `1`.
-/

namespace CollatzConjecture.CycleBalancedBlock
open CycleBlockAffine (F F_lt F_nonneg)

theorem two_length_le_sum : ∀ ds : List ℕ, (∀ b ∈ ds, 2 ≤ b) → 2 * ds.length ≤ ds.sum
  | [], _ => by simp
  | b :: bs, h => by
    have hb := h b (by simp)
    have ih := two_length_le_sum bs (fun c hc => h c (List.mem_cons_of_mem _ hc))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- Balance and drops at least `2` give `3 * B ≤ 4 * k`. -/
theorem three_sum_le (L : ℕ) (ds : List ℕ) (hd : ∀ b ∈ ds, 2 ≤ b)
    (bal : 3 * (L + ds.sum) ≤ 5 * (L + ds.length)) : 3 * ds.sum ≤ 4 * (L + ds.length) := by
  have := two_length_le_sum ds hd
  omega

/-- The same hypotheses force at least half as many ones as drops. -/
theorem length_le_two_mul (L : ℕ) (ds : List ℕ) (hd : ∀ b ∈ ds, 2 ≤ b)
    (bal : 3 * (L + ds.sum) ≤ 5 * (L + ds.length)) : ds.length ≤ 2 * L := by
  have := two_length_le_sum ds hd
  omega

theorem ratio_nonneg (L : ℕ) (ds : List ℕ) {U : ℚ} (hU : 1 ≤ U) :
    0 ≤ (F ds : ℚ) / (U * 3 ^ (L + ds.length)) :=
  div_nonneg (by exact_mod_cast F_nonneg ds) (by positivity)

/-- `T < 2 ^ B / 3 ^ k`. -/
theorem ratio_lt (L : ℕ) (ds : List ℕ) (hd : ∀ b ∈ ds, 2 ≤ b) {U : ℚ} (hU : 1 ≤ U) :
    (F ds : ℚ) / (U * 3 ^ (L + ds.length)) < 2 ^ ds.sum / 3 ^ (L + ds.length) := by
  have hF : (F ds : ℚ) < 2 ^ ds.sum := by exact_mod_cast F_lt ds hd
  have h0 : (0 : ℚ) ≤ F ds := by exact_mod_cast F_nonneg ds
  have h3 : (0 : ℚ) < 3 ^ (L + ds.length) := by positivity
  have h2 : (0 : ℚ) < 2 ^ ds.sum := by positivity
  rw [div_lt_div_iff₀ (by positivity) h3]
  have a : (F ds : ℚ) * 3 ^ (L + ds.length) < 2 ^ ds.sum * 3 ^ (L + ds.length) :=
    mul_lt_mul_of_pos_right hF h3
  have b : (2 : ℚ) ^ ds.sum * 3 ^ (L + ds.length) * 1 ≤ 2 ^ ds.sum * 3 ^ (L + ds.length) * U :=
    mul_le_mul_of_nonneg_left hU (by positivity)
  nlinarith

/-- **Balanced-block bound** `T ^ 3 < (16 / 27) ^ k`. -/
theorem balanced_cube_lt (L : ℕ) (ds : List ℕ) (hd : ∀ b ∈ ds, 2 ≤ b) {U : ℚ} (hU : 1 ≤ U)
    (bal : 3 * (L + ds.sum) ≤ 5 * (L + ds.length)) :
    ((F ds : ℚ) / (U * 3 ^ (L + ds.length))) ^ 3 < (16 / 27 : ℚ) ^ (L + ds.length) := by
  have hB := three_sum_le L ds hd bal
  have hT := ratio_lt L ds hd hU
  have hT0 := ratio_nonneg L ds (U := U) hU
  calc ((F ds : ℚ) / (U * 3 ^ (L + ds.length))) ^ 3
      < ((2 : ℚ) ^ ds.sum / 3 ^ (L + ds.length)) ^ 3 :=
        pow_lt_pow_left₀ hT hT0 (by norm_num)
    _ = (2 : ℚ) ^ (3 * ds.sum) / 27 ^ (L + ds.length) := by
        rw [div_pow, ← pow_mul, ← pow_mul, show (27 : ℚ) = 3 ^ 3 by norm_num, ← pow_mul]
        ring_nf
    _ ≤ (2 : ℚ) ^ (4 * (L + ds.length)) / 27 ^ (L + ds.length) := by
        gcongr
        · norm_num
    _ = (16 / 27 : ℚ) ^ (L + ds.length) := by
        rw [div_pow, pow_mul]
        norm_num

/-- The bound in the form of the product identity: the block term
`2 ^ (L + 1) * F / (3 ^ k * (y + 1))`, with `2 ^ (L + 1) ≤ y + 1`. -/
theorem balanced_block_lt (L : ℕ) (ds : List ℕ) (hd : ∀ b ∈ ds, 2 ≤ b) (y : ℤ)
    (hy : (2 : ℤ) ^ (L + 1) ≤ y + 1) (bal : 3 * (L + ds.sum) ≤ 5 * (L + ds.length)) :
    ((2 ^ (L + 1) * (F ds : ℚ)) / (3 ^ (L + ds.length) * ((y : ℚ) + 1))) ^ 3 <
      (16 / 27 : ℚ) ^ (L + ds.length) := by
  have hy' : (2 : ℚ) ^ (L + 1) ≤ (y : ℚ) + 1 := by exact_mod_cast hy
  have hp : (0 : ℚ) < 2 ^ (L + 1) := by positivity
  have hU : 1 ≤ ((y : ℚ) + 1) / 2 ^ (L + 1) := by rw [le_div_iff₀ hp]; linarith
  have e : (2 ^ (L + 1) * (F ds : ℚ)) / (3 ^ (L + ds.length) * ((y : ℚ) + 1)) =
      (F ds : ℚ) / (((y : ℚ) + 1) / 2 ^ (L + 1) * 3 ^ (L + ds.length)) := by
    have hy0 : (0 : ℚ) < (y : ℚ) + 1 := lt_of_lt_of_le hp hy'
    field_simp
  rw [e]
  exact balanced_cube_lt L ds hd hU bal

/-- A block start with a positive `y + 1` divisible by `2 ^ (L + 1)` (as given by
`CycleBlockAffine.valuation_block`) satisfies the hypothesis of `balanced_block_lt`. -/
theorem pow_le_of_dvd {L : ℕ} {y : ℤ} (h : (2 : ℤ) ^ (L + 1) ∣ y + 1) (pos : 0 < y + 1) :
    (2 : ℤ) ^ (L + 1) ≤ y + 1 :=
  Int.le_of_dvd pos h

#print axioms two_length_le_sum
#print axioms three_sum_le
#print axioms length_le_two_mul
#print axioms ratio_lt
#print axioms balanced_cube_lt
#print axioms balanced_block_lt
#print axioms pow_le_of_dvd
end CollatzConjecture.CycleBalancedBlock
