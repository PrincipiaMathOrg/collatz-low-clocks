import Mathlib
import Collatz.Community.Ledger.TerrasBadCount
import Collatz.Community.Ledger.CoefficientDescent

/-! # Starts below `N` that have not descended after `k` steps

Write `n = r + 2^k t` with `r = n mod 2^k`. If `r > 0` and `r` is not bad at level `k`
(`TerrasBadCount`), then `T^k n < n` as soon as `t ≥ T^k r` (`CoefficientDescent`). So every
`n < N` with `n ≤ T^k n` has `r` bad or `r = 0` (at most `(#bad + 1)(N / 2^k + 1)` such `n`), or
`t < T^k r` (at most `∑_{r < 2^k} T^k r` such `n`, independent of `N`). -/

namespace CollatzConjecture.TerrasStuckCount


open CollatzConjecture Finset TerrasBadCount

/-- The bad residues at level `k`. -/
abbrev bad (k : ℕ) : Finset ℕ := (range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ odd k r)

theorem stuck_count (k N : ℕ) :
    ((range N).filter fun n => n ≤ shortcutStep^[k] n).card ≤
      ((bad k).card + 1) * (N / 2 ^ k + 1) + ∑ r ∈ range (2 ^ k), shortcutStep^[k] r := by
  set A := (insert 0 (bad k) ×ˢ range (N / 2 ^ k + 1)).image fun x : ℕ × ℕ => x.1 + 2 ^ k * x.2
  set B := ((range (2 ^ k)).sigma fun r => range (shortcutStep^[k] r)).image
    fun x : (_ : ℕ) × ℕ => x.1 + 2 ^ k * x.2
  have hpos : 0 < 2 ^ k := by positivity
  have key : (range N).filter (fun n => n ≤ shortcutStep^[k] n) ⊆ A ∪ B := by
    intro n hn
    rw [mem_filter, mem_range] at hn
    have hd : n % 2 ^ k + 2 ^ k * (n / 2 ^ k) = n := Nat.mod_add_div n (2 ^ k)
    have hr : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
    rw [mem_union]
    by_cases hb : n % 2 ^ k = 0 ∨ 2 ^ k ≤ 3 ^ odd k (n % 2 ^ k)
    · left
      refine mem_image.2 ⟨(n % 2 ^ k, n / 2 ^ k), mem_product.2 ⟨?_, ?_⟩, hd⟩
      · rcases hb with h | h
        · rw [h]; exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_filter.2 ⟨mem_range.2 hr, h⟩)
      · exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.le))
    · right
      push_neg at hb
      have ht : n / 2 ^ k < shortcutStep^[k] (n % 2 ^ k) := by
        by_contra h
        push_neg at h
        have := CoefficientDescent.descent_of_odd_count (Nat.pos_of_ne_zero hb.1) hb.2 h
        rw [hd] at this
        omega
      exact mem_image.2 ⟨⟨n % 2 ^ k, n / 2 ^ k⟩, mem_sigma.2 ⟨mem_range.2 hr, mem_range.2 ht⟩, hd⟩
  calc _ ≤ (A ∪ B).card := card_le_card key
    _ ≤ A.card + B.card := card_union_le _ _
    _ ≤ (insert 0 (bad k) ×ˢ range (N / 2 ^ k + 1)).card +
        ((range (2 ^ k)).sigma fun r => range (shortcutStep^[k] r)).card :=
      Nat.add_le_add card_image_le card_image_le
    _ ≤ ((bad k).card + 1) * (N / 2 ^ k + 1) + ∑ r ∈ range (2 ^ k), shortcutStep^[k] r := by
      rw [card_product, card_sigma, card_range]
      simp only [card_range]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (card_insert_le _ _)) _

end CollatzConjecture.TerrasStuckCount
