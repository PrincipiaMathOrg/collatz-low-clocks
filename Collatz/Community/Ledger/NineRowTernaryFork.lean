import Mathlib

namespace CollatzConjecture.NineRowTernaryFork

/-- Nine-row ternary fork branches mod `81` as stated: `n ≡ 0 mod 3`,
`n ≡ 2 mod 9`, `n ≡ 10, 26 mod 27`, and singletons
`19, 23, 28, 31, 43, 67, 70 mod 81`.  Helper contacts at price `81` with
`H < 57B` and the row formula `W ≥ 81 * 57 * B` are explicit unproved
inputs; this file formalizes the class-count arithmetic. -/
def covered : Finset ℕ :=
  (Finset.range 81).filter (fun n =>
    n % 3 = 0 ∨ n % 9 = 2 ∨ n % 27 = 10 ∨ n % 27 = 26 ∨
    n ∈ [19, 23, 28, 31, 43, 67, 70])

theorem covered_card : covered.card = 49 := by decide

theorem remaining_card : ((Finset.range 81) \ covered).card = 32 := by decide

theorem covered_plus_remaining : covered.card + 32 = 81 := by
  rw [covered_card]

/-- Branch sizes: `27 + 9 + 3 + 3 + 7 = 49`, and branches are disjoint
(checked by the exact card computation above). -/
theorem branch_sizes :
    ((Finset.range 81).filter (fun n => n % 3 = 0)).card = 27 ∧
    ((Finset.range 81).filter (fun n => n % 9 = 2)).card = 9 ∧
    ((Finset.range 81).filter (fun n => n % 27 = 10)).card = 3 ∧
    ((Finset.range 81).filter (fun n => n % 27 = 26)).card = 3 := by
  decide

theorem branch_sum : 27 + 9 + 3 + 3 + 7 = 49 := by norm_num

/-- Price arithmetic: contacts at price `81` with `H < 57B` cost
`81 * H < 81 * 57 * B ≤ W` given the row formula `W ≥ 81 * 57 * B`. -/
theorem price81_fits {H B W : ℕ} (hH : H < 57 * B) (hW : 81 * 57 * B ≤ W) :
    81 * H < W ∨ 81 * H ≤ W := by
  right
  calc 81 * H ≤ 81 * (57 * B) := by
        apply Nat.mul_le_mul_left
        exact Nat.le_of_lt hH
    _ = 81 * 57 * B := by ring
    _ ≤ W := hW

theorem price81_strict {H B W : ℕ} (hB : 0 < B) (hH : H < 57 * B)
    (hW : 81 * 57 * B ≤ W) : 81 * H < W := by
  calc 81 * H < 81 * (57 * B) := by
        exact Nat.mul_lt_mul_of_pos_left hH (by norm_num)
    _ = 81 * 57 * B := by ring
    _ ≤ W := hW

/-- Consumer interface: a class mod `81` is either covered by a stated
branch or among the `32` remaining classes. -/
theorem covered_or_remaining (n : ℕ) (hn : n < 81) :
    n ∈ covered ∨ n ∈ (Finset.range 81) \ covered := by
  by_cases h : n ∈ covered
  · exact Or.inl h
  · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hn, h⟩)

end CollatzConjecture.NineRowTernaryFork
