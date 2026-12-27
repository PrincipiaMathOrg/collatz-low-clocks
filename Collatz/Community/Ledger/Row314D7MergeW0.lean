import Collatz.Ledger.MixedResiduesMore

/-! The `w = 0` point of the nested row-7 Shield family is not covered by
any same-clock merge cell, although it has a pointwise independent-clock
merge.  Same-clock merge cells are equal-clock identities on residue
classes (n-19597741ee); at `w = 0` the first same-clock equality is the
trivial `1`-`2` funnel at clock `265`, while
`T^130 (D 0) = 20 = T^260 (9 * D 0 - 1)`. -/
namespace CollatzConjecture.Row314D7MergeW0
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- `D 0` for `D w = 15825768363154 + 95105071448064 * w`. -/
def D0 : ℕ := 15825768363154

/-- The companion arm at `w = 0`. -/
def G0 : ℕ := 9 * D0 - 1

theorem G0_eq : G0 = 142431915268385 := by decide

/-- Pointwise independent-clock merge at `w = 0`. -/
theorem pointwise_merge :
    shortcutStep^[130] D0 = 20 ∧ shortcutStep^[260] G0 = 20 := by
  decide

theorem pointwise_merge_eq :
    shortcutStep^[130] D0 = shortcutStep^[260] G0 := by
  rw [pointwise_merge.1, pointwise_merge.2]

/-- First same-clock equality is at clock `265`, value `2`. -/
theorem same_clock_265 :
    shortcutStep^[265] D0 = 2 ∧ shortcutStep^[265] G0 = 2 := by
  decide

/-- No same-clock equality at any clock below `265`: `w = 0` lies in no
same-clock merge cell. -/
theorem no_same_clock_before_265 :
    ∀ i : ℕ, i < 265 → shortcutStep^[i] D0 ≠ shortcutStep^[i] G0 := by
  have hcheck :
      (List.range 265).all
        (fun i => shortcutStep^[i] D0 != shortcutStep^[i] G0) = true := by
    decide
  intro i hi
  have hmem : i ∈ List.range 265 := List.mem_range.mpr hi
  have hall := List.all_eq_true.mp hcheck i hmem
  simp only [bne_iff_ne, ne_eq] at hall
  exact hall

theorem first_same_clock :
    shortcutStep^[265] D0 = shortcutStep^[265] G0 ∧
    ∀ i : ℕ, i < 265 → shortcutStep^[i] D0 ≠ shortcutStep^[i] G0 :=
  ⟨by rw [same_clock_265.1, same_clock_265.2], no_same_clock_before_265⟩

/-- Independent-clock merge exists although no same-clock merge cell
covers `w = 0` below the trivial funnel clock. -/
theorem merge_cells_miss_w0 :
    (∃ i j : ℕ, shortcutStep^[i] D0 = shortcutStep^[j] G0) ∧
    ∀ i : ℕ, i < 265 → shortcutStep^[i] D0 ≠ shortcutStep^[i] G0 :=
  ⟨⟨130, 260, pointwise_merge_eq⟩, no_same_clock_before_265⟩

#print axioms pointwise_merge
#print axioms same_clock_265
#print axioms no_same_clock_before_265
#print axioms merge_cells_miss_w0

end CollatzConjecture.Row314D7MergeW0
