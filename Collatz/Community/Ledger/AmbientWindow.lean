import Mathlib

/-!
# Ambient arrival window: exact `t`-sets and additivity (n-af003af2fb)

`window j` is the set of integers `t` with `4.8 j < t ≤ 4.84 j`
(i.e. `24 j < 5 t` and `25 t ≤ 121 j`).
* `window_32 … window_52`: `{154}`, `{173,174}`, `{193}`, `{212}`, `{231,232}`, `{250,251}`.
* `count_additive`: for any first-arrival time `τ` on a finite set of starts, the number of starts
  arriving in the window is the sum over `t ∈ window j` of the exact-`t` counts. So the
  per-`t` normalisation divides the window fraction by `n_j = |window j|` (`n_j = 1` at
  `j = 40, 44` and `n_j = 2` at `j = 36, 48`).
-/

namespace CollatzConjecture.AmbientWindow

open Finset

/-- Integers `t` with `4.8 j < t ≤ 4.84 j`. -/
def window (j : ℕ) : Finset ℕ := (range (5 * j + 1)).filter (fun t => 24 * j < 5 * t ∧ 25 * t ≤ 121 * j)

theorem mem_window (j t : ℕ) : t ∈ window j ↔ 24 * j < 5 * t ∧ 25 * t ≤ 121 * j := by
  unfold window
  rw [mem_filter, mem_range]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨by omega, h⟩

theorem window_32 : window 32 = {154} := by decide
theorem window_36 : window 36 = {173, 174} := by decide
theorem window_40 : window 40 = {193} := by decide
theorem window_44 : window 44 = {212} := by decide
theorem window_48 : window 48 = {231, 232} := by decide
theorem window_52 : window 52 = {250, 251} := by decide

/-- Arrival counts are additive over the disjoint exact-`t` events of the window. -/
theorem count_additive {α : Type*} (S : Finset α) (τ : α → ℕ) (j : ℕ) :
    (S.filter (fun x => τ x ∈ window j)).card =
      ∑ t ∈ window j, (S.filter (fun x => τ x = t)).card := by
  have h := card_eq_sum_card_fiberwise (s := S.filter (fun x => τ x ∈ window j)) (t := window j)
    (f := τ) (by
      intro x hx
      first
        | exact (mem_filter.mp hx).2
        | exact Finset.mem_coe.mpr (mem_filter.mp hx).2
        | exact (mem_filter.mp (Finset.mem_coe.mp hx)).2
        | exact Finset.mem_coe.mpr (mem_filter.mp (Finset.mem_coe.mp hx)).2
        | simp_all)
  rw [h]
  apply sum_congr rfl
  intro t ht
  congr 1
  ext x
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hx, _⟩, h⟩; exact ⟨hx, h⟩
  · rintro ⟨hx, h⟩; exact ⟨⟨hx, h ▸ ht⟩, h⟩

end CollatzConjecture.AmbientWindow
