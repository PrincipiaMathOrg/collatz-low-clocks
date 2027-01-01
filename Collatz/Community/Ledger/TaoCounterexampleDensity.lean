import Mathlib
import Collatz.Reduction
import Collatz.Community.Ledger.TaoTheorem13

/-!
# Counterexamples to Collatz are rare if they are large

Consequences of Tao's Theorem 3.1 (`tao_3_1_collatz`). All densities are logarithmic, and the
constants `c`, `C` are the inexplicit ones of that theorem.

* `invariant_family_rare`: a family closed under the Collatz step, with no positive member `≤ Y`,
  has `Σ 1/N ≤ C (log Y)^(-c) log n` over its members `N ≤ n`.
* `non_one_rare`: if every positive `m ≤ Y` reaches `1`, the `N ≤ n` that do not reach `1` satisfy
  the same bound.
* `unbounded_rare`: the same for unbounded orbits, if every positive `m ≤ Y` has a bounded orbit.

None of these excludes a cycle or a divergent orbit.
-/

namespace CollatzConjecture.TaoTransfer

open Classical

/-- A forward-invariant family whose positive members all exceed `Y` has small logarithmic mass. -/
theorem invariant_family_rare : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (P : ℕ → Prop) (Y : ℝ), 2 ≤ Y →
    (∀ m, P m → P (collatzStep m)) → (∀ m, 0 < m → P m → Y < m) → ∀ n : ℕ, 2 ≤ n →
    ∑ N ∈ (Finset.Icc 1 n).filter P, (1 : ℝ) / N ≤ C * Real.log Y ^ (-c) * Real.log n := by
  obtain ⟨c, C, hc, hC, h⟩ := tao_3_1_collatz
  refine ⟨c, C, hc, hC, fun P Y hY hs hl n hn => le_trans ?_ (h Y hY n hn)⟩
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun N hN => ?_) (fun _ _ _ => by positivity)
  obtain ⟨a, b⟩ := Finset.mem_filter.mp hN
  refine Finset.mem_filter.mpr ⟨a, fun k => hl _
    (iterate_collatzStep_pos (Finset.mem_Icc.mp a).1 k) ?_⟩
  induction k with
  | zero => exact b
  | succ k ih => rw [Function.iterate_succ_apply']; exact hs _ ih

/-- If every positive `m ≤ Y` reaches `1`, the numbers that do not are rare. -/
theorem non_one_rare : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ Y : ℕ, 2 ≤ Y →
    (∀ m, 0 < m → m ≤ Y → ∃ k, collatzStep^[k] m = 1) → ∀ n : ℕ, 2 ≤ n →
    ∑ N ∈ (Finset.Icc 1 n).filter (fun N => ¬ ∃ k, collatzStep^[k] N = 1), (1 : ℝ) / N ≤
      C * Real.log Y ^ (-c) * Real.log n := by
  obtain ⟨c, C, hc, hC, h⟩ := invariant_family_rare
  refine ⟨c, C, hc, hC, fun Y hY hv n hn => ?_⟩
  have key := h (fun N => ¬ ∃ k, collatzStep^[k] N = 1) Y (by exact_mod_cast hY) ?_ ?_ n hn
  · convert key
  · rintro m hm ⟨k, hk⟩
    exact hm ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  · intro m hm hP
    by_contra hlt
    exact hP (hv m hm (by exact_mod_cast not_lt.mp hlt))

/-- If every positive `m ≤ Y` has a bounded orbit, the numbers with unbounded orbit are rare. -/
theorem unbounded_rare : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ Y : ℕ, 2 ≤ Y →
    (∀ m, 0 < m → m ≤ Y → ∃ B, ∀ k, collatzStep^[k] m ≤ B) → ∀ n : ℕ, 2 ≤ n →
    ∑ N ∈ (Finset.Icc 1 n).filter (fun N => ¬ ∃ B, ∀ k, collatzStep^[k] N ≤ B), (1 : ℝ) / N ≤
      C * Real.log Y ^ (-c) * Real.log n := by
  obtain ⟨c, C, hc, hC, h⟩ := invariant_family_rare
  refine ⟨c, C, hc, hC, fun Y hY hv n hn => ?_⟩
  have key := h (fun N => ¬ ∃ B, ∀ k, collatzStep^[k] N ≤ B) Y (by exact_mod_cast hY) ?_ ?_ n hn
  · convert key
  · rintro m hm ⟨B, hB⟩
    refine hm ⟨max m B, fun k => ?_⟩
    cases k with
    | zero => exact le_max_left _ _
    | succ k => rw [Function.iterate_succ_apply]; exact (hB k).trans (le_max_right _ _)
  · intro m hm hP
    by_contra hlt
    exact hP (hv m hm (by exact_mod_cast not_lt.mp hlt))

end CollatzConjecture.TaoTransfer
