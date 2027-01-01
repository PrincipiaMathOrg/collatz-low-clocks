import Mathlib
import Collatz.Community.Ledger.OrbitMinimumResidue1024
import Collatz.Community.Ledger.CycleNoMultipleOfThree

/-! # The minimum of a nontrivial shortcut cycle

If `T^n x = x` (`n ≥ 1`) and the whole orbit stays above 1, the orbit has a minimum `m`; it
satisfies `T^i m ≥ m` for all `i`, so `OrbitMinimumResidue1024.mod_1024` applies, and
`CycleNoMultipleOfThree` excludes `3 ∣ m`.  So a nontrivial cycle contains a point `m > 1` with
`m mod 1024` among the 64 survivors and `3 ∤ m`. -/

namespace CollatzConjecture.CycleMinimumResidue


open Finset

theorem iterate_mod {x n : ℕ} (hn : 0 < n) (hc : shortcutStep^[n] x = x) (k : ℕ) :
    shortcutStep^[k] x = shortcutStep^[k % n] x := by
  have hper : ∀ q, shortcutStep^[n * q] x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hc, ih]
  conv_lhs => rw [← Nat.mod_add_div k n, Function.iterate_add_apply, hper]

theorem exists_min {x n : ℕ} (hn : 0 < n) (hc : shortcutStep^[n] x = x)
    (h1 : ∀ i, 1 < shortcutStep^[i] x) :
    ∃ m, 1 < m ∧ (∃ i, m = shortcutStep^[i] x) ∧ ∀ j, m ≤ shortcutStep^[j] m := by
  set S := (range n).image (fun i => shortcutStep^[i] x) with hS
  have hne : S.Nonempty := ⟨x, mem_image.mpr ⟨0, mem_range.mpr hn, rfl⟩⟩
  obtain ⟨i, hi, hmi⟩ := mem_image.mp (S.min'_mem hne)
  refine ⟨S.min' hne, ?_, ⟨i, hmi.symm⟩, fun j => ?_⟩
  · rw [← hmi]; exact h1 i
  · apply S.min'_le
    rw [← hmi, ← Function.iterate_add_apply, iterate_mod hn hc]
    exact mem_image.mpr ⟨(j + i) % n, mem_range.mpr (Nat.mod_lt _ hn), rfl⟩

/-- **Cycle minimum residues.** A cycle whose orbit stays above 1 contains `m > 1` with
`m mod 1024 ∈ survivors` and `3 ∤ m`. -/
theorem cycle_min_residue {x n : ℕ} (hn : 0 < n) (hc : shortcutStep^[n] x = x)
    (h1 : ∀ i, 1 < shortcutStep^[i] x) :
    ∃ m, 1 < m ∧ (∃ i, m = shortcutStep^[i] x) ∧
      m % 1024 ∈ OrbitMinimumResidue1024.survivors ∧ ¬ 3 ∣ m := by
  obtain ⟨m, hm1, ⟨i, rfl⟩, hmin⟩ := exists_min hn hc h1
  refine ⟨_, hm1, ⟨i, rfl⟩, OrbitMinimumResidue1024.mod_1024 _ hm1 (fun j _ => hmin j), ?_⟩
  exact CycleNoMultipleOfThree.orbit_not_three_dvd hn (by have := h1 0; simpa using this.le.trans_lt' (by norm_num)) hc i

end CollatzConjecture.CycleMinimumResidue
