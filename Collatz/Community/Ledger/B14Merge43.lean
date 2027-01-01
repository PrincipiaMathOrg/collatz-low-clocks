import Collatz.Ledger.MixedResiduesMore

/-!
Guarded B14, withdrawn 4683 class: direct merge at 43 shortcut steps.
For `t = 123201778311947388218 + 191904444202025484288 j` and
`B = 1863442 + 9437184 t`, `T^[43] B = T^[43] (9B - 1)` for every `j`.

The family slope is `9437184 · 191904444202025484288 = 2^43 · 3^30`, so by
`shortcutIterate_add_pow` both arms move affinely: the `B` arm has slope
factor `3^22` and the `9B-1` arm `3^20`, and `3^22 · 3^30 = 3^20 · 9 · 3^30`;
the base case `j = 0` is a kernel computation.  Any shortcut-invariant
predicate therefore agrees on `B` and `9B - 1` (no Shield ticket needed).
-/

namespace CollatzConjecture.B14Merge43

open CollatzConjecture

def B0 : ℕ := 1162677851057056900934561554

theorem base_merge :
    shortcutStep^[43] B0 = shortcutStep^[43] (9 * B0 - 1) := by decide +kernel

theorem slope_B0 : shortcutSlope 43 B0 = 3 ^ 22 := by decide +kernel

theorem slope_9B0 : shortcutSlope 43 (9 * B0 - 1) = 3 ^ 20 := by decide +kernel

theorem merge43 (j : ℕ) :
    shortcutStep^[43] (1863442 + 9437184 * (123201778311947388218 + 191904444202025484288 * j))
      = shortcutStep^[43]
          (9 * (1863442 + 9437184 * (123201778311947388218 + 191904444202025484288 * j)) - 1) := by
  have hB : 1863442 + 9437184 * (123201778311947388218 + 191904444202025484288 * j)
      = B0 + 2 ^ 43 * (3 ^ 30 * j) := by unfold B0; ring
  have h9 : 9 * (1863442 + 9437184 * (123201778311947388218 + 191904444202025484288 * j)) - 1
      = (9 * B0 - 1) + 2 ^ 43 * (9 * 3 ^ 30 * j) := by
    rw [hB, show 2 ^ 43 * (9 * 3 ^ 30 * j) = 9 * (2 ^ 43 * (3 ^ 30 * j)) by ring]
    generalize 2 ^ 43 * (3 ^ 30 * j) = X
    unfold B0
    omega
  rw [h9, hB, shortcutIterate_add_pow, shortcutIterate_add_pow, base_merge, slope_B0,
    slope_9B0]
  ring

/-- Shortcut invariance: any predicate invariant under one shortcut step takes
the same value on `B` and `9B - 1` in this family. -/
theorem invariant_transfer (P : ℕ → Prop) (hP : ∀ n, P (shortcutStep n) ↔ P n) (j : ℕ) :
    P (1863442 + 9437184 * (123201778311947388218 + 191904444202025484288 * j)) ↔
      P (9 * (1863442 + 9437184 * (123201778311947388218 + 191904444202025484288 * j)) - 1) := by
  have hit : ∀ k n, P (shortcutStep^[k] n) ↔ P n := by
    intro k
    induction k with
    | zero => intro n; rfl
    | succ k ih => intro n; rw [Function.iterate_succ_apply', hP, ih]
  rw [← hit 43, merge43, hit 43]

end CollatzConjecture.B14Merge43
