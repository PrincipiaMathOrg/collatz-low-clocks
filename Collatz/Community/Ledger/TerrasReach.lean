import Mathlib
import Collatz.Community.Ledger.TerrasRounds

/-!
# From "no failed round" to an explicit landing time

`reach_small`: if no round of `25p` steps fails for `z` during `r` rounds
(`¬ TerrasRounds.Fail p r z`) and `z < 2^(p r)`, then some `i ≤ r` has
`T^(25 p i) z ≤ 2^p 3^(25p)`.

`reach_count`: for `y` odd, among `x + y t`, `t < 2^(25 p r)`, the terms `< 2^(p r)` that do
**not** fall to `≤ 2^p 3^(25p)` within `25 p r` steps number at most
`r · 3125^(5p) · 2^(25p(r-1)) / 108^(5p)`, i.e. a fraction `≤ r (3125/3456)^(5p) < r · 0.607^p`.

For the restart of n-a9bd8a5d1a §2: take `p ≍ log k` and `r = ⌈U/p⌉` (`U = ⌊k^(1/4)⌋`). Then the
landing floor `2^p 3^(25p) ≤ k^O(1)` and the time `25 p r ≈ 25 U` is eventually below `M/2`.
This is a time bound for the first passage below the floor from every value `< 2^U` outside
the counted exceptional set, with explicit constants. Transferring it to the selected values
`v` (first landing of `3n+2`) is not done here.
-/

namespace CollatzConjecture.TerrasReach


open Finset CollatzConjecture.TerrasRounds Classical

theorem reach_aux (p : ℕ) : ∀ r z, ¬ Fail p r z →
    shortcutStep^[25 * p * r] z * 2 ^ (p * r) ≤ z ∨
      ∃ i ≤ r, shortcutStep^[25 * p * i] z ≤ 2 ^ p * 3 ^ (25 * p)
  | 0, z, _ => Or.inl (by simp)
  | r + 1, z, h => by
    simp only [Fail, not_or] at h
    obtain ⟨hb, hf⟩ := h
    by_cases hz : z ≤ 2 ^ p * 3 ^ (25 * p)
    · exact Or.inr ⟨0, Nat.zero_le _, by simpa using hz⟩
    · have hs : 2 ^ p * shortcutStep^[25 * p] z < z := by
        unfold Bad at hb
        push_neg at hb hz
        exact hb hz
      rcases reach_aux p r _ hf with h1 | ⟨i, hi, h2⟩
      · left
        rw [show 25 * p * (r + 1) = 25 * p * r + 25 * p by ring, Function.iterate_add_apply,
          show p * (r + 1) = p * r + p by ring, pow_add]
        calc shortcutStep^[25 * p * r] (shortcutStep^[25 * p] z) * (2 ^ (p * r) * 2 ^ p)
            = (shortcutStep^[25 * p * r] (shortcutStep^[25 * p] z) * 2 ^ (p * r)) * 2 ^ p := by
              ring
          _ ≤ shortcutStep^[25 * p] z * 2 ^ p := Nat.mul_le_mul_right _ h1
          _ ≤ z := by rw [mul_comm]; exact hs.le
      · right
        refine ⟨i + 1, by omega, ?_⟩
        rw [show 25 * p * (i + 1) = 25 * p * i + 25 * p by ring, Function.iterate_add_apply]
        exact h2

theorem reach_small {p r z : ℕ} (h : ¬ Fail p r z) (hz : z < 2 ^ (p * r)) :
    ∃ i ≤ r, shortcutStep^[25 * p * i] z ≤ 2 ^ p * 3 ^ (25 * p) := by
  rcases reach_aux p r z h with h1 | h2
  · refine ⟨r, le_rfl, ?_⟩
    have : shortcutStep^[25 * p * r] z = 0 := by
      by_contra h0
      have : 2 ^ (p * r) ≤ shortcutStep^[25 * p * r] z * 2 ^ (p * r) :=
        Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)
      omega
    rw [this]; exact Nat.zero_le _
  · exact h2

/-- **Exceptional count for the landing time.** -/
theorem reach_count (p r x y : ℕ) (hy : y % 2 = 1) :
    108 ^ (5 * p) * 2 ^ (25 * p) * cnt (2 ^ (25 * p * r)) (fun t => x + y * t < 2 ^ (p * r) ∧
      ¬ ∃ i ≤ r, shortcutStep^[25 * p * i] (x + y * t) ≤ 2 ^ p * 3 ^ (25 * p)) ≤
      r * 3125 ^ (5 * p) * 2 ^ (25 * p * r) := by
  refine le_trans (Nat.mul_le_mul_left _ ?_) (fail_count p r x y hy)
  unfold cnt
  refine sum_le_sum fun t _ => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (reach_small h2 h1.1) h1.2
  · exact Nat.zero_le _
  · exact le_rfl

end CollatzConjecture.TerrasReach
