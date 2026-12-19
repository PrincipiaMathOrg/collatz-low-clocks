import Mathlib

/-!
Negative shadow bound on inverse odd letters after the first doubling.

`Reach m g r` is generated from `(2, 1, 0)` by doubling steps
`(m, g, r) ↦ (2m, g+1, r)` and inverse-odd steps
`(m, g, r) ↦ (n, g, r+1)` whenever `3n = 2m + 1`.
Every reachable triple satisfies `2 ≤ m`, `1 ≤ g`, and
`3^r * (m - 1) ≤ 2^r * 3^(g - 1)`, hence `3^r ≤ 2^r * 3^(g - 1)`.
Abstract statement only; no census constants are asserted.
-/

namespace NegativeShadowReachBound

/-- Reachability from `(2, 1, 0)` by doubling and inverse-odd steps. -/
inductive Reach : ℕ → ℕ → ℕ → Prop
  | base : Reach 2 1 0
  | double {m g r : ℕ} : Reach m g r → Reach (2 * m) (g + 1) r
  | odd {m g r n : ℕ} : Reach m g r → 3 * n = 2 * m + 1 → Reach n g (r + 1)

/-- The main invariant of a reachable triple. -/
theorem reach_bounds {m g r : ℕ} (h : Reach m g r) :
    2 ≤ m ∧ 1 ≤ g ∧ 3 ^ r * (m - 1) ≤ 2 ^ r * 3 ^ (g - 1) := by
  induction h with
  | base =>
      refine ⟨by norm_num, by norm_num, by norm_num⟩
  | @double m g r _ ih =>
      obtain ⟨hm, hg, hb⟩ := ih
      have hcor : 3 ^ r ≤ 2 ^ r * 3 ^ (g - 1) :=
        le_trans (Nat.le_mul_of_pos_right (3 ^ r) (show 0 < m - 1 by omega)) hb
      obtain ⟨g', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0)
      simp only [Nat.add_sub_cancel] at hb hcor ⊢
      refine ⟨by omega, by omega, ?_⟩
      have hsplit : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
      calc 3 ^ r * (2 * m - 1)
          = 2 * (3 ^ r * (m - 1)) + 3 ^ r := by rw [hsplit]; ring
        _ ≤ 2 * (2 ^ r * 3 ^ g') + (2 ^ r * 3 ^ g') :=
            Nat.add_le_add (Nat.mul_le_mul_left 2 hb) hcor
        _ = 2 ^ r * 3 ^ (g' + 1) := by ring
  | @odd m g r n _ hn ih =>
      obtain ⟨hm, hg, hb⟩ := ih
      have hn2 : 2 ≤ n := by omega
      refine ⟨hn2, hg, ?_⟩
      have hsplit : 3 * (n - 1) = 2 * (m - 1) := by omega
      calc 3 ^ (r + 1) * (n - 1)
          = 2 * (3 ^ r * (m - 1)) := by
            have : 3 ^ (r + 1) * (n - 1) = 3 ^ r * (3 * (n - 1)) := by ring
            rw [this, hsplit]; ring
        _ ≤ 2 * (2 ^ r * 3 ^ (g - 1)) := Nat.mul_le_mul_left 2 hb
        _ = 2 ^ (r + 1) * 3 ^ (g - 1) := by ring

/-- Corollary: the number of inverse-odd letters is bounded by the
number of doublings, in the form `3^r ≤ 2^r * 3^(g - 1)`. -/
theorem pow_three_le_of_reach {m g r : ℕ} (h : Reach m g r) :
    3 ^ r ≤ 2 ^ r * 3 ^ (g - 1) := by
  obtain ⟨hm, -, hb⟩ := reach_bounds h
  exact le_trans (Nat.le_mul_of_pos_right (3 ^ r) (show 0 < m - 1 by omega)) hb

#print axioms reach_bounds
#print axioms pow_three_le_of_reach

end NegativeShadowReachBound
