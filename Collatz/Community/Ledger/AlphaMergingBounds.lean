import Mathlib

/-!
# Alpha bounds and merging-tau exclusions (abstract core)

Part `lean-50acc098c237`, from note `n-67ecc6f2de`.

For a surviving word with `o` odd steps at positions `i_1 < i_2 < ...`
(0-indexed, so `i_j ≥ j - 1`), `alpha = ∑_{j=1}^o 2^{i_j} / 3^j`.
Abstract core proved here:

1. `alpha_lower`: `alpha ≥ 1 - (2/3)^o`.
2. `tau_le`: a merging pair with `tau = alpha_b - alpha_b'`,
   `alpha_b ≤ A` (the max-alpha DP value `A(L,o)`, as hypothesis)
   satisfies `tau ≤ A - 1 + (2/3)^o`.
3. `no_tau_of_dp_bound`: conditional exclusions — if the finite DP
   check `A - 1 + (2/3)^o < 12` holds (hypothesis; in the note this
   is verified for `L ≤ 84`, and `< 16` for `L ≤ 109`, by rational
   DP script, not re-run in Lean), then `tau ≠ 12` (resp. `≠ 16`).
-/

namespace CollatzConjecture.AlphaMerging

open Finset

/-- Alpha lower bound from odd positions `i_j ≥ j - 1`. -/
theorem alpha_lower (o : ℕ) (i : ℕ → ℕ)
    (hi : ∀ j ∈ Finset.range o, j ≤ i j) :
    1 - (2 / 3 : ℚ) ^ o
      ≤ ∑ j ∈ Finset.range o, (2 : ℚ) ^ (i j) / 3 ^ (j + 1) := by
  have hterm : ∀ j ∈ Finset.range o,
      (1 / 3 : ℚ) * (2 / 3) ^ j ≤ (2 : ℚ) ^ (i j) / 3 ^ (j + 1) := by
    intro j hj
    have h2 : (2 : ℚ) ^ j ≤ 2 ^ (i j) := by
      apply pow_le_pow_right₀ (by norm_num) (hi j hj)
    have heq : (1 / 3 : ℚ) * (2 / 3) ^ j = 2 ^ j / 3 ^ (j + 1) := by
      rw [div_pow, pow_succ]
      field_simp
    rw [heq]
    gcongr
  have hsum := Finset.sum_le_sum hterm
  have hgeom : ∑ j ∈ Finset.range o, (1 / 3 : ℚ) * (2 / 3) ^ j
      = 1 - (2 / 3) ^ o := by
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (2 / 3 : ℚ) ≠ 1)]
    field_simp
    ring
  rwa [hgeom] at hsum

/-- Merging-tau upper bound from the max-alpha value `A`. -/
theorem tau_le (o : ℕ) (i i' : ℕ → ℕ) (A tau : ℚ)
    (hi' : ∀ j ∈ Finset.range o, j ≤ i' j)
    (hA : ∑ j ∈ Finset.range o, (2 : ℚ) ^ (i j) / 3 ^ (j + 1) ≤ A)
    (htau : tau = (∑ j ∈ Finset.range o, (2 : ℚ) ^ (i j) / 3 ^ (j + 1))
      - ∑ j ∈ Finset.range o, (2 : ℚ) ^ (i' j) / 3 ^ (j + 1)) :
    tau ≤ A - 1 + (2 / 3) ^ o := by
  have hlow := alpha_lower o i' hi'
  rw [htau]
  linarith

/-- Conditional exclusion: a DP bound `A - 1 + (2/3)^o < T` excludes
merging tau equal to `T` (applied with `T = 12`, `L ≤ 84` and
`T = 16`, `L ≤ 109` in the note; DP check is an explicit hypothesis). -/
theorem no_tau_of_dp_bound (o : ℕ) (i i' : ℕ → ℕ) (A tau T : ℚ)
    (hi' : ∀ j ∈ Finset.range o, j ≤ i' j)
    (hA : ∑ j ∈ Finset.range o, (2 : ℚ) ^ (i j) / 3 ^ (j + 1) ≤ A)
    (htau : tau = (∑ j ∈ Finset.range o, (2 : ℚ) ^ (i j) / 3 ^ (j + 1))
      - ∑ j ∈ Finset.range o, (2 : ℚ) ^ (i' j) / 3 ^ (j + 1))
    (hDP : A - 1 + (2 / 3) ^ o < T) :
    tau ≠ T := by
  have h := tau_le o i i' A tau hi' hA htau
  intro hEq
  rw [hEq] at h
  linarith

#print axioms alpha_lower
#print axioms tau_le
#print axioms no_tau_of_dp_bound

end CollatzConjecture.AlphaMerging
