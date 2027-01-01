import Mathlib

/-!
# The `r` invariant for first merges

Formalizes the algebra in notes n-10f5e56654 / n-1d88441837:
`r_w = 1 + (c_w - 3^o) / 2^s`, and under an identical-merge hypothesis
with merging coefficient `k = β + 1 - 3^m`, the difference identity
`r - r' = k * 3^o' / 2^s`, its sign consequences, and the exact
criterion for `r ≥ 0`.

The merge relation itself is an explicit hypothesis (census/word data
are not asserted here). Conditional algebra toward
`noDivergentOrbit` / `noNontrivialCycle` via StepOnS merging; the
row-314 callbacks and ChartAsk remain open. Collatz is not proved.
-/

namespace RInvariantFirstMerge

/-- The `r` invariant of a word with constant term `c`, odd count `o`,
and total steps `s`, over the rationals. -/
def rInvariant (c : ℚ) (o s : ℕ) : ℚ :=
  1 + (c - 3 ^ o) / 2 ^ s

theorem rInvariant_eq (c : ℚ) (o s : ℕ) :
    rInvariant c o s = (2 ^ s + c - 3 ^ o) / 2 ^ s := by
  unfold rInvariant
  field_simp
  ring

/-- Exact criterion for nonnegativity: `r ≥ 0` iff `3^o ≤ c + 2^s`. -/
theorem rInvariant_nonneg_iff (c : ℚ) (o s : ℕ) :
    0 ≤ rInvariant c o s ↔ (3 : ℚ) ^ o ≤ c + 2 ^ s := by
  rw [rInvariant_eq]
  have h2 : (0 : ℚ) < 2 ^ s := by positivity
  rw [div_nonneg_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, h'⟩)
    · linarith
    · exfalso; linarith
  · intro h
    left
    constructor <;> linarith

/-- The all-ones boundary: `c = 3^o - 2^s` gives `r = 0`. -/
theorem rInvariant_eq_zero_of (o s : ℕ) :
    rInvariant ((3 : ℚ) ^ o - 2 ^ s) o s = 0 := by
  unfold rInvariant
  field_simp
  ring

/-- Difference formula with no merge hypothesis: the `1`s cancel and
the difference is the difference of the numerators over `2^s`. -/
theorem rInvariant_sub (c c' : ℚ) (o o' s : ℕ) :
    rInvariant c o s - rInvariant c' o' s
      = ((c - 3 ^ o) - (c' - 3 ^ o')) / 2 ^ s := by
  unfold rInvariant
  field_simp
  ring

/-- Identical-merge difference identity. The merge hypothesis says the
constant terms differ exactly by the odd-count shift plus
`k * 3^o'`, where `k = β + 1 - 3^m` is the merging coefficient.
Then `r - r' = k * 3^o' / 2^s`. -/
theorem rInvariant_sub_of_merge (c c' : ℚ) (o o' s : ℕ) (k : ℚ)
    (hmerge : c - c' = (3 ^ o - 3 ^ o') + k * 3 ^ o') :
    rInvariant c o s - rInvariant c' o' s = k * 3 ^ o' / 2 ^ s := by
  rw [rInvariant_sub]
  congr 1
  linarith [hmerge]

/-- Same identity with `k` spelled out as `β + 1 - 3^m`. -/
theorem rInvariant_sub_of_merge_beta (c c' : ℚ) (o o' s m : ℕ) (β : ℚ)
    (hmerge : c - c' = (3 ^ o - 3 ^ o') + (β + 1 - 3 ^ m) * 3 ^ o') :
    rInvariant c o s - rInvariant c' o' s
      = (β + 1 - 3 ^ m) * 3 ^ o' / 2 ^ s :=
  rInvariant_sub_of_merge c c' o o' s (β + 1 - 3 ^ m) hmerge

/-- Sign consequence: `k ≥ 0` forces `r ≥ r'`. -/
theorem rInvariant_ge_of_merge_nonneg (c c' : ℚ) (o o' s : ℕ) (k : ℚ)
    (hmerge : c - c' = (3 ^ o - 3 ^ o') + k * 3 ^ o') (hk : 0 ≤ k) :
    rInvariant c' o' s ≤ rInvariant c o s := by
  have h := rInvariant_sub_of_merge c c' o o' s k hmerge
  have hpos : (0 : ℚ) ≤ k * 3 ^ o' / 2 ^ s := by positivity
  linarith

/-- Sign consequence: `k < 0` forces `r < r'` strictly. Hence
`r ≥ 0` alone cannot exclude `k < 0` first merges; an upper bound
on `r` (o-dependent, per n-1d88441837) is genuinely needed. -/
theorem rInvariant_lt_of_merge_neg (c c' : ℚ) (o o' s : ℕ) (k : ℚ)
    (hmerge : c - c' = (3 ^ o - 3 ^ o') + k * 3 ^ o') (hk : k < 0) :
    rInvariant c o s < rInvariant c' o' s := by
  have h := rInvariant_sub_of_merge c c' o o' s k hmerge
  have hneg : k * 3 ^ o' / 2 ^ s < 0 := by
    apply div_neg_of_neg_of_pos _ (by positivity : (0 : ℚ) < 2 ^ s)
    exact mul_neg_of_neg_of_pos hk (by positivity)
  linarith

/-- Quantitative gap: if `k ≤ -1` then `r' - r ≥ 3^o' / 2^s`. -/
theorem rInvariant_gap_of_merge_le_neg_one (c c' : ℚ) (o o' s : ℕ) (k : ℚ)
    (hmerge : c - c' = (3 ^ o - 3 ^ o') + k * 3 ^ o') (hk : k ≤ -1) :
    (3 : ℚ) ^ o' / 2 ^ s ≤ rInvariant c' o' s - rInvariant c o s := by
  have h := rInvariant_sub_of_merge c c' o o' s k hmerge
  have h3 : (0 : ℚ) < 3 ^ o' := by positivity
  have h2 : (0 : ℚ) < 2 ^ s := by positivity
  have hle : k * 3 ^ o' ≤ -1 * 3 ^ o' :=
    mul_le_mul_of_nonneg_right hk (le_of_lt h3)
  have := div_le_div_of_nonneg_right hle (le_of_lt h2)
  -- `this : k * 3^o' / 2^s ≤ -1 * 3^o' / 2^s`
  have hneg : (-1 : ℚ) * 3 ^ o' / 2 ^ s = -((3 : ℚ) ^ o' / 2 ^ s) := by ring
  linarith [h, this, hneg]

/-- Correction to n-1d88441837: `(2,12)` gives `k = 12 + 1 - 3^2 = 4`,
but `(3,26)` gives `k = 26 + 1 - 3^3 = 0`, not `4`. The claimed
equality of the two coefficients is false as stated. -/
theorem merge_coeff_two_twelve : (12 : ℚ) + 1 - (3 : ℚ) ^ 2 = 4 := by norm_num

theorem merge_coeff_three_twentysix : (26 : ℚ) + 1 - (3 : ℚ) ^ 3 = 0 := by norm_num

/-- The gap depends only on `k` (and `o'`, `s`), not on `m` separately:
two merges with the same coefficient `k` produce the same `r - r'`. -/
theorem rInvariant_gap_depends_only_on_k (c₁ c₁' c₂ c₂' : ℚ)
    (o₁ o₂ o' s : ℕ) (k : ℚ)
    (h₁ : c₁ - c₁' = (3 ^ o₁ - 3 ^ o') + k * 3 ^ o')
    (h₂ : c₂ - c₂' = (3 ^ o₂ - 3 ^ o') + k * 3 ^ o') :
    rInvariant c₁ o₁ s - rInvariant c₁' o' s
      = rInvariant c₂ o₂ s - rInvariant c₂' o' s := by
  rw [rInvariant_sub_of_merge c₁ c₁' o₁ o' s k h₁,
    rInvariant_sub_of_merge c₂ c₂' o₂ o' s k h₂]

/-- Concrete corrected gaps: the `(2,12)` merge gap is
`4 * 3^o' / 2^s`, while the `(3,26)` merge gap is `0`. -/
theorem rInvariant_gap_two_twelve (c c' : ℚ) (o o' s : ℕ)
    (h : c - c' = (3 ^ o - 3 ^ o') + ((12 : ℚ) + 1 - (3 : ℚ) ^ 2) * 3 ^ o') :
    rInvariant c o s - rInvariant c' o' s = 4 * 3 ^ o' / 2 ^ s := by
  rw [rInvariant_sub_of_merge_beta c c' o o' s 2 12 h, merge_coeff_two_twelve]

theorem rInvariant_gap_three_twentysix (c c' : ℚ) (o o' s : ℕ)
    (h : c - c' = (3 ^ o - 3 ^ o') + ((26 : ℚ) + 1 - (3 : ℚ) ^ 3) * 3 ^ o') :
    rInvariant c o s - rInvariant c' o' s = 0 := by
  rw [rInvariant_sub_of_merge_beta c c' o o' s 3 26 h, merge_coeff_three_twentysix]
  norm_num

#print axioms rInvariant_sub_of_merge
#print axioms rInvariant_nonneg_iff
#print axioms rInvariant_gap_of_merge_le_neg_one

end RInvariantFirstMerge
