import Mathlib

/-!
Fourier coarse-frequency / Parseval cap obstruction (abstract exact core).

For a set `A` of residues all congruent to `3 mod 4`, the alternating
character sum is exactly `-|A|`: there is no cancellation at the coarse
frequency.  Abstractly, if a coefficient family on `N` frequencies
satisfies Parseval `∑ c² = N * W` and two distinct coarse coefficients
each have squared magnitude `W²`, then `W ≤ N / 2`.  A normalized decay
bound with factor `< 1` at a coarse frequency carrying full magnitude
`W > 0` is impossible.

The identification of `A_H`, its discrete Fourier transform, the level
decomposition and any growth exponent for `W_H` are caller hypotheses,
not proved here.  Neither open Collatz step is discharged.
-/

namespace CollatzConjecture.FourierParsevalCap

open Finset

/-- Alternating character sum over a `3 mod 4` set: no cancellation. -/
theorem alt_sum_three_mod_four (A : Finset ℕ)
    (hA : ∀ a ∈ A, a % 4 = 3) :
    ∑ a ∈ A, (-1 : ℤ) ^ a = -(A.card : ℤ) := by
  rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ)) ?_]
  · simp
  · intro a ha
    have h := hA a ha
    have hodd : Odd a := ⟨a / 2, by omega⟩
    exact hodd.neg_one_pow

/-- Quarter-frequency real part: for `a ≡ 3 (mod 4)`, the pair
`(cos, sin)`-type signs are `(0, -1)` in integer form: `a % 4 = 3`
forces `(-1)^a = -1` and `(-1)^((a+1)/2) = 1`. -/
theorem three_mod_four_signs (a : ℕ) (h : a % 4 = 3) :
    (-1 : ℤ) ^ a = -1 ∧ (-1 : ℤ) ^ ((a + 1) / 2) = 1 := by
  constructor
  · have hodd : Odd a := ⟨a / 2, by omega⟩
    exact hodd.neg_one_pow
  · obtain ⟨k, hk⟩ : ∃ k, a = 4 * k + 3 := ⟨a / 4, by omega⟩
    rw [hk]
    have : (4 * k + 3 + 1) / 2 = 2 * k + 2 := by omega
    rw [this]
    simp [pow_add, pow_mul]

/-- Parseval cap: two distinct full-magnitude coarse coefficients force
`W ≤ N / 2`. -/
theorem parseval_two_coarse_cap {N : ℕ} (c : Fin N → ℝ) (W : ℝ)
    (hW : 0 < W) (i j : Fin N) (hij : i ≠ j)
    (hi : c i ^ 2 = W ^ 2) (hj : c j ^ 2 = W ^ 2)
    (hparseval : ∑ k, c k ^ 2 = N * W) :
    W ≤ N / 2 := by
  have hsum : c i ^ 2 + c j ^ 2 ≤ ∑ k, c k ^ 2 := by
    have h1 : c i ^ 2 ≤ ∑ k ∈ Finset.univ \ {j}, c k ^ 2 := by
      apply Finset.single_le_sum (f := fun k => c k ^ 2)
      · intro k _; positivity
      · simp [hij]
    have h2 : ∑ k ∈ Finset.univ \ {j}, c k ^ 2 + c j ^ 2
        = ∑ k, c k ^ 2 := by
      have h := Finset.sum_erase_add Finset.univ (fun k => c k ^ 2)
        (Finset.mem_univ j)
      simpa [Finset.sdiff_singleton_eq_erase] using h
    linarith
  rw [hi, hj, hparseval] at hsum
  have : 2 * W ≤ N :=
    le_of_mul_le_mul_right (by nlinarith [hsum]) hW
  linarith

/-- One full-magnitude coefficient already forces `W ≤ N`. -/
theorem parseval_one_coarse_cap {N : ℕ} (c : Fin N → ℝ) (W : ℝ)
    (hW : 0 < W) (i : Fin N) (hi : c i ^ 2 = W ^ 2)
    (hparseval : ∑ k, c k ^ 2 = N * W) :
    W ≤ N := by
  have hsum : c i ^ 2 ≤ ∑ k, c k ^ 2 := by
    apply Finset.single_le_sum (f := fun k => c k ^ 2)
    · intro k _; positivity
    · exact Finset.mem_univ i
  rw [hi, hparseval] at hsum
  exact le_of_mul_le_mul_right (by nlinarith [hsum]) hW

/-- Normalized decay with factor `< 1` at a full-magnitude coarse
frequency is impossible: no `alpha > 0` metric decay, and no level
decay factor `2 ^ (-beta * ell) < 1`, can hold there. -/
theorem decay_factor_lt_one_impossible {W r : ℝ} (hW : 0 < W)
    (hr : r < 1) (hbound : W ≤ r * W) : False := by
  nlinarith

/-- Level form: if `beta > 0` and `ell ≥ 1`, the factor
`(1/2) ^ (beta * ell)`-style bound `W ≤ (1/2) ^ ell * W` with the
exponent scaled by any positive `beta` cannot be replaced by the
integer level factor; concretely `W ≤ (1/2 : ℝ) ^ ell * W` is false
for `ell ≥ 1`, `W > 0`. -/
theorem level_decay_impossible {W : ℝ} (hW : 0 < W) {ell : ℕ}
    (hell : 1 ≤ ell) (hbound : W ≤ (1 / 2 : ℝ) ^ ell * W) : False := by
  apply decay_factor_lt_one_impossible hW _ hbound
  have h1 : (1 / 2 : ℝ) ^ ell ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ ell ≤ (1 / 2 : ℝ) ^ 1 := by
          apply pow_le_pow_of_le_one (by norm_num) (by norm_num) hell
      _ = 1 / 2 := by norm_num
  linarith

/-- Counting form of the Parseval cap: if `m` distinct coefficients
each have squared magnitude at least `W ^ 2 * t` (`t > 0`), then
`m * t * W ≤ N`.  This is the budget every level-decay scheme must
respect; levels contributing many near-full coefficients exhaust it. -/
theorem parseval_counting_cap {N : ℕ} (c : Fin N → ℝ) (W t : ℝ)
    (hW : 0 < W) (ht : 0 < t) (S : Finset (Fin N))
    (hS : ∀ k ∈ S, W ^ 2 * t ≤ c k ^ 2)
    (hparseval : ∑ k, c k ^ 2 = N * W) :
    S.card * t * W ≤ N := by
  have h1 : ∑ k ∈ S, W ^ 2 * t ≤ ∑ k ∈ S, c k ^ 2 :=
    Finset.sum_le_sum hS
  have h2 : ∑ k ∈ S, c k ^ 2 ≤ ∑ k, c k ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    intro k _ _; positivity
  rw [hparseval] at h2
  simp only [Finset.sum_const, nsmul_eq_mul] at h1
  have h3 : (S.card : ℝ) * (W ^ 2 * t) ≤ N * W := le_trans h1 h2
  exact le_of_mul_le_mul_right (by nlinarith [h3]) hW

/-- Sharpness: the two-coarse cap is attained abstractly, e.g.
`N = 4`, `W = 2`, coefficients `(2, 2, 0, 0)` satisfy Parseval
`∑ c² = 8 = 4 * 2` and `W = N / 2`. -/
theorem parseval_cap_sharp :
    (∑ k : Fin 4, ![2, 2, 0, 0] k ^ 2) = 4 * 2 ∧ (2 : ℝ) = 4 / 2 := by
  constructor <;> norm_num [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]

end CollatzConjecture.FourierParsevalCap
