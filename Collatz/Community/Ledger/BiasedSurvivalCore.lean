import Mathlib

/-!
Biased survival of maximal integer-signature grades: core.

Source part `lean-8223d8ef6d01`: odd words after the forced
first letter, grade-letter weight `p`, other weight `1 - p`,
`1 / 2 < p < 1`, `q = (1 - p) / p`.  In every signature fibre
each grade supplies at most one word and `G - 1` exists;
maximal prefixes should have probability at least `1 - q` and
within-one prefixes at least `1 - q ^ 2`, at every depth and
simultaneously for all depths.  Appending identical suffixes
preserves relative grades and signature equality.

This file proves the exact mechanism behind those two bounds,
with the fibre/weight identification as explicit hypotheses:
* `0 < q < 1` and `1 - q = (2 * p - 1) / p`;
* the finite geometric identity
  `(1 - q) * sum_{k < n} q ^ k = 1 - q ^ n`, so a tail of
  grades below the maximum, each step down costing a factor
  `q`, has total weight at most `q / (1 - q)` times the
  maximal weight;
* hence a maximal word of weight `W > 0` in a fibre whose
  remaining weight is at most `q / (1 - q) * W` has share at
  least `1 - q`, and the top two grades (weights `W`, `q * W`,
  remaining tail at most `q ^ 2 / (1 - q) * W`) have combined
  share at least `1 - q ^ 2`;
* the same bounds simultaneously at every depth, given the
  per-depth tail hypothesis;
* appending a common suffix preserves grade differences and
  signature equality, under the stated append interfaces;
* exact anchors `p = 2 / 3` (`q = 1 / 2`, bounds `1 / 2`,
  `3 / 4`) and `p = 3 / 4` (`q = 1 / 3`, bounds `2 / 3`,
  `8 / 9`).

NOT established here: that the actual signature fibres of
`n-6b503fec5d` have at most one word per grade with the
geometric weight ratio, the cofactor-prefix transfer, full
dimension on normalized `z`, or exact `h₂(p)` on frequency
`p`.  Those identifications are explicit hypotheses / open
links.  `noDivergentOrbit` and `noNontrivialCycle` are not
discharged.
-/

namespace CollatzConjecture.BiasedSurvivalCore

/-- The bias ratio lies in `(0, 1)`. -/
theorem q_mem {p : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    0 < (1 - p) / p ∧ (1 - p) / p < 1 ∧
      1 - (1 - p) / p = (2 * p - 1) / p := by
  have hp : (0 : ℝ) < p := by linarith
  refine ⟨by positivity, ?_, by field_simp; ring⟩
  rw [div_lt_one hp]
  linarith

/-- Finite geometric identity, by induction. -/
theorem geom_identity (q : ℝ) (n : ℕ) :
    (1 - q) * ∑ k ∈ Finset.range n, q ^ k = 1 - q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring

/-- A finite geometric tail is bounded by `q / (1 - q)`. -/
theorem geom_tail_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (n : ℕ) :
    ∑ k ∈ Finset.range n, q ^ (k + 1) ≤ q / (1 - q) := by
  have h1q : (0 : ℝ) < 1 - q := by linarith
  have hfact : ∑ k ∈ Finset.range n, q ^ (k + 1)
      = q * ∑ k ∈ Finset.range n, q ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hfact, le_div_iff₀ h1q]
  have hid := geom_identity q n
  have hpow : (0 : ℝ) ≤ q ^ n := pow_nonneg hq0 n
  nlinarith [hid, hpow, hq0]

/-- Maximal-grade share at least `1 - q`, given the tail
bound that the one-word-per-grade geometric fibre supplies. -/
theorem maximal_share {q W T : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hW : 0 < W) (hT : 0 ≤ T)
    (htail : T ≤ q / (1 - q) * W) :
    1 - q ≤ W / (W + T) := by
  have h1q : (0 : ℝ) < 1 - q := by linarith
  have hWT : (0 : ℝ) < W + T := by linarith
  rw [le_div_iff₀ hWT]
  have htail' : (1 - q) * T ≤ q * W := by
    have := mul_le_mul_of_nonneg_left htail (le_of_lt h1q)
    have heq : (1 - q) * (q / (1 - q) * W) = q * W := by
      field_simp
    rwa [heq] at this
  nlinarith [htail']

/-- Within-one (top two grades) share at least `1 - q ^ 2`. -/
theorem within_one_share {q W T : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hW : 0 < W) (hT : 0 ≤ T)
    (htail : T ≤ q ^ 2 / (1 - q) * W) :
    1 - q ^ 2 ≤ (W + q * W) / (W + q * W + T) := by
  have h1q : (0 : ℝ) < 1 - q := by linarith
  have hden : (0 : ℝ) < W + q * W + T := by
    have : (0 : ℝ) ≤ q * W := mul_nonneg hq0 (le_of_lt hW)
    linarith
  rw [le_div_iff₀ hden]
  have htail' : (1 - q) * T ≤ q ^ 2 * W := by
    have := mul_le_mul_of_nonneg_left htail (le_of_lt h1q)
    have heq : (1 - q) * (q ^ 2 / (1 - q) * W) = q ^ 2 * W := by
      field_simp
    rwa [heq] at this
  nlinarith [htail', hW, hq0, hq1,
    mul_pos hW h1q]

/-- Both bounds simultaneously at every depth, given the
per-depth tail hypotheses. -/
theorem all_depths {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (W T : ℕ → ℝ)
    (hW : ∀ d, 0 < W d) (hT : ∀ d, 0 ≤ T d)
    (htail : ∀ d, T d ≤ q / (1 - q) * W d) :
    ∀ d, 1 - q ≤ W d / (W d + T d) :=
  fun d => maximal_share hq0 hq1 (hW d) (hT d) (htail d)

/-- Appending a common suffix preserves relative grades,
under the append-adds-a-constant interface. -/
theorem suffix_grade_diff {α : Type*} (grade : α → ℤ)
    (app : α → α) (c : ℤ)
    (happ : ∀ w, grade (app w) = grade w + c) (w v : α) :
    grade (app w) - grade (app v) = grade w - grade v := by
  rw [happ w, happ v]
  ring

/-- Appending a common suffix preserves signature equality,
under the append-factors-through-signature interface. -/
theorem suffix_sig_eq {α β : Type*} (sig : α → β)
    (app : α → α) (f : β → β)
    (happ : ∀ w, sig (app w) = f (sig w)) {w v : α}
    (h : sig w = sig v) : sig (app w) = sig (app v) := by
  rw [happ w, happ v, h]

/-- Exact anchors. -/
theorem anchors :
    (1 - (2 : ℝ) / 3) / (2 / 3) = 1 / 2 ∧
    1 - (1 / 2 : ℝ) ^ 2 = 3 / 4 ∧
    (1 - (3 : ℝ) / 4) / (3 / 4) = 1 / 3 ∧
    1 - (1 / 3 : ℝ) ^ 2 = 8 / 9 := by
  norm_num

end CollatzConjecture.BiasedSurvivalCore
