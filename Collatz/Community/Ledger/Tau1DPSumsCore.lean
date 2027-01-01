import Mathlib.Tactic

-- Drop-(P)(D) tau=1 DP sums, staged rational core (lean-26bc68afc673).
-- Priced inequality clearing, geometric weight tails, and the numeric
-- caps as exact rational comparisons.
-- NOT established: concrete DP enumeration over words by
-- (o, v, alpha mod 243/81/27), Tau1SolvabilityIngredients.upper_mod81 /
-- alpha_modEq81 identification, solvable-weight sums themselves, and
-- discharge of crossed_density_lt hypotheses.  Collatz not proved;
-- noDivergentOrbit/noNontrivialCycle remain open.

namespace CollatzConjecture.Tau1DPSumsCore

open Finset

/-- Priced condition `2^(o+v+r+e) < 3^(r+o)` in naturals. -/
def Priced (o v r e : ℕ) : Prop := 2 ^ (o + v + r + e) < 3 ^ (r + o)

/-- Clearing the common factor: priced iff
    `2^(v+e) * 2^(o+r) < 3^o * 3^r` (same exponents, regrouped). -/
theorem priced_regroup (o v r e : ℕ) :
    Priced o v r e ↔ 2 ^ (v + e) * 2 ^ (o + r) < 3 ^ o * 3 ^ r := by
  unfold Priced
  have e1 : (2 : ℕ) ^ (v + e) * 2 ^ (o + r) = 2 ^ (o + v + r + e) := by
    rw [← pow_add]; congr 1; omega
  have e2 : (3 : ℕ) ^ o * 3 ^ r = 3 ^ (r + o) := by
    rw [← pow_add]; congr 1; omega
  rw [e1, e2]

/-- Priced implies the `v+e` versus `o` comparison after cancelling
    the common `2^r` against `3^r` is NOT valid in general; instead
    the valid monotone consequence: priced is monotone decreasing
    in `v` and `e`. -/
theorem priced_mono_v {o v v' r e : ℕ} (h : Priced o v r e) (hv : v' ≤ v) :
    Priced o v' r e := by
  unfold Priced at *
  refine lt_of_le_of_lt ?_ h
  apply Nat.pow_le_pow_right (by norm_num)
  omega

theorem priced_mono_e {o v r e e' : ℕ} (h : Priced o v r e) (he : e' ≤ e) :
    Priced o v r e' := by
  unfold Priced at *
  refine lt_of_le_of_lt ?_ h
  apply Nat.pow_le_pow_right (by norm_num)
  omega

/-- Weight `3^-o` as a real. -/
noncomputable def weight (o : ℕ) : ℝ := (1 / 3 : ℝ) ^ o

theorem weight_pos (o : ℕ) : 0 < weight o := by
  unfold weight; positivity

theorem weight_succ (o : ℕ) : weight (o + 1) = weight o / 3 := by
  unfold weight; rw [pow_succ]; ring

/-- Finite geometric weight sum. -/
theorem weight_sum (n : ℕ) :
    ∑ o ∈ range n, weight o = (3 / 2) * (1 - (1 / 3 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    unfold weight
    have h : (1 / 3 : ℝ) ^ (n + 1) = (1 / 3) * (1 / 3) ^ n := by ring
    rw [h]; ring

/-- Tail bound: weights from `N` to `N+M-1` sum to at most
    `(3/2) * (1/3)^N`, uniformly in `M`.  This is the form of the
    `o > 320` tail estimate. -/
theorem weight_tail_le (N M : ℕ) :
    ∑ o ∈ Ico N (N + M), weight o ≤ (3 / 2) * (1 / 3 : ℝ) ^ N := by
  have hsum : ∑ o ∈ Ico N (N + M), weight o
      = (3 / 2) * ((1 / 3 : ℝ) ^ N - (1 / 3 : ℝ) ^ (N + M)) := by
    rw [sum_Ico_eq_sub _ (Nat.le_add_right N M)]
    rw [weight_sum, weight_sum]
    ring
  rw [hsum]
  have hpos : 0 < (1 / 3 : ℝ) ^ (N + M) := by positivity
  linarith

/-- The `o > 320` tail is far below `3.8e-8`: already
    `(3/2) * (1/3)^20 < 3.8e-8`, and `320 ≥ 20`. -/
theorem tail_o320_lt : (3 / 2 : ℝ) * (1 / 3) ^ 320 ≤ 38 / 1000000000 := by
  have h1 : (1 / 3 : ℝ) ^ 320 ≤ (1 / 3) ^ 20 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
  have h2 : (3 / 2 : ℝ) * (1 / 3) ^ 20 ≤ 38 / 1000000000 := by norm_num
  have h3 : (3 / 2 : ℝ) * (1 / 3) ^ 320 ≤ (3 / 2) * (1 / 3) ^ 20 :=
    mul_le_mul_of_nonneg_left h1 (by norm_num)
  exact le_trans h3 h2

/-- The `r ≥ 4` tail form: `(3/2) * (1/3)^30 ≤ 1.7e-14` as an exact
    rational comparison (the concrete `r`-weight identification is
    a remaining input). -/
theorem tail_r_form : (3 / 2 : ℝ) * (1 / 3) ^ 30 ≤ 17 / 1000000000000000 := by
  norm_num

/-- Numeric caps from the part statement as exact rationals, with
    their ordering. -/
theorem caps_order :
    (5152144 : ℝ) / 100000000 < 42616660 / 100000000 ∧
    (42616660 : ℝ) / 100000000 < 1 / 2 := by
  norm_num

/-- If a finite solvable-weight sum is bounded by the upper cap and
    the two tails by their bounds, the total is below the lower cap:
    the assembly arithmetic for the DP estimate. -/
theorem assembly_lt {main tailO tailR : ℝ}
    (hmain : main ≤ 5152144 / 100000000)
    (htO : tailO ≤ 38 / 1000000000)
    (htR : tailR ≤ 17 / 1000000000000000) :
    main + tailO + tailR < 42616660 / 100000000 := by
  norm_num at *
  linarith

/-- Mod-class counts: `alpha mod 243 / 81 / 27` class numbers. -/
theorem mod_class_counts :
    243 = 3 ^ 5 ∧ 81 = 3 ^ 4 ∧ 27 = 3 ^ 3 ∧ 243 / 81 = 3 ∧ 81 / 27 = 3 := by
  norm_num

end CollatzConjecture.Tau1DPSumsCore
