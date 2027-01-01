import Mathlib

/- OA7 boundary gap-bound abstract chunk for lean-f2b0a50c1ba2
   (lean-f prep, do-not-submit until Oa7SignKLadder lands).
   Source paper note n-233a71d896: A_j = P_j / 2^{G_j} with
   P_j odd, val integer, |val - A_j| >= 2^{-G_j}, combined
   with an upper bound C / 2^{G_{j+1}} to bound the gap.
   This file proves the abstract lower-bound / combine /
   geometric-sum steps only; the A_K - A_j tail estimate and
   finite E-type enumeration are NOT in this file.
   Hypotheses explicit; absorption NOT asserted. -/

namespace Collatz.Community.Ledger.Oa7GapBound

open Finset

/-- The numerator `val * 2^G - P` is odd when `G ≥ 1` and
    `P` is odd. -/
theorem numerator_odd {v P : ℤ} {G : ℕ} (hG : 1 ≤ G)
    (hP : Odd P) : Odd (v * 2 ^ G - P) := by
  obtain ⟨t, ht⟩ := hP
  obtain ⟨u, hu⟩ : ∃ u : ℤ, (2 : ℤ) ^ G = 2 * u :=
    ⟨2 ^ (G - 1), by
      rw [← pow_succ']
      congr 1
      omega⟩
  refine ⟨v * u - t - 1, ?_⟩
  rw [hu, ht]
  ring

/-- An odd integer has absolute value at least 1. -/
theorem one_le_abs_odd {n : ℤ} (hn : Odd n) : 1 ≤ |n| := by
  obtain ⟨t, ht⟩ := hn
  rw [ht]
  by_cases h : 0 ≤ 2 * t + 1
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_neg (by omega)]; omega

/-- Gap lower bound: integer `v` is at distance at least
    `1 / 2^G` from `P / 2^G` with `P` odd, `G ≥ 1`. -/
theorem gap_lower {v P : ℤ} {G : ℕ} (hG : 1 ≤ G)
    (hP : Odd P) :
    1 / (2 : ℚ) ^ G ≤ |(v : ℚ) - P / (2 : ℚ) ^ G| := by
  have hodd := numerator_odd (v := v) hG hP
  have h1 : (1 : ℚ) ≤ |((v * 2 ^ G - P : ℤ) : ℚ)| := by
    have h2 := one_le_abs_odd hodd
    have h3 : ((1 : ℤ) : ℚ) ≤ ((|v * 2 ^ G - P| : ℤ) : ℚ) := by
      exact_mod_cast h2
    push_cast at h3
    push_cast
    exact h3
  have hpos : (0 : ℚ) < (2 : ℚ) ^ G := by positivity
  have heq : (v : ℚ) - P / (2 : ℚ) ^ G
      = ((v * 2 ^ G - P : ℤ) : ℚ) / (2 : ℚ) ^ G := by
    have hne : (2 : ℚ) ^ G ≠ 0 := ne_of_gt hpos
    field_simp [hne]
    push_cast
    ring
  rw [heq, abs_div, abs_of_pos hpos]
  refine (div_le_iff₀ hpos).mpr ?_
  rw [div_mul_cancel₀ _ (ne_of_gt hpos)]
  exact h1

/-- Combine lower and upper bounds: `1 / 2^G ≤ C / 2^{Gn}`
    gives `2^{Gn} ≤ C * 2^G`. -/
theorem gap_combine {C : ℚ} {G Gn : ℕ}
    (h : 1 / (2 : ℚ) ^ G ≤ C / (2 : ℚ) ^ Gn) :
    (2 : ℚ) ^ Gn ≤ C * (2 : ℚ) ^ G := by
  have hG : (0 : ℚ) < (2 : ℚ) ^ G := by positivity
  have hGn : (0 : ℚ) < (2 : ℚ) ^ Gn := by positivity
  have h2 := mul_le_mul_of_nonneg_right h
    (le_of_lt (mul_pos hG hGn))
  have hneG : (2 : ℚ) ^ G ≠ 0 := ne_of_gt hG
  have hneGn : (2 : ℚ) ^ Gn ≠ 0 := ne_of_gt hGn
  field_simp [hneG, hneGn] at h2
  linarith

/-- Gap form: with `Gn = G + d`, the combine step gives
    `2^d ≤ C`, i.e. the gap `d = G_{j+1} - G_j` is bounded
    by the explicit constant `C`. -/
theorem gap_pow_le {C : ℚ} {G d : ℕ}
    (h : 1 / (2 : ℚ) ^ G ≤ C / (2 : ℚ) ^ (G + d)) :
    (2 : ℚ) ^ d ≤ C := by
  have h1 := gap_combine h
  rw [pow_add] at h1
  have hpos : (0 : ℚ) < (2 : ℚ) ^ G := by positivity
  have h2 : (2 : ℚ) ^ G * (2 : ℚ) ^ d ≤ (2 : ℚ) ^ G * C := by
    linarith [h1]
  exact le_of_mul_le_mul_left h2 hpos

/-- Geometric sum closed form for ratio `3 / 2`. -/
theorem geom_three_half_eq (n : ℕ) :
    ∑ r ∈ Finset.range n, (3 / 2 : ℚ) ^ r
      = 2 * ((3 / 2 : ℚ) ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Geometric sum upper bound used in the tail estimate:
    `∑_{r<n} (3/2)^r ≤ 2 * (3/2)^n`. -/
theorem geom_three_half_le (n : ℕ) :
    ∑ r ∈ Finset.range n, (3 / 2 : ℚ) ^ r
      ≤ 2 * (3 / 2 : ℚ) ^ n := by
  rw [geom_three_half_eq]
  have h : (0 : ℚ) < (3 / 2 : ℚ) ^ n := by positivity
  linarith

/-- The `j = 0` case: `val ≥ 4` and `|val - 1| ≤ C / 2^{G1}`
    give `3 * 2^{G1} ≤ C`. -/
theorem gap_zero_case {v : ℤ} {C : ℚ} {G1 : ℕ}
    (hv : 4 ≤ v) (h : |(v : ℚ) - 1| ≤ C / (2 : ℚ) ^ G1) :
    3 * (2 : ℚ) ^ G1 ≤ C := by
  have h3 : (3 : ℚ) ≤ |(v : ℚ) - 1| := by
    rw [abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ v - 1))]
    have : (4 : ℚ) ≤ v := by exact_mod_cast hv
    linarith
  have hpos : (0 : ℚ) < (2 : ℚ) ^ G1 := by positivity
  have h4 : (3 : ℚ) ≤ C / (2 : ℚ) ^ G1 := le_trans h3 h
  rw [le_div_iff₀ hpos] at h4
  linarith

end Collatz.Community.Ledger.Oa7GapBound
