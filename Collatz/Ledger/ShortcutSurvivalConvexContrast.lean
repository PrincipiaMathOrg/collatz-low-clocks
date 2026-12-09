import Collatz.Ledger.ShortcutEndpointCommonHit
import Mathlib.Analysis.Convex.Mul

/-! # A one-sided three-source contrast for powered survival -/

namespace CollatzConjecture

open Function

/-- The harmonic survival weight is the reciprocal of the pulled-back endpoint. -/
theorem shortcutSurvival_div_eq_endpointScore_inv (m : ℕ) {n : ℕ} (hn : 0 < n) :
    shortcutSurvival m n / (n : ℝ) = (shortcutEndpointScore m n)⁻¹ := by
  rw [shortcutSurvival_div_eq_endpoint m hn, shortcutEndpointScore, inv_div, div_div]

private theorem shortcut_survival_power_div_eq (m p : ℕ) {n : ℕ} (hn : 0 < n) :
    shortcutSurvival m n ^ (p + 1) / (n : ℝ) =
      (shortcutSurvival m n / (n : ℝ)) ^ (p + 1) * (n : ℝ)^p := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [div_pow, pow_succ (n : ℝ)]
  field_simp

/-- On three equal-score starts spaced by two and four, the middle harmonic
weight at any positive integer power is bounded above by the adjacent weights. -/
theorem shortcut_powered_harmonic_two_sided_of_equal_scores {m n : ℕ} (hn : 0 < n)
    (p : ℕ) (hleft : shortcutEndpointScore m n = shortcutEndpointScore m (n + 2))
    (hright : shortcutEndpointScore m (n + 6) = shortcutEndpointScore m (n + 2)) :
    shortcutSurvival m (n + 2) ^ (p + 1) / ((n + 2 : ℕ) : ℝ) ≤
      (2 / 3 : ℝ) * (shortcutSurvival m n ^ (p + 1) / (n : ℝ)) +
        (1 / 3 : ℝ) * (shortcutSurvival m (n + 6) ^ (p + 1) / ((n + 6 : ℕ) : ℝ)) := by
  have hn2 : 0 < n + 2 := by omega
  have hn6 : 0 < n + 6 := by omega
  rw [shortcut_survival_power_div_eq m p hn, shortcut_survival_power_div_eq m p hn2,
    shortcut_survival_power_div_eq m p hn6,
    shortcutSurvival_div_eq_endpointScore_inv m hn,
    shortcutSurvival_div_eq_endpointScore_inv m hn2,
    shortcutSurvival_div_eq_endpointScore_inv m hn6, hleft, hright]
  let C := ((shortcutEndpointScore m (n + 2))⁻¹)^(p + 1)
  change C * ((n + 2 : ℕ) : ℝ)^p ≤
    (2 / 3 : ℝ) * (C * (n : ℝ)^p) + (1 / 3 : ℝ) * (C * ((n + 6 : ℕ) : ℝ)^p)
  have hC : 0 ≤ C := by dsimp [C, shortcutEndpointScore]; positivity
  have hmean : (2 / 3 : ℝ) * (n : ℝ) + (1 / 3 : ℝ) * ((n + 6 : ℕ) : ℝ) =
      ((n + 2 : ℕ) : ℝ) := by push_cast; ring
  have hc := (convexOn_pow (𝕜 := ℝ) p).2
    (Set.mem_Ici.mpr (show (0 : ℝ) ≤ n from Nat.cast_nonneg n))
    (Set.mem_Ici.mpr (show (0 : ℝ) ≤ (n + 6 : ℕ) from Nat.cast_nonneg (n + 6)))
    (by norm_num : 0 ≤ (2 / 3 : ℝ)) (by norm_num : 0 ≤ (1 / 3 : ℝ))
    (by norm_num : (2 / 3 : ℝ) + 1 / 3 = 1)
  simp only [smul_eq_mul, hmean] at hc
  calc
    _ ≤ C * ((2 / 3 : ℝ) * (n : ℝ)^p + (1 / 3 : ℝ) * ((n + 6 : ℕ) : ℝ)^p) :=
      mul_le_mul_of_nonneg_left hc hC
    _ = _ := by ring

/-- Equal clocks and odd counts at a common hit give the two-sided sign
at every later horizon. -/
theorem shortcut_powered_harmonic_two_sided_of_counted_common_hits {m t n : ℕ}
    (hn : 0 < n) (ht : t ≤ m) (p : ℕ)
    (hL : shortcutStep^[t] n = shortcutStep^[t] (n + 2))
    (hR : shortcutStep^[t] (n + 6) = shortcutStep^[t] (n + 2))
    (hkL : shortcutOddCount t n = shortcutOddCount t (n + 2))
    (hkR : shortcutOddCount t (n + 6) = shortcutOddCount t (n + 2)) :
    shortcutSurvival m (n + 2) ^ (p + 1) / ((n + 2 : ℕ) : ℝ) ≤
      (2 / 3 : ℝ) * (shortcutSurvival m n ^ (p + 1) / (n : ℝ)) +
        (1 / 3 : ℝ) * (shortcutSurvival m (n + 6) ^ (p + 1) / ((n + 6 : ℕ) : ℝ)) :=
  shortcut_powered_harmonic_two_sided_of_equal_scores hn p
    (shortcutEndpointScore_eq_of_same_clock_hit ht hL hkL)
    (shortcutEndpointScore_eq_of_same_clock_hit ht hR hkR)

/-- An actual unequal-clock merge can reverse the two-sided sign on incoming
weights. The three listed prefixes end at the common label eleven. -/
theorem shortcut_powered_harmonic_two_sided_positive_incoming_example :
    shortcutStep^[8] 99 = 11 ∧ shortcutStep^[8] 101 = 11 ∧ shortcutStep^[16] 105 = 11 ∧
      (2 / 3 : ℝ) * (shortcutSurvival 8 99 ^ 2 / 99) +
        (1 / 3 : ℝ) * (shortcutSurvival 16 105 ^ 2 / 105) < shortcutSurvival 8 101 ^ 2 / 101 := by
  have hL : shortcutStep^[8] 99 = 11 := by decide
  have hM : shortcutStep^[8] 101 = 11 := by decide
  have hR : shortcutStep^[16] 105 = 11 := by decide
  have hkL : shortcutOddCount 8 99 = 3 := by decide
  have hkM : shortcutOddCount 8 101 = 3 := by decide
  have hkR : shortcutOddCount 16 105 = 8 := by decide
  refine ⟨hL, hM, hR, ?_⟩
  change (2 / 3 : ℝ) * (shortcutSurvival 8 99 ^ (1 + 1) / ((99 : ℕ) : ℝ)) +
      (1 / 3 : ℝ) * (shortcutSurvival 16 105 ^ (1 + 1) / ((105 : ℕ) : ℝ)) <
        shortcutSurvival 8 101 ^ (1 + 1) / ((101 : ℕ) : ℝ)
  rw [shortcut_survival_power_div_eq 8 1 (by decide : 0 < (99 : ℕ)),
    shortcut_survival_power_div_eq 8 1 (by decide : 0 < (101 : ℕ)),
    shortcut_survival_power_div_eq 16 1 (by decide : 0 < (105 : ℕ)),
    shortcutSurvival_div_eq_endpoint 8 (by decide : 0 < (99 : ℕ)),
    shortcutSurvival_div_eq_endpoint 8 (by decide : 0 < (101 : ℕ)),
    shortcutSurvival_div_eq_endpoint 16 (by decide : 0 < (105 : ℕ))]
  norm_num [hL, hM, hR, hkL, hkM, hkR]

#print axioms shortcutSurvival_div_eq_endpointScore_inv
#print axioms shortcut_powered_harmonic_two_sided_of_equal_scores
#print axioms shortcut_powered_harmonic_two_sided_of_counted_common_hits
#print axioms shortcut_powered_harmonic_two_sided_positive_incoming_example

end CollatzConjecture
