import Mathlib
import Collatz.Community.Ledger.RealPlaceDplus

/-! # (D+) on the sublinear range `1 ≤ t ≤ k^{3/4}`

Corollary of `RealPlaceDplus.real_place_Dplus` (`k ≥ 20 t`): when `k < 20 t` and `t⁴ ≤ k³` the
frequency index is bounded (`t < 8000`), so `ε_k(t) ≤ 1` suffices.

Why this range suffices for n-654253c9bb §4 (paper, not in Lean): in
`Σ_{j ∈ J} b_{k,j} = Σ_t Σ_{s ∈ J - t} V_k(s, t)` with `J = [k/2 - W, k/2 + W]`, a `t` with
`|t| > 3W` only meets `s` with `|s - k/2| > 2W`, where `|V_k(s, t)| ≤ P(S = s)`; these terms total at
most `(2W + 1) P(|S - k/2| > 2W) ≤ 2(2W + 1) k^{-32}` for `W = 2√(k ln k)`. So the window identity
needs `ε_k(t)` only for `T < |t| ≤ 3W = O(√(k log k))`, inside `t ≤ k^{3/4}` for large `k`.
The `t ≤ 0` half (Tao's Prop. 1.17) and (G) are not in Lean. Collatz is not proved. -/

namespace CollatzConjecture.RealPlaceDplusRange
open Real CollatzConjecture.RealPlaceDplus

/-- **(D+) on every sublinear range `t ≤ k^{3/4}`.** For every `A` there is `C` with
`ε_k(t) = Σ_s |V_k(s, t)| ≤ C t^{-A}` whenever `1 ≤ t` and `t⁴ ≤ k³`. This covers the range
`|t| ≤ 3W = 6 √(k ln k) + 3` that the window identity of n-654253c9bb §4 uses once `k` is large. -/
theorem real_place_Dplus_sublinear (A : ℝ) : ∃ C : ℝ, ∀ t k : ℕ, 1 ≤ t → t ^ 4 ≤ k ^ 3 →
    TV k ((3 : ℝ) ^ t / 2) ≤ C * (t : ℝ) ^ (-A) := by
  obtain ⟨C, hC⟩ := real_place_Dplus A
  refine ⟨max C 0 + (8000 : ℝ) ^ (max A 0), fun t k ht hk => ?_⟩
  have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have htp : (0 : ℝ) < t := by linarith
  have hnA : 0 ≤ (t : ℝ) ^ (-A) := Real.rpow_nonneg htp.le _
  have h8 : (0 : ℝ) ≤ (8000 : ℝ) ^ (max A 0) := Real.rpow_nonneg (by norm_num) _
  by_cases h20 : 20 * t ≤ k
  · have := hC t k ht h20
    have : C * (t : ℝ) ^ (-A) ≤ max C 0 * (t : ℝ) ^ (-A) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hnA
    nlinarith
  · -- then `t < 8000`, and `ε ≤ 1 ≤ 8000^{max A 0} t^{-A}`
    have hk20 : k < 20 * t := by omega
    have ht8 : t < 8000 := by
      by_contra h
      push_neg at h
      have h1 : k ^ 3 < (20 * t) ^ 3 := Nat.pow_lt_pow_left hk20 (by norm_num)
      have h2 : (20 * t) ^ 3 = 8000 * t ^ 3 := by ring
      have h3 : 8000 * t ^ 3 ≤ t * t ^ 3 := Nat.mul_le_mul_right _ h
      have h4 : t * t ^ 3 = t ^ 4 := by ring
      omega
    have ht8r : (t : ℝ) ≤ 8000 := by exact_mod_cast ht8.le
    have hTV := TV_le_one k ((3 : ℝ) ^ t / 2)
    -- `1 ≤ 8000^B t^{-A}` with `B = max A 0`
    have key : (1 : ℝ) ≤ (8000 : ℝ) ^ (max A 0) * (t : ℝ) ^ (-A) := by
      rcases le_or_gt 0 A with hA | hA
      · rw [max_eq_left hA, Real.rpow_neg htp.le, ← div_eq_mul_inv, le_div_iff₀
          (Real.rpow_pos_of_pos htp A), one_mul]
        exact Real.rpow_le_rpow htp.le ht8r hA
      · rw [max_eq_right hA.le, Real.rpow_zero, one_mul]
        exact Real.one_le_rpow htr (by linarith)
    have hC0 : 0 ≤ max C 0 * (t : ℝ) ^ (-A) := mul_nonneg (le_max_right _ _) hnA
    nlinarith

end CollatzConjecture.RealPlaceDplusRange
