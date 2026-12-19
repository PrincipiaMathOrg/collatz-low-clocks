import Mathlib

/-!
Windowed Mobius defect sufficient condition
(lean-7dfa6d98a26f, thinking-f n-a49e00e98f; companion to
landed SignedTelescopingBound, not a duplicate).

For `g` in `[lo, hi]`, `c >= 0`, `s = a - lo*c >= 0`,
`D_lo = c*lo + d > 0`, `D_hi = c*hi + d`,
`A = a*lo + b - lo*(c*lo + d)`, the defect-perturbed Mobius
step `g' = (a*g + b + C)/(c*g + d)` satisfies, for
`e = g - lo >= 0`, `e' = g' - lo`,

  `e' >= alpha * e + psi(C)`,

where `alpha = s / D_hi` and
`psi(C) = (A + C)/D_hi` if `A + C >= 0`, else `(A + C)/D_lo`.
The `W`-step unrolling is
`e_{t+W} >= alpha^W * e_t + sum_{j<W} alpha^(W-1-j) psi(C_{t+j})`.

No stochasticity.  Persistence / uniform gamma / StepOnS are
NOT established by this file.
-/

namespace WindowedMobiusDefect

/-- Nonnegative numerator: larger denominator, smaller value. -/
theorem div_le_div_of_denom_le {x D E : ℝ} (hx : 0 ≤ x)
    (hD : 0 < D) (hDE : D ≤ E) : x / E ≤ x / D := by
  have hE : 0 < E := hD.trans_le hDE
  rw [div_le_div_iff₀ hE hD]
  exact mul_le_mul_of_nonneg_left hDE hx

/-- Nonpositive numerator: smaller denominator, smaller value. -/
theorem div_le_div_of_denom_ge {x D E : ℝ} (hx : x ≤ 0)
    (hD : 0 < D) (hDE : D ≤ E) : x / D ≤ x / E := by
  have hE : 0 < E := hD.trans_le hDE
  rw [div_le_div_iff₀ hD hE]
  exact mul_le_mul_of_nonpos_left hDE hx

/-- One-step windowed defect lower bound. -/
theorem step_ge {a b c d lo hi g gnext C : ℝ}
    (hc : 0 ≤ c) (hlohi : lo ≤ hi)
    (hs : 0 ≤ a - lo * c) (hDlo : 0 < c * lo + d)
    (hg : lo ≤ g) (hghi : g ≤ hi)
    (hgnext : gnext = (a * g + b + C) / (c * g + d)) :
    (a - lo * c) / (c * hi + d) * (g - lo) +
        (if 0 ≤ (a * lo + b - lo * (c * lo + d)) + C
         then ((a * lo + b - lo * (c * lo + d)) + C) / (c * hi + d)
         else ((a * lo + b - lo * (c * lo + d)) + C) / (c * lo + d))
      ≤ gnext - lo := by
  set s : ℝ := a - lo * c with hsdef
  set A : ℝ := a * lo + b - lo * (c * lo + d) with hAdef
  have hD : 0 < c * g + d := by
    have : c * lo ≤ c * g := mul_le_mul_of_nonneg_left hg hc
    linarith
  have hDhi : c * g + d ≤ c * hi + d := by
    have : c * g ≤ c * hi := mul_le_mul_of_nonneg_left hghi hc
    linarith
  have hDlo_le : c * lo + d ≤ c * g + d := by
    have : c * lo ≤ c * g := mul_le_mul_of_nonneg_left hg hc
    linarith
  have hDhipos : 0 < c * hi + d := hD.trans_le hDhi
  have heq : gnext - lo = (s * (g - lo) + (A + C)) / (c * g + d) := by
    rw [hgnext, eq_div_iff (ne_of_gt hD), sub_mul,
      div_mul_cancel₀ _ (ne_of_gt hD), hsdef, hAdef]
    ring
  have hsplit : (s * (g - lo) + (A + C)) / (c * g + d) =
      s * (g - lo) / (c * g + d) + (A + C) / (c * g + d) :=
    add_div _ _ _
  rw [heq, hsplit]
  have hterm1 : s / (c * hi + d) * (g - lo) ≤
      s * (g - lo) / (c * g + d) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_denom_le
      (mul_nonneg hs (by linarith)) hD hDhi
  have hterm2 : (if 0 ≤ A + C then (A + C) / (c * hi + d)
        else (A + C) / (c * lo + d)) ≤ (A + C) / (c * g + d) := by
    by_cases hAC : 0 ≤ A + C
    · rw [if_pos hAC]
      exact div_le_div_of_denom_le hAC hD hDhi
    · rw [if_neg hAC]
      exact div_le_div_of_denom_ge (le_of_not_ge hAC) hDlo hDlo_le
  exact add_le_add hterm1 hterm2

/-- `W`-step unrolling of any one-step bound
`e (t+1) >= alpha * e t + psi (C t)` with `alpha >= 0`. -/
theorem unroll_ge {alpha : ℝ} (halpha : 0 ≤ alpha)
    (e C : ℕ → ℝ) (psi : ℝ → ℝ)
    (hstep : ∀ t, alpha * e t + psi (C t) ≤ e (t + 1))
    (t W : ℕ) :
    alpha ^ W * e t +
        ∑ j ∈ Finset.range W, alpha ^ (W - 1 - j) * psi (C (t + j))
      ≤ e (t + W) := by
  induction W generalizing t with
  | zero => simp
  | succ W ih =>
    have h1 : alpha * e (t + W) + psi (C (t + W)) ≤ e (t + W + 1) :=
      hstep (t + W)
    have h2 := ih t
    have h3 : alpha * (alpha ^ W * e t +
          ∑ j ∈ Finset.range W, alpha ^ (W - 1 - j) * psi (C (t + j)))
        ≤ alpha * e (t + W) :=
      mul_le_mul_of_nonneg_left h2 halpha
    have hsum : alpha * (∑ j ∈ Finset.range W,
          alpha ^ (W - 1 - j) * psi (C (t + j))) =
        ∑ j ∈ Finset.range W, alpha ^ (W - j) * psi (C (t + j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_range] at hj
      have hexp : W - j = (W - 1 - j) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    have hgoal : alpha ^ (W + 1) * e t +
          ∑ j ∈ Finset.range (W + 1),
            alpha ^ (W + 1 - 1 - j) * psi (C (t + j)) =
        alpha * (alpha ^ W * e t +
          ∑ j ∈ Finset.range W, alpha ^ (W - 1 - j) * psi (C (t + j)))
          + psi (C (t + W)) := by
      have hlast : alpha ^ (W + 1 - 1 - W) * psi (C (t + W)) =
          psi (C (t + W)) := by simp
      have hterm : ∀ j ∈ Finset.range W,
          alpha ^ (W + 1 - 1 - j) * psi (C (t + j)) =
            alpha ^ (W - j) * psi (C (t + j)) := by
        intro j hj
        simp only [Finset.mem_range] at hj
        have : W + 1 - 1 - j = W - j := by omega
        rw [this]
      have hpow : alpha ^ (W + 1) * e t = alpha * (alpha ^ W * e t) := by
        rw [pow_succ']; ring
      rw [mul_add, hsum, Finset.sum_range_succ, hlast,
        Finset.sum_congr rfl hterm, hpow]
      ring
    have htW : t + (W + 1) = t + W + 1 := by ring
    rw [htW, hgoal]
    linarith [h1, h3]

end WindowedMobiusDefect
