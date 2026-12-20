import Mathlib

/-!
Greedy sandwich core for the optimal alpha rate
(part `lean-7733615459ad`, source note `n-d1ebf0dc7a`).

This formalizes the isolated-negative pairing argument behind
`G_L ≤ A(L) ≤ G_L + 1/6`, the phase-reward bounds, and the
`lambda* = 1 / (6 * log 3)` algebra.  The surviving-word dynamics
(phase determinism, greedy survival, `alpha_b = G_L - ∑ d_j`, and
`A(L)` being the maximum) and Weyl equidistribution for the
asymptotic rate are explicit hypotheses / named unproved links here,
not imported or proved.  Neither open step is discharged.
-/

namespace GreedySandwichCore

open Finset

/-- Pairing lemma: if every term exceeds `-1/6` and every negative
term is compensated by its successor, any finite initial sum
exceeds `-1/6`.  This is the abstract form of the isolated-negative
pairing in `n-d1ebf0dc7a` §2: negative `d_j` occur only at
`theta_j > log 2`, `m_j = 0`, are isolated, satisfy
`d_j + d_{j+1} ≥ exp (-theta_j) / 9 > 0`, and the only possible
unpaired negative term is the last one, `> -1/6`. -/
theorem sum_range_ge_neg_sixth :
    ∀ (L : ℕ) (d : ℕ → ℝ),
      (∀ j, -(1 / 6 : ℝ) < d j) →
      (∀ j, d j < 0 → 0 ≤ d j + d (j + 1)) →
      -(1 / 6 : ℝ) ≤ ∑ j ∈ Finset.range L, d j := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro d hb hp
    rcases L with _ | _ | n
    · simp only [Finset.sum_range_zero]
      norm_num
    · rw [Finset.sum_range_one]
      exact le_of_lt (hb 0)
    · by_cases h0 : 0 ≤ d 0
      · have htail := ih (n + 1) (by omega) (fun j => d (j + 1))
          (fun j => hb (j + 1))
          (fun j hj => by
            have := hp (j + 1) hj
            simpa [add_assoc] using this)
        rw [Finset.sum_range_succ']
        simp only [Finset.sum_range_succ] at htail ⊢
        linarith
      · have hneg : d 0 < 0 := lt_of_not_ge h0
        have hpair := hp 0 hneg
        have htail := ih n (by omega) (fun j => d (j + 2))
          (fun j => hb (j + 2))
          (fun j hj => by
            have := hp (j + 2) hj
            simpa [add_assoc] using this)
        have hsplit : ∑ j ∈ Finset.range (n + 2), d j
            = d 0 + d 1 + ∑ j ∈ Finset.range n, d (j + 2) := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          simp [Finset.sum_range_succ, add_assoc, add_comm, add_left_comm]
        rw [hsplit]
        linarith

/-- Greedy reward at phase `theta`: `(1/3) * exp (-theta)` below
`log 2`, else `0`, as in `n-d1ebf0dc7a` §1. -/
noncomputable def greedyReward (theta : ℝ) : ℝ :=
  if theta < Real.log 2 then (1 / 3) * Real.exp (-theta) else 0

theorem greedyReward_nonneg (theta : ℝ) : 0 ≤ greedyReward theta := by
  unfold greedyReward
  split_ifs with h
  · positivity
  · exact le_refl 0

theorem greedyReward_of_lt {theta : ℝ} (h : theta < Real.log 2) :
    greedyReward theta = (1 / 3) * Real.exp (-theta) := by
  unfold greedyReward
  rw [if_pos h]

theorem greedyReward_of_ge {theta : ℝ} (h : Real.log 2 ≤ theta) :
    greedyReward theta = 0 := by
  unfold greedyReward
  rw [if_neg (not_lt.mpr h)]

/-- The unpaired last negative term exceeds `-1/6`: at a bad phase
`theta > log 2`, `d = -(1/3) * exp (-theta) * 3^(-k)` with `k ≥ 0`
satisfies `d > -1/6`, since `exp (-theta) < 1/2` and `3^(-k) ≤ 1`. -/
theorem neg_term_gt_neg_sixth {theta : ℝ} {k : ℕ}
    (h : Real.log 2 < theta) :
    -(1 / 6 : ℝ) < -(1 / 3) * Real.exp (-theta) * (3 : ℝ) ^ (-(k : ℤ)) := by
  have hexp : Real.exp (-theta) < 1 / 2 := by
    have h2 : (2 : ℝ) < Real.exp theta := by
      rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
      exact Real.exp_lt_exp.mpr h
    have := one_div_lt_one_div_of_lt (show (0 : ℝ) < 2 by norm_num) h2
    simpa [Real.exp_neg, one_div] using this
  have hpow : (3 : ℝ) ^ (-(k : ℤ)) ≤ 1 := by
    apply zpow_le_one_of_nonpos₀ (by norm_num)
    simp
  have hpos : 0 < Real.exp (-theta) := Real.exp_pos _
  have hpowpos : 0 < (3 : ℝ) ^ (-(k : ℤ)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hpow (le_of_lt hpos),
    mul_pos hpos hpowpos]

/-- Pair compensation: if `d_j = -(1/3) * exp (-theta) * 3^(-k)`,
`k ≥ 0`, and `d_{j+1} ≥ (4/9) * exp (-theta)`, then
`d_j + d_{j+1} ≥ exp (-theta) / 9 > 0`. -/
theorem pair_compensation {theta dj dj1 : ℝ} {k : ℕ}
    (hdj : dj = -(1 / 3) * Real.exp (-theta) * (3 : ℝ) ^ (-(k : ℤ)))
    (hdj1 : (4 / 9) * Real.exp (-theta) ≤ dj1) :
    Real.exp (-theta) / 9 ≤ dj + dj1 := by
  have hpow : (3 : ℝ) ^ (-(k : ℤ)) ≤ 1 := by
    apply zpow_le_one_of_nonpos₀ (by norm_num)
    simp
  have hpos : 0 < Real.exp (-theta) := Real.exp_pos _
  rw [hdj]
  nlinarith [mul_le_mul_of_nonneg_left hpow (le_of_lt hpos)]

/-- Sandwich assembly.  `G` is the greedy total `G_L`, `A` is
`A(L)`, `alpha` ranges over surviving words.  Explicit hypotheses:
the greedy word attains `alpha = G` and is dominated by `A`
(greedy survival + maximality), every word satisfies
`alpha b = G - ∑ j < L, d b j` with the pairing hypotheses on
`d b`, and `A` is an upper bound for the word values in the
least-upper-bound sense needed for the conclusion.  Conclusion:
`G ≤ A ≤ G + 1/6`. -/
theorem sandwich {Word : Type*} {L : ℕ} {G A : ℝ}
    (alpha : Word → ℝ) (d : Word → ℕ → ℝ) (greedy : Word)
    (hgreedy : alpha greedy = G)
    (hA_ge : alpha greedy ≤ A)
    (hA_ub : (∀ b, alpha b ≤ G + 1 / 6) → A ≤ G + 1 / 6)
    (halpha : ∀ b, alpha b = G - ∑ j ∈ Finset.range L, d b j)
    (hb : ∀ b j, -(1 / 6 : ℝ) < d b j)
    (hp : ∀ b j, d b j < 0 → 0 ≤ d b j + d b (j + 1)) :
    G ≤ A ∧ A ≤ G + 1 / 6 := by
  constructor
  · rw [← hgreedy]; exact hA_ge
  · apply hA_ub
    intro b
    rw [halpha b]
    have hsum := sum_range_ge_neg_sixth L (d b) (hb b) (hp b)
    linarith

/-- Rate algebra: `(1 / (3 * log 3)) * (1 - 1/2) = 1 / (6 * log 3)`,
the value of `(1 / log 3) * ∫₀^{log 2} (1/3) exp (-theta) d theta`
once equidistribution supplies the limit of `G_L / L`.  The
equidistribution limit itself is not proved here. -/
theorem lambda_star_algebra :
    (1 / (3 * Real.log 3)) * (1 - 1 / 2) = 1 / (6 * Real.log 3) := by
  have h : Real.log 3 ≠ 0 := by
    apply ne_of_gt
    apply Real.log_pos
    norm_num
  field_simp
  ring

/-- Sandwich plus a greedy-rate limit gives the `A(L)` rate: if
`G_L / L → lambda` and `G_L ≤ A_L ≤ G_L + 1/6` for all `L ≥ 1`,
then `A_L / L → lambda`.  Equidistribution supplying the greedy
limit (with `lambda = 1 / (6 * log 3)`) is an explicit hypothesis. -/
theorem rate_of_sandwich {G A : ℕ → ℝ} {lambda : ℝ}
    (hsand : ∀ L, 1 ≤ L → G L ≤ A L ∧ A L ≤ G L + 1 / 6)
    (hG : Filter.Tendsto (fun L : ℕ => G L / L) Filter.atTop
      (nhds lambda)) :
    Filter.Tendsto (fun L : ℕ => A L / L) Filter.atTop
      (nhds lambda) := by
  have hdiff : Filter.Tendsto (fun L : ℕ => A L / L - G L / L)
      Filter.atTop (nhds 0) := by
    have hbound : ∀ᶠ L : ℕ in Filter.atTop,
        ‖A L / L - G L / L‖ ≤ (1 / 6 : ℝ) / L := by
      filter_upwards [Filter.eventually_ge_atTop 1] with L hL
      have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
      have h := hsand L hL
      have hdiff_eq : A L / L - G L / L = (A L - G L) / L := by
        rw [sub_div]
      rw [hdiff_eq, Real.norm_eq_abs, abs_le]
      constructor
      · have hle := mul_le_mul_of_nonneg_right
          (show (-(1 / 6 : ℝ)) ≤ A L - G L by linarith [h.1, h.2])
          (le_of_lt (inv_pos.mpr hLpos))
        simpa [div_eq_mul_inv, neg_div] using hle
      · have hle := mul_le_mul_of_nonneg_right
          (show A L - G L ≤ (1 / 6 : ℝ) by linarith [h.1, h.2])
          (le_of_lt (inv_pos.mpr hLpos))
        simpa [div_eq_mul_inv] using hle
    have hlim : Filter.Tendsto (fun L : ℕ => (1 / 6 : ℝ) / L)
        Filter.atTop (nhds 0) := by
      have h1 := tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / 6 : ℝ)
      simpa [div_eq_mul_inv, one_div] using h1
    exact squeeze_zero_norm' hbound hlim
  have hsum := hG.add hdiff
  simpa [add_sub_cancel] using hsum

end GreedySandwichCore
