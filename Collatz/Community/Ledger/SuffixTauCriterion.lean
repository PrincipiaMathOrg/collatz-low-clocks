import Mathlib

/-!
Suffix terminal bound (abstract favourable-mass form) and sharp aligned
ratio tau criterion, for part lean-47df39702009 (note n-5a841a4d23).

The note's H_i is a unit weighted average; the terminal bound
`|H| <= 0.362` at height `>= 10.53` is not formalized here because the
note does not define `w_p`, `C_p`, or height. What is proved:
- the sharp aligned ratio bound `a*sqrt(1-t^2) + t*sqrt(1-a^2) <= 1`
  for `a,t in [0,1]`, strict when `t < sqrt(1-a^2)`, equality at
  `t = sqrt(1-a^2)`;
- the abstract suffix/favourable-mass bound: a convex combination
  with favourable mass `m` on a part bounded by `r` is bounded by
  `1 - m*(1-r)`.
-/

namespace CollatzConjecture.SuffixTauCriterion

/-- Sharp aligned ratio bound (Cauchy-Schwarz form). -/
theorem aligned_ratio_le_one {a t : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    a * Real.sqrt (1 - t ^ 2) + t * Real.sqrt (1 - a ^ 2) ≤ 1 := by
  set x : ℝ := Real.sqrt (1 - a ^ 2) with hx
  set y : ℝ := Real.sqrt (1 - t ^ 2) with hy
  have hx2 : x ^ 2 = 1 - a ^ 2 := by
    rw [hx, Real.sq_sqrt (by nlinarith only [ha0, ha1])]
  have hy2 : y ^ 2 = 1 - t ^ 2 := by
    rw [hy, Real.sq_sqrt (by nlinarith only [ht0, ht1])]
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hnn : 0 ≤ a * y + t * x := by positivity
  have hsq : (a * y + t * x) ^ 2 ≤ 1 := by
    have hcauchy : (a * y + t * x) ^ 2 ≤ (a ^ 2 + t ^ 2) * (y ^ 2 + x ^ 2) := by
      nlinarith only [sq_nonneg (a * x - t * y)]
    have hprod : (a ^ 2 + t ^ 2) * (y ^ 2 + x ^ 2)
        = 1 - (a ^ 2 + t ^ 2 - 1) ^ 2 := by
      rw [hx2, hy2]
      ring
    nlinarith only [hcauchy, hprod, sq_nonneg (a ^ 2 + t ^ 2 - 1)]
  nlinarith only [hsq, hnn]

/-- Strict aligned ratio bound under the tau criterion
`t < sqrt(1 - a^2)`. -/
theorem aligned_ratio_lt_one_of_tau_lt {a t : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hcrit : t < Real.sqrt (1 - a ^ 2)) :
    a * Real.sqrt (1 - t ^ 2) + t * Real.sqrt (1 - a ^ 2) < 1 := by
  set x : ℝ := Real.sqrt (1 - a ^ 2) with hx
  set y : ℝ := Real.sqrt (1 - t ^ 2) with hy
  have hx2 : x ^ 2 = 1 - a ^ 2 := by
    rw [hx, Real.sq_sqrt (by nlinarith only [ha0, ha1])]
  have hy2 : y ^ 2 = 1 - t ^ 2 := by
    rw [hy, Real.sq_sqrt (by nlinarith only [ht0, ht1])]
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hnn : 0 ≤ a * y + t * x := by positivity
  have hsum : a ^ 2 + t ^ 2 < 1 := by
    have h1 : t ^ 2 < x ^ 2 := by
      apply sq_lt_sq' _ hcrit
      nlinarith only [ht0, hx0, hcrit]
    nlinarith only [h1, hx2]
  have hsq : (a * y + t * x) ^ 2 < 1 := by
    have hcauchy : (a * y + t * x) ^ 2 ≤ (a ^ 2 + t ^ 2) * (y ^ 2 + x ^ 2) := by
      nlinarith only [sq_nonneg (a * x - t * y)]
    have hprod : (a ^ 2 + t ^ 2) * (y ^ 2 + x ^ 2)
        = 1 - (a ^ 2 + t ^ 2 - 1) ^ 2 := by
      rw [hx2, hy2]
      ring
    have hne : (a ^ 2 + t ^ 2 - 1) ^ 2 > 0 := by
      apply sq_pos_of_ne_zero
      nlinarith only [hsum]
    nlinarith only [hcauchy, hprod, hne]
  nlinarith only [hsq, hnn]

/-- Sharpness: at `t = sqrt(1 - a^2)` the aligned ratio equals 1. -/
theorem aligned_ratio_eq_one_of_tau_eq {a t : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hcrit : t = Real.sqrt (1 - a ^ 2)) :
    a * Real.sqrt (1 - t ^ 2) + t * Real.sqrt (1 - a ^ 2) = 1 := by
  have ht2 : t ^ 2 = 1 - a ^ 2 := by
    rw [hcrit, Real.sq_sqrt (by nlinarith only [ha0, ha1])]
  have h1 : Real.sqrt (1 - t ^ 2) = a := by
    have h2 : (1 : ℝ) - t ^ 2 = a ^ 2 := by nlinarith only [ht2]
    rw [h2, Real.sqrt_sq ha0]
  rw [h1, ← hcrit]
  nlinarith only [ht2]

/-- Abstract suffix bound: favourable mass `m` on a part bounded by
`r`, remaining mass bounded by 1, gives `|H| <= 1 - m*(1-r)`. -/
theorem suffix_favourable_mass_bound {H u v m r : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hH : H = (1 - m) * u + m * v) (hu : |u| ≤ 1) (hv : |v| ≤ r) :
    |H| ≤ 1 - m * (1 - r) := by
  rw [hH]
  calc |(1 - m) * u + m * v| ≤ |(1 - m) * u| + |m * v| := abs_add_le _ _
    _ = (1 - m) * |u| + m * |v| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hm1]),
          abs_of_nonneg hm0]
    _ ≤ (1 - m) * 1 + m * r := by
        have h1 : (1 - m) * |u| ≤ (1 - m) * 1 :=
          mul_le_mul_of_nonneg_left hu (by linarith only [hm1])
        have h2 : m * |v| ≤ m * r := mul_le_mul_of_nonneg_left hv hm0
        linarith only [h1, h2]
    _ = 1 - m * (1 - r) := by ring

/-- Terminal numeric form: favourable mass at least `0.638` on a part
bounded by `0` (or any mass/radius pair with `m*(1-r) >= 0.638`)
gives `|H| <= 0.362`. The height hypothesis that would supply
`m*(1-r) >= 0.638` is left as an explicit hypothesis. -/
theorem suffix_terminal_numeric {H u v m r : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hH : H = (1 - m) * u + m * v) (hu : |u| ≤ 1) (hv : |v| ≤ r)
    (hmass : (0.638 : ℝ) ≤ m * (1 - r)) :
    |H| ≤ 0.362 := by
  have h := suffix_favourable_mass_bound hm0 hm1 hr0 hr1 hH hu hv
  linarith only [h, hmass]

/-- Terminal geometric sum bound: `W ∈ {1820,1821}`, `ζ^2187=1`,
`ζ≠1`, `‖ζ‖=1` gives `‖Σ_{m<W} ζ^m‖ ≤ 367` by period complementation
(`2187-W ≤ 367`). This is (3) of sg2/suffix.md at `R=15`. -/
theorem geom_terminal_bound {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hpow : ζ ^ 2187 = 1)
    (hne : ζ ≠ 1) {W : ℕ} (hW : W = 1820 ∨ W = 1821) :
    ‖∑ m ∈ Finset.range W, ζ ^ m‖ ≤ 367 := by
  have hWle : W ≤ 2187 := by rcases hW with rfl | rfl <;> norm_num
  have hfull : ∑ m ∈ Finset.range 2187, ζ ^ m = 0 := by
    have h := geom_sum_mul ζ 2187
    rw [hpow] at h
    have hne' : ζ - 1 ≠ 0 := sub_ne_zero.mpr hne
    have h2 : (∑ m ∈ Finset.range 2187, ζ ^ m) * (ζ - 1) = 0 := by
      rw [h]; norm_num
    exact (mul_eq_zero.mp h2).resolve_right hne'
  have hsplit := Finset.sum_range_add_sum_Ico (fun m => ζ ^ m) hWle
  rw [hfull] at hsplit
  have heq : ∑ m ∈ Finset.range W, ζ ^ m
      = -∑ m ∈ Finset.Ico W 2187, ζ ^ m := by
    linear_combination hsplit
  rw [heq, norm_neg]
  calc ‖∑ m ∈ Finset.Ico W 2187, ζ ^ m‖
      ≤ ∑ m ∈ Finset.Ico W 2187, ‖ζ ^ m‖ := norm_sum_le _ _
    _ = (2187 - W : ℕ) := by
        rw [Finset.sum_congr rfl (fun m _ => by rw [norm_pow, hζ, one_pow])]
        simp [Nat.card_Ico]
    _ ≤ 367 := by rcases hW with rfl | rfl <;> norm_num

/-- Terminal suffix bound (sg2/suffix.md §3): unit phase, geometric
part `≤367`, missing-word part `≤214`, completion count `C≥1606`
gives `‖H‖ ≤ 581/1606 ≤ 0.362`. The missing-word count `214`
(non-ballot words of length 15 from height `18α`, exact DP) and
`C≥1606` are explicit hypotheses. -/
theorem suffix_terminal_bound {ζ unit H : ℂ} {W C : ℕ} {w : ℕ → ℂ}
    (hζ : ‖ζ‖ = 1) (hpow : ζ ^ 2187 = 1) (hne : ζ ≠ 1)
    (hW : W = 1820 ∨ W = 1821) (hunit : ‖unit‖ = 1)
    (hH : H = unit * (∑ m ∈ Finset.range W, w m * ζ ^ m) / C)
    (hmiss : ‖∑ m ∈ Finset.range W, (1 - w m) * ζ ^ m‖ ≤ 214)
    (hC : 1606 ≤ C) :
    ‖H‖ ≤ 0.362 := by
  have hgeom := geom_terminal_bound hζ hpow hne hW
  have hnum : ‖∑ m ∈ Finset.range W, w m * ζ ^ m‖ ≤ 581 := by
    have heq : (∑ m ∈ Finset.range W, w m * ζ ^ m)
        = (∑ m ∈ Finset.range W, ζ ^ m)
          - ∑ m ∈ Finset.range W, (1 - w m) * ζ ^ m := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro m _
      ring
    rw [heq]
    calc ‖(∑ m ∈ Finset.range W, ζ ^ m)
            - ∑ m ∈ Finset.range W, (1 - w m) * ζ ^ m‖
        ≤ ‖∑ m ∈ Finset.range W, ζ ^ m‖
          + ‖∑ m ∈ Finset.range W, (1 - w m) * ζ ^ m‖ := norm_sub_le _ _
      _ ≤ 367 + 214 := add_le_add hgeom hmiss
      _ = 581 := by norm_num
  have hCQ : (1606 : ℝ) ≤ C := by exact_mod_cast hC
  rw [hH, norm_div, norm_mul, hunit, one_mul, Complex.norm_natCast]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < C)]
  calc ‖∑ m ∈ Finset.range W, w m * ζ ^ m‖ ≤ 581 := hnum
    _ ≤ 0.362 * C := by nlinarith only [hCQ]


end CollatzConjecture.SuffixTauCriterion
