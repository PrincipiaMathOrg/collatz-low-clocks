import Mathlib

/-!
# Merging coefficient limit: offset phase form assembly
(lean-d lane; notes `n-42ecd3a96d`, `n-7329de4b28`)

The finite core is already landed: `OffsetExtension`
(`Eoff = Estd` when the higher arm's deadline is no later, and
`Eoff = 2 ^ k * Estd` when `2 ^ k ≤ 3 ^ m` and the merged prefix
survives), `OffsetDecomposition` / `OffsetJIdentity`
(`J = ∑_{t ≤ n0, o'} F_{t,o'} * Eoff + R`), and `TwoThetaOffset`.

What those files deliberately do not contain is the analytic assembly
of `n-7329de4b28` step (3): writing, for each horizon `H` and each
first-merge state `i = (t, o')`,

  `a H i = F_i * Eoff_H(i) / W_H`   split as
  `a H i = (F_i * Estd_H(i) / W_H) * (kappa H + eps H i)`,

the conclusion is

  `J_H / W_H = kappa_H * C + o(1)`,

where `kappa_H` is the (possibly non-convergent) phase factor,
`eps H i → 0` for each fixed `i` (step (2) of `n-7329de4b28`, the
state-independence of the extension ratio), `∑_i F_i * Estd_H(i) / W_H
→ C` (the equal-horizon merging coefficient limit of `n-42ecd3a96d`,
by dominated convergence from the summability (A) and the BAL finite
deadline bound), and `R_H / W_H → 0` (the unmerged remainder bound
(B)).  This file proves exactly that assembly step, with every one of
those inputs as an explicit hypothesis; no input is proved here, no
statement is weakened, and nothing about `S`, `StepOnS`, callbacks or
ChartAsk is claimed.

`merging_assembly`: if `J H = ∑' i, a H i * (kappa H + eps H i) + r H`
with `∑' i, a H i → C`, `|a H i| ≤ g i` for a summable `g`,
`|eps H i| ≤ M`, `eps H i → 0` pointwise, `|kappa H| ≤ K`, and
`r H → 0`, then `J H - kappa H * C → 0`.  Note `kappa H` itself is
not assumed to converge: that is the phase phenomenon.  The two
regimes in which it is constant are corollaries
(`merging_assembly_of_kappa_eq`): `kappa H = 1` (longer/equal deadline
on the lower arm) gives limit `C`, and `kappa H = 2 ^ u`
(`mu * log 3 ≥ u * log 2`) gives limit `2 ^ u * C`, matching
`n-7329de4b28`.

`finite_ratio_bridge`: the finite-sum algebra connecting the landed
decomposition `J = ∑_{i ∈ s} F_i * Eoff_i + R` to the ratio form
above, given `Eoff_i = (kappa + eps_i) * Estd_i` (in the two landed
kappa cases `eps_i = 0`).  Extending the finite sum to the `∑'` in
`merging_assembly` (terms outside `t ≤ n0` vanish / are absorbed in
the dominating series) is part of the explicit hypotheses there, not
proved here.
-/

namespace MergingCoefficientAssembly

open Filter Topology

/-- **Offset phase assembly** (`n-7329de4b28` step (3), abstract form):
`J H - kappa H * C → 0` from the decomposition ratio form, the
equal-horizon limit `∑' i, a H i → C`, summable domination of `a`,
bounded pointwise-vanishing `eps`, bounded (not necessarily
convergent) phase factor `kappa`, and vanishing remainder `r`. -/
theorem merging_assembly {ι : Type*}
    (a eps : ℕ → ι → ℝ) (kappa r : ℕ → ℝ) (C : ℝ)
    (g : ι → ℝ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (J : ℕ → ℝ)
    (hJ : ∀ H, J H = (∑' i, a H i * (kappa H + eps H i)) + r H)
    (ha_sum : Tendsto (fun H => ∑' i, a H i) atTop (𝓝 C))
    (ha_bound : ∀ H i, |a H i| ≤ g i)
    (hg : Summable g)
    (heps_bound : ∀ H i, |eps H i| ≤ M)
    (heps_lim : ∀ i, Tendsto (fun H => eps H i) atTop (𝓝 0))
    (hkappa : ∀ H, |kappa H| ≤ K)
    (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun H => J H - kappa H * C) atTop (𝓝 0) := by
  have hg_nonneg : ∀ i, 0 ≤ g i :=
    fun i => le_trans (abs_nonneg _) (ha_bound 0 i)
  -- Summability of the two pieces at each horizon.
  have ha_summable : ∀ H, Summable (a H) := fun H =>
    hg.of_norm_bounded (fun i => by
      rw [Real.norm_eq_abs]; exact ha_bound H i)
  have haeps_summable : ∀ H, Summable (fun i => a H i * eps H i) := fun H =>
    (hg.mul_left M).of_norm_bounded (fun i => by
      rw [Real.norm_eq_abs, abs_mul, mul_comm (|a H i|) (|eps H i|)]
      exact mul_le_mul (heps_bound H i) (ha_bound H i)
        (abs_nonneg _) hM)
  -- The `eps` error vanishes: dominated convergence for series, using
  -- only that `a H i` is bounded pointwise (by `g i`), not convergent.
  have heps_term : Tendsto (fun H => ∑' i, a H i * eps H i)
      atTop (𝓝 0) := by
    have hpoint : ∀ i, Tendsto (fun H => a H i * eps H i)
        atTop (𝓝 0) := fun i => by
      refine squeeze_zero_norm (a := fun H => g i * |eps H i|)
        (fun H => ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (ha_bound H i) (abs_nonneg _)
      · have hlim := ((heps_lim i).abs).const_mul (g i)
        simpa using hlim
    have hbound : ∀ᶠ H in atTop, ∀ i,
        ‖a H i * eps H i‖ ≤ M * g i :=
      Filter.Eventually.of_forall (fun H i => by
        rw [Real.norm_eq_abs, abs_mul, mul_comm (|a H i|) (|eps H i|)]
        exact mul_le_mul (heps_bound H i) (ha_bound H i)
          (abs_nonneg _) hM)
    have h := tendsto_tsum_of_dominated_convergence
      (bound := fun i => M * g i)
      (hg.mul_left M) hpoint hbound
    simpa using h
  -- `kappa H * (∑' i, a H i - C)` vanishes: bounded times null.
  have hkappa_term : Tendsto
      (fun H => kappa H * ((∑' i, a H i) - C)) atTop (𝓝 0) := by
    refine squeeze_zero_norm
      (a := fun H => K * |(∑' i, a H i) - C|)
      (fun H => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hkappa H) (abs_nonneg _)
    · have hsub : Tendsto (fun H => (∑' i, a H i) - C)
          atTop (𝓝 0) := by
        simpa using ha_sum.sub_const C
      have := hsub.abs
      simpa using this.const_mul K
  -- Assemble: `J H - kappa H * C
  --   = kappa H * (∑' i, a H i - C) + ∑' i, a H i * eps H i + r H`.
  have hdecomp : ∀ H, J H - kappa H * C
      = kappa H * ((∑' i, a H i) - C)
        + (∑' i, a H i * eps H i) + r H := by
    intro H
    rw [hJ H]
    have hsplit : (∑' i, a H i * (kappa H + eps H i))
        = kappa H * (∑' i, a H i) + ∑' i, a H i * eps H i := by
      rw [← tsum_mul_left]
      rw [← Summable.tsum_add (ha_summable H |>.mul_left (kappa H))
        (haeps_summable H)]
      apply tsum_congr
      intro i
      ring
    rw [hsplit]
    ring
  simp only [hdecomp]
  simpa using (hkappa_term.add heps_term).add hr

/-- Constant phase factor regime: if `kappa H = c` for all `H`
(e.g. `c = 1` when `u ≤ 0`, or `c = 2 ^ u` when
`mu * log 3 ≥ u * log 2`, by the landed `OffsetExtension` cases),
then `J H → c * C`: the plain merging coefficient limit. -/
theorem merging_assembly_of_kappa_eq {ι : Type*}
    (a eps : ℕ → ι → ℝ) (r : ℕ → ℝ) (C c : ℝ)
    (g : ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (J : ℕ → ℝ)
    (hJ : ∀ H, J H = (∑' i, a H i * (c + eps H i)) + r H)
    (ha_sum : Tendsto (fun H => ∑' i, a H i) atTop (𝓝 C))
    (ha_bound : ∀ H i, |a H i| ≤ g i)
    (hg : Summable g)
    (heps_bound : ∀ H i, |eps H i| ≤ M)
    (heps_lim : ∀ i, Tendsto (fun H => eps H i) atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto J atTop (𝓝 (c * C)) := by
  have h := merging_assembly a eps (fun _ => c) r C g M |c| hM
    (abs_nonneg c) J hJ ha_sum ha_bound hg heps_bound heps_lim
    (fun _ => le_refl |c|) hr
  have h' : Tendsto (fun H => (J H - c * C) + c * C)
      atTop (𝓝 (0 + c * C)) := h.add_const _
  simpa using h'

/-- Finite bridge from the landed decomposition
`J = ∑_{i ∈ s} F_i * Eoff_i + R` to the ratio form used in
`merging_assembly`, given `Eoff_i = (kappa + eps_i) * Estd_i`.
In the two landed kappa cases (`Eoff = Estd`, resp.
`Eoff = 2 ^ k * Estd`) this holds with `eps_i = 0` and
`kappa = 1`, resp. `kappa = 2 ^ k`. -/
theorem finite_ratio_bridge {ι : Type*} (s : Finset ι)
    (F Eoff Estd eps : ι → ℝ) (kappa J R W : ℝ) (hW : W ≠ 0)
    (hJ : J = (∑ i ∈ s, F i * Eoff i) + R)
    (hEoff : ∀ i ∈ s, Eoff i = (kappa + eps i) * Estd i) :
    J / W = (∑ i ∈ s, (F i * Estd i / W) * (kappa + eps i)) + R / W := by
  rw [hJ, add_div, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [hEoff i hi]
  field_simp

end MergingCoefficientAssembly
