import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
Resonance disproof of the unrestricted Dolgopyat bound
(part lean-31544728ee08, note n-2c23e0aba1).

Abstract core, standalone. In the note, `g_k(s,m,η)` is a normalized
characteristic sum (average of unit phases) over length-`k` paths,
with phases `exp(2πi η X_path / 3^m)`, `X_path = P / 2^U`,
`U ≤ 12k`, `|X_path| ≤ 1`. Two obstructions to a bound
`|g_k| ≤ C θ^min(k,m/3)` for all `η, m`:

* scaling: `η = 3^t η'` gives `g_k(s,m,3^t η') = g_k(s,m-t,η')`
  at the level of each phase (formalized as `phase_scaling`);
* resonance: `η = 2^(12k)` (a 3-adic unit), `m = 8k`: every phase
  argument is within `2π (4096/6561)^k` of `0` modulo `2π`, so
  `Re g_k ≥ cos (2π (4096/6561)^k) → 1`, contradicting any
  `C θ^k` bound with `θ < 1` (formalized as
  `re_average_ge_cos` + `no_exponential_bound_of_resonance`).

The path-family bookkeeping (`U ≤ 12k`, `|X| ≤ 1`, phase bound) is
the note's input and is taken as hypothesis here; the corrected
`η`-unit, `m ≤ 6k` stratum bound is not proved.
-/

namespace CollatzConjecture.DolgopyatResonance

open Filter Topology

/-- Phase scaling: multiplying `η` by `3^t` is the same as lowering
`m` by `t` (for `t ≤ m`). Hence any bound must use
`m_eff = m - v₃(η)` or restrict to `η` a unit. -/
theorem phase_scaling {t m : ℕ} (htm : t ≤ m) (η' X : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * ((3 : ℝ) ^ t * η') * X
        / (3 : ℝ) ^ m)
      = Complex.exp (2 * Real.pi * Complex.I * η' * X
        / (3 : ℝ) ^ (m - t)) := by
  congr 1
  have h1 : ((3 : ℝ) : ℂ) ^ m ≠ 0 :=
    pow_ne_zero m (by norm_num)
  have h2 : ((3 : ℝ) : ℂ) ^ (m - t) ≠ 0 :=
    pow_ne_zero (m - t) (by norm_num)
  rw [div_eq_div_iff h1 h2]
  push_cast
  have hpow : (3 : ℂ) ^ t * (3 : ℂ) ^ (m - t) = (3 : ℂ) ^ m := by
    rw [← pow_add, Nat.add_sub_cancel' htm]
  linear_combination (2 * Real.pi * Complex.I * η' * X) * hpow

/-- If every phase argument lies within `δ ≤ π` of `0`, the real
part of the phase average is at least `cos δ`. -/
theorem re_average_ge_cos {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (θ : ι → ℝ) {δ : ℝ} (hδ : δ ≤ Real.pi)
    (hθ : ∀ j ∈ s, |θ j| ≤ δ) :
    Real.cos δ ≤
      (∑ j ∈ s, Complex.exp (θ j * Complex.I)).re / s.card := by
  have hcard : (0 : ℝ) < s.card := by
    exact_mod_cast Finset.card_pos.mpr hs
  have hre : (∑ j ∈ s, Complex.exp (θ j * Complex.I)).re
      = ∑ j ∈ s, Real.cos (θ j) := by
    simp [map_sum, Complex.exp_ofReal_mul_I_re]
  rw [hre, le_div_iff₀ hcard]
  have hconst : Real.cos δ * (s.card : ℝ) = ∑ _j ∈ s, Real.cos δ := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hconst]
  apply Finset.sum_le_sum
  intro j hj
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hθ j hj)
  nth_rewrite 2 [← Real.cos_abs]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hδ (hθ j hj)

/-- Resonance kills any exponential bound: if `Re a_k ≥
cos (2π r^k)` with `0 ≤ r < 1` (here `r = 4096/6561`), then there
are no `C` and `θ < 1` with `|a_k| ≤ C θ^k` for all `k`. -/
theorem no_exponential_bound_of_resonance {a : ℕ → ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hres : ∀ k, Real.cos (2 * Real.pi * r ^ k) ≤ (a k).re) :
    ¬ ∃ C θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ k, ‖a k‖ ≤ C * θ ^ k := by
  rintro ⟨C, θ, hθ0, hθ, hbound⟩
  have hrk : Tendsto (fun k => r ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hcos : Tendsto (fun k => Real.cos (2 * Real.pi * r ^ k))
      atTop (𝓝 1) := by
    have harg : Tendsto (fun k => 2 * Real.pi * r ^ k) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hrk
    simpa only [Function.comp_def, Real.cos_zero] using
      (Real.continuous_cos.tendsto 0).comp harg
  have hCθ : Tendsto (fun k => C * θ ^ k) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ
    simpa using tendsto_const_nhds.mul h
  have hle : ∀ k, Real.cos (2 * Real.pi * r ^ k) ≤ C * θ ^ k := by
    intro k
    calc Real.cos (2 * Real.pi * r ^ k) ≤ (a k).re := hres k
      _ ≤ ‖a k‖ := Complex.re_le_norm _
      _ ≤ C * θ ^ k := hbound k
  have hlim := le_of_tendsto_of_tendsto hcos hCθ
    (Eventually.of_forall hle)
  norm_num at hlim

/-- The concrete resonance ratio from the note: `2^12 / 3^8 =
4096 / 6561 < 1`, so `cos (2π (4096/6561)^k) → 1`. -/
theorem resonance_ratio :
    (4096 : ℝ) / 6561 < 1 ∧
    Tendsto (fun k => Real.cos (2 * Real.pi * ((4096 : ℝ) / 6561) ^ k))
      atTop (𝓝 1) := by
  constructor
  · norm_num
  · have hrk : Tendsto (fun k => ((4096 : ℝ) / 6561) ^ k)
        atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have harg : Tendsto
        (fun k => 2 * Real.pi * ((4096 : ℝ) / 6561) ^ k) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hrk
    simpa only [Function.comp_def, Real.cos_zero] using
      (Real.continuous_cos.tendsto 0).comp harg

end CollatzConjecture.DolgopyatResonance
