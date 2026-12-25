import Mathlib

open Filter Topology

namespace CollatzConjecture.ProfileRatioBound

/- Abstract core for lean-6382a2ed2ebc
(Formalize profile-ratio averaged SG theorem: "Land K ratio bound
and logR=o(s)=>e83=o1").

`R s` is an abstract profile ratio at scale `s`. Proved from the
stated hypotheses alone:
(1) K ratio bound: `1 ≤ R s ≤ K` for all `s` gives
    `0 ≤ log (R s) ≤ log K`;
(2) hence `log (R s) = o(s)`, i.e. `log (R s) / s → 0`;
(3) `log R = o(s)` gives subexponential control: for every
    `ε > 0`, eventually `R s ≤ exp (ε * s)` (for `R s > 0`), and
    `exp (log (R s) / s) → 1`;
(4) an error term dominated by `C * |log (R s) / s|` is `o(1)`.
NOT proved here: that any SG/UF-mix profile ratio satisfies the K
bound, the identification of `R`/error with the SG quantities, or
the StepOnS chain. Those remain explicit unproved links; Collatz
is not proved. -/

theorem log_ratio_bounds {R : ℕ → ℝ} {K : ℝ}
    (h1 : ∀ s, 1 ≤ R s) (hK : ∀ s, R s ≤ K) (s : ℕ) :
    0 ≤ Real.log (R s) ∧ Real.log (R s) ≤ Real.log K :=
  ⟨Real.log_nonneg (h1 s),
   Real.log_le_log (by linarith [h1 s]) (hK s)⟩

/-- K ratio bound implies `log R = o(s)`. -/
theorem log_ratio_div_tendsto_zero {R : ℕ → ℝ} {K : ℝ}
    (h1 : ∀ s, 1 ≤ R s) (hK : ∀ s, R s ≤ K) :
    Tendsto (fun s : ℕ => Real.log (R s) / s) atTop (nhds 0) := by
  apply squeeze_zero' (g := fun s : ℕ => Real.log K / s)
  · filter_upwards [eventually_gt_atTop 0] with s hs0
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
    exact div_nonneg (log_ratio_bounds h1 hK s).1 hs'.le
  · filter_upwards [eventually_gt_atTop 0] with s hs0
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
    gcongr
    · linarith [h1 s]
    · exact hK s
  · exact Tendsto.div_atTop tendsto_const_nhds tendsto_natCast_atTop_atTop

/-- `log R = o(s)` gives eventual subexponential control. -/
theorem eventually_le_exp_of_log_div_tendsto_zero {R : ℕ → ℝ}
    (hR : ∀ s, 0 < R s)
    (h : Tendsto (fun s : ℕ => Real.log (R s) / s) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, R s ≤ Real.exp (ε * s) := by
  have hev := h.eventually (gt_mem_nhds hε)
  filter_upwards [hev, eventually_gt_atTop 0] with s hs hs0
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
  have hlog : Real.log (R s) ≤ ε * s := by
    have := (div_lt_iff₀ hs').mp hs
    linarith
  calc R s = Real.exp (Real.log (R s)) := (Real.exp_log (hR s)).symm
    _ ≤ Real.exp (ε * s) := Real.exp_le_exp.mpr hlog

/-- `exp (log R / s) → 1` when `log R = o(s)`. -/
theorem exp_log_div_tendsto_one {R : ℕ → ℝ}
    (h : Tendsto (fun s : ℕ => Real.log (R s) / s) atTop (nhds 0)) :
    Tendsto (fun s : ℕ => Real.exp (Real.log (R s) / s)) atTop (nhds 1) := by
  have := (Real.continuous_exp.tendsto 0).comp h
  simpa [Function.comp_def] using this

/-- An error term dominated by a constant multiple of
`|log R / s|` is `o(1)` when `log R = o(s)`. -/
theorem error_tendsto_zero {R e : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : Tendsto (fun s : ℕ => Real.log (R s) / s) atTop (nhds 0))
    (he : ∀ s, |e s| ≤ C * |Real.log (R s) / s|) :
    Tendsto e atTop (nhds 0) := by
  apply squeeze_zero_norm (a := fun s : ℕ => C * |Real.log (R s) / s|)
  · intro s
    rw [Real.norm_eq_abs]
    exact he s
  · have habs : Tendsto (fun s : ℕ => |Real.log (R s) / s|) atTop (nhds 0) := by
      simpa using h.abs
    simpa using habs.const_mul C

end CollatzConjecture.ProfileRatioBound
