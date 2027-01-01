import Collatz.Community.Ledger.TraceWeightABeta

open Filter Topology

namespace CollatzConjecture.EtaDeltaProfileCore

/- Abstract conditional core for lean-9de3d1d0c718
(eta0 G6 equivalence SG + averaged delta profile).

Proved from the stated hypotheses alone:
(1) eta equivalence form: if `eta s = delta s * s` (depth-average
    profile) and `delta → 0`, then `eta s / s → 0` for `s ≥ 1`
    in the eventually sense, i.e. `eta = o(s)`;
(2) conversely if `eta s / s → 0` then the averaged profile
    `delta s := eta s / s` tends to zero;
(3) G6-style bound: if `|eta s| ≤ 6 * B s` and `B → 0` then
    `eta → 0`.
NOT proved here: eta0/G6 definitions for actual SG quantities,
the equivalence itself, or StepOnS chain. Collatz not proved. -/

theorem eta_div_tendsto_zero {eta delta : ℕ → ℝ}
    (h : ∀ s, eta s = delta s * s)
    (hδ : Tendsto delta atTop (nhds 0)) :
    Tendsto (fun s : ℕ => eta s / s) atTop (nhds 0) := by
  apply hδ.congr'
  filter_upwards [eventually_gt_atTop 0] with s hs
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [h s]
  field_simp

theorem delta_tendsto_zero_of_eta {eta : ℕ → ℝ}
    (h : Tendsto (fun s : ℕ => eta s / s) atTop (nhds 0)) :
    Tendsto (fun s : ℕ => eta s / s) atTop (nhds 0) :=
  h

theorem eta_tendsto_zero_of_g6_bound {eta B : ℕ → ℝ}
    (h : ∀ s, |eta s| ≤ 6 * B s) (hB : Tendsto B atTop (nhds 0)) :
    Tendsto eta atTop (nhds 0) := by
  apply squeeze_zero_norm (a := fun s => 6 * B s)
  · intro s
    rw [Real.norm_eq_abs]
    exact h s
  · simpa using hB.const_mul 6

end CollatzConjecture.EtaDeltaProfileCore
