import Mathlib

/-!
# Spike budget, asymptotic form (lean-22de23029037)

Total log-loss at scale `s`: `L s = logM s + ∑_{i < N s} c i + logR s`, total loss `exp (L s)`.
The finite slices are `SpikeBudgetCore`, `SpikeBudgetNecessityCore`, `SpikeBudgetTwoSidedCore`;
this file proves the asymptotic statements.

* `exp_subexp`: if `L = o(s)` then the total loss is `exp(o(s))` two-sidedly:
  for every `ε > 0`, eventually `exp(-ε s) ≤ exp (L s) ≤ exp(ε s)`.
* `spikes_littleO_of_bounded`: `|c i| ≤ c` and `N = o(s)` give `∑_{i<N s} c i = o(s)`.
* `budget_littleO_of_bounded`: hence, with `logM, logR = o(s)`, `L = o(s)`
  and the total loss is `exp(o(s))` (`loss_subexp_of_bounded`).
* `count_littleO_of_cost_ge` (necessity): if every spike costs `c i ≥ c > 0`, and
  `L, logM, logR` are `o(s)`, then `N = o(s)`. So a positive per-spike floor forces a sublinear
  spike count; with bounded costs, a sublinear count suffices.
-/

namespace CollatzConjecture.SpikeBudgetAsymptotic

open Filter Asymptotics Finset

/-- `L = o(s)` means `exp L` is `exp(o(s))`: both an upper and a lower subexponential bound. -/
theorem exp_subexp {L : ℕ → ℝ} (hL : L =o[atTop] (fun s : ℕ => (s : ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, Real.exp (-(ε * s)) ≤ Real.exp (L s) ∧ Real.exp (L s) ≤ Real.exp (ε * s) := by
  filter_upwards [hL.def hε] with s hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast] at hs
  have := abs_le.mp hs
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

/-- Bounded costs and a sublinear spike count give a sublinear spike sum. -/
theorem spikes_littleO_of_bounded {c : ℕ → ℝ} {C : ℝ} (hc : ∀ i, |c i| ≤ C) {N : ℕ → ℕ}
    (hN : (fun s => (N s : ℝ)) =o[atTop] (fun s : ℕ => (s : ℝ))) :
    (fun s => ∑ i ∈ range (N s), c i) =o[atTop] (fun s : ℕ => (s : ℝ)) := by
  refine IsBigO.trans_isLittleO (IsBigO.of_bound C (Eventually.of_forall fun s => ?_)) hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast]
  calc |∑ i ∈ range (N s), c i| ≤ ∑ i ∈ range (N s), |c i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range (N s), C := sum_le_sum fun i _ => hc i
    _ = C * N s := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

theorem budget_littleO_of_bounded {logM logR c : ℕ → ℝ} {C : ℝ} (hc : ∀ i, |c i| ≤ C)
    {N : ℕ → ℕ}
    (hM : logM =o[atTop] (fun s : ℕ => (s : ℝ))) (hR : logR =o[atTop] (fun s : ℕ => (s : ℝ)))
    (hN : (fun s => (N s : ℝ)) =o[atTop] (fun s : ℕ => (s : ℝ))) :
    (fun s => logM s + ∑ i ∈ range (N s), c i + logR s) =o[atTop] (fun s : ℕ => (s : ℝ)) :=
  (hM.add (spikes_littleO_of_bounded hc hN)).add hR

/-- Sufficiency packaged: total loss is `exp(o(s))` two-sidedly. -/
theorem loss_subexp_of_bounded {logM logR c : ℕ → ℝ} {C : ℝ} (hc : ∀ i, |c i| ≤ C)
    {N : ℕ → ℕ}
    (hM : logM =o[atTop] (fun s : ℕ => (s : ℝ))) (hR : logR =o[atTop] (fun s : ℕ => (s : ℝ)))
    (hN : (fun s => (N s : ℝ)) =o[atTop] (fun s : ℕ => (s : ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop,
      Real.exp (-(ε * s)) ≤ Real.exp (logM s + ∑ i ∈ range (N s), c i + logR s) ∧
      Real.exp (logM s + ∑ i ∈ range (N s), c i + logR s) ≤ Real.exp (ε * s) :=
  exp_subexp (budget_littleO_of_bounded hc hM hR hN) hε

/-- Necessity: a positive per-spike cost floor forces `N = o(s)` whenever the budget is `o(s)`. -/
theorem count_littleO_of_cost_ge {logM logR c : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hc : ∀ i, C ≤ c i) {N : ℕ → ℕ}
    (hL : (fun s => logM s + ∑ i ∈ range (N s), c i + logR s) =o[atTop] (fun s : ℕ => (s : ℝ)))
    (hM : logM =o[atTop] (fun s : ℕ => (s : ℝ))) (hR : logR =o[atTop] (fun s : ℕ => (s : ℝ))) :
    (fun s => (N s : ℝ)) =o[atTop] (fun s : ℕ => (s : ℝ)) := by
  have hS : (fun s => ∑ i ∈ range (N s), c i) =o[atTop] (fun s : ℕ => (s : ℝ)) := by
    have := (hL.sub hM).sub hR
    refine this.congr_left fun s => ?_
    ring
  refine IsBigO.trans_isLittleO (IsBigO.of_bound C⁻¹ (Eventually.of_forall fun s => ?_)) hS
  have hsum : C * N s ≤ ∑ i ∈ range (N s), c i := by
    calc C * N s = ∑ _i ∈ range (N s), C := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ range (N s), c i := sum_le_sum fun i _ => hc i
  have h0 : 0 ≤ ∑ i ∈ range (N s), c i := le_trans (by positivity) hsum
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg h0]
  rw [inv_mul_eq_div, le_div_iff₀ hC]
  linarith

/-- Both directions together: with costs in `[C, C']`, `C > 0`, and `logM, logR = o(s)`,
the budget is `o(s)` iff the spike count is `o(s)`. -/
theorem budget_littleO_iff {logM logR c : ℕ → ℝ} {C C' : ℝ} (hC : 0 < C)
    (hlo : ∀ i, C ≤ c i) (hhi : ∀ i, c i ≤ C') {N : ℕ → ℕ}
    (hM : logM =o[atTop] (fun s : ℕ => (s : ℝ))) (hR : logR =o[atTop] (fun s : ℕ => (s : ℝ))) :
    (fun s => logM s + ∑ i ∈ range (N s), c i + logR s) =o[atTop] (fun s : ℕ => (s : ℝ)) ↔
      (fun s => (N s : ℝ)) =o[atTop] (fun s : ℕ => (s : ℝ)) := by
  constructor
  · exact fun hL => count_littleO_of_cost_ge hC hlo hL hM hR
  · intro hN
    have hc : ∀ i, |c i| ≤ C' := fun i =>
      abs_le.mpr ⟨by linarith [hlo i, hhi i], hhi i⟩
    exact budget_littleO_of_bounded hc hM hR hN

end CollatzConjecture.SpikeBudgetAsymptotic
