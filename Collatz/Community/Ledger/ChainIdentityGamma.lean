import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Chain identity + PE-loss gamma, conditional form.

Goal: chain identity `alpha_p * m + (1/3) * ∑ alpha_i = z` and bounds;
conditional PE loss giving `ShellBoundGamma` with
`gamma = 1/2 + c / log 3`, hypotheses explicit, no new axioms.
Note n-e430eb6e31: predecessor equidistribution (PE) is the exact
missing input and the shell bound is unproved, so PE / shell /
HDensStar / min(U,V) steps are explicit hypotheses here, not proved.
-/

namespace ChainIdentityGamma

/-- Bounds from the chain identity with nonnegative terms:
each summand is at most `z`, and `∑ alpha_i ≤ 3z`. -/
theorem chain_identity_bounds {alphaP m s z : ℝ}
    (hchain : alphaP * m + (1 / 3) * s = z)
    (h1 : 0 ≤ alphaP * m) (h2 : 0 ≤ s) :
    alphaP * m ≤ z ∧ s ≤ 3 * z ∧ 0 ≤ z := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Rearranged chain identity: the alpha sum is pinned by `z`. -/
theorem chain_identity_sum {alphaP m s z : ℝ}
    (hchain : alphaP * m + (1 / 3) * s = z) :
    s = 3 * (z - alphaP * m) := by linarith

/-- If the predecessor term already reaches `z`, the alpha sum is 0
under nonnegativity. -/
theorem chain_identity_saturated {alphaP m s z : ℝ}
    (hchain : alphaP * m + (1 / 3) * s = z)
    (h2 : 0 ≤ s) (hsat : z ≤ alphaP * m) : s = 0 := by linarith

/-- Gamma definition from the goal. -/
noncomputable def gammaOf (c : ℝ) : ℝ := 1 / 2 + c / Real.log 3

theorem log_three_pos : 0 < Real.log 3 :=
  Real.log_pos (by norm_num)

/-- `c ≥ 0` gives `gamma ≥ 1/2`. -/
theorem gamma_ge_half {c : ℝ} (hc : 0 ≤ c) : 1 / 2 ≤ gammaOf c := by
  unfold gammaOf
  have : 0 ≤ c / Real.log 3 := div_nonneg hc (le_of_lt log_three_pos)
  linarith

/-- The key threshold: `c < (log 3)/2` gives `gamma < 1`, so the shell
bound exponent is sublinear. -/
theorem gamma_lt_one {c : ℝ} (hc : c < Real.log 3 / 2) :
    gammaOf c < 1 := by
  unfold gammaOf
  have hpos := log_three_pos
  have h2 : c / Real.log 3 < 1 / 2 := by
    rw [div_lt_iff₀ hpos]
    linarith
  linarith

/-- Converse threshold: `gamma < 1` forces `c < (log 3)/2`. -/
theorem c_lt_of_gamma_lt_one {c : ℝ} (h : gammaOf c < 1) :
    c < Real.log 3 / 2 := by
  unfold gammaOf at h
  have hpos := log_three_pos
  have h2 : c / Real.log 3 < 1 / 2 := by linarith
  rw [div_lt_iff₀ hpos] at h2
  linarith

/-- Conditional PE-loss packaging: given the PE-loss bound hypothesis
and the stated implication chain as explicit hypotheses, the final
`min(U,V)` bound conclusion follows.  Discharging PE, the shell
bound, HDensStar and the min bound remains unproved. -/
theorem pe_loss_chain {PELoss ShellBoundGamma HDensStar MinBound : Prop}
    (hpe : PELoss)
    (h1 : PELoss → ShellBoundGamma)
    (h2 : ShellBoundGamma → HDensStar)
    (h3 : HDensStar → MinBound) : MinBound :=
  h3 (h2 (h1 hpe))

/-- PE-loss bound arithmetic: `exp(c*D0) + Ek` with `Ek ≤ K` is at
most `exp(c*D0) + K`. -/
theorem pe_loss_bound_mono {c D0 Ek K : ℝ} (hEk : Ek ≤ K) :
    Real.exp (c * D0) + Ek ≤ Real.exp (c * D0) + K := by linarith

end ChainIdentityGamma

#print axioms ChainIdentityGamma.chain_identity_bounds
#print axioms ChainIdentityGamma.gamma_lt_one
#print axioms ChainIdentityGamma.pe_loss_chain
