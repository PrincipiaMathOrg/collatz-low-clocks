import Mathlib

/-!
# Phase coefficient `Phi(delta) > 1` and L2-increment bound core

Part `lean-fb0d0ed70a19`, from note `n-885377f0ca`.  Abstract finite core:
the aligned-phase coefficient
`Phi(delta) = 3 delta (1 + (1-delta)^2) / (1 - (1-delta)^6)` exceeds `1` for
`delta ∈ (0, 1/4]`, and the L2-increment bound
`R ≤ 1 + ∑_k sqrt(2 * 3^(k-1) (L2_k - L2_{k-1}))` follows from per-level
Cauchy–Schwarz bounds taken as explicit hypotheses.  The recursion for `R`,
the aligned-phase limit, and the Fourier increment identity of
`n-885377f0ca` are not proved here; neither Collatz open step is claimed.
-/

namespace PhaseCoefficientPhi

open Finset

/-- The aligned-phase coefficient of `n-885377f0ca`. -/
noncomputable def Phi (delta : ℝ) : ℝ :=
  3 * delta * (1 + (1 - delta) ^ 2) / (1 - (1 - delta) ^ 6)

/-- Key factorisation: with `u = 1 - delta`,
`3 (1 + u^2) - (1 + u + u^2 + u^3 + u^4 + u^5)
  = (1 - u) (u^4 + 2 u^3 + 3 u^2 + u + 2)`. -/
theorem key_factor (u : ℝ) :
    3 * (1 + u ^ 2) - (1 + u + u ^ 2 + u ^ 3 + u ^ 4 + u ^ 5)
      = (1 - u) * (u ^ 4 + 2 * u ^ 3 + 3 * u ^ 2 + u + 2) := by ring

/-- (1) `Phi(delta) > 1` for `delta ∈ (0, 1/4]`. -/
theorem Phi_gt_one {delta : ℝ} (h0 : 0 < delta) (h1 : delta ≤ 1 / 4) :
    1 < Phi delta := by
  set u := 1 - delta with hu
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u < 1 := by linarith
  have hden : 0 < 1 - u ^ 6 := by
    have : u ^ 6 < 1 := by
      apply pow_lt_one₀ hu0 hu1 (by norm_num)
    linarith
  unfold Phi
  rw [← hu, lt_div_iff₀ hden]
  have hfact : 1 - u ^ 6 = delta * (1 + u + u ^ 2 + u ^ 3 + u ^ 4 + u ^ 5) := by
    rw [hu]; ring
  rw [hfact]
  have hkey := key_factor u
  have hpos : 0 < (1 - u) * (u ^ 4 + 2 * u ^ 3 + 3 * u ^ 2 + u + 2) := by
    apply mul_pos (by linarith)
    positivity
  nlinarith [hkey, hpos, h0]

/-- (2) L2-increment bound core: if each level contribution is bounded by
`sqrt(2 * 3^(k-1) * (L2 k - L2 (k-1)))` (the Cauchy–Schwarz step of
`n-885377f0ca`, taken as hypothesis), then
`R ≤ 1 + ∑ k in range n, sqrt(2 * 3^(k-1) * (L2 k - L2 (k-1)))`. -/
theorem R_le_one_add_sum_sqrt {n : ℕ} {R : ℝ} {term : ℕ → ℝ} {L2 : ℕ → ℝ}
    (hR : R ≤ 1 + ∑ k ∈ Finset.range n, term k)
    (hterm : ∀ k ∈ Finset.range n,
      term k ≤ Real.sqrt (2 * 3 ^ (k - 1) * (L2 k - L2 (k - 1)))) :
    R ≤ 1 + ∑ k ∈ Finset.range n, Real.sqrt (2 * 3 ^ (k - 1) * (L2 k - L2 (k - 1))) :=
  le_trans hR (by linarith [Finset.sum_le_sum hterm])

/-- Increment nonnegativity from monotonicity of `L2`, so the square roots
above are of nonnegative quantities. -/
theorem increment_nonneg {L2 : ℕ → ℝ} (hmono : Monotone L2) (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ L2 k - L2 (k - 1) := by
  have : L2 (k - 1) ≤ L2 k := hmono (by omega)
  linarith

end PhaseCoefficientPhi
