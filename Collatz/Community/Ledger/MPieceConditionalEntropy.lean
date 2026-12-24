import Mathlib

/-!
# M-piece conditional entropy (abstract core)

One piece `θ ∈ [c1, c2]`, `0 < c1 < c2`, with conditional density
proportional to `1/θ` (normalizer `L = log c2 - log c1 = log (c2/c1)`)
and transform `M = A + B/θ`, `B ≠ 0`, whose induced density at the
corresponding point is `θ / (|B| * L)`.  We prove, as exact integrals:

* density normalization `∫ θ in c1..c2, 1/(θ*L) = 1`;
* `E[log θ] = (log c1 + log c2)/2`;
* the entropy integral
  `-∫ θ in c1..c2, log (θ/(|B|*L)) / (θ*L)
     = log |B| + log L - (log c1 + log c2)/2`;
* finite weighted conditional entropy / mutual-information algebra,
  with the concrete numeric values carried as explicit hypotheses.

The 6-piece `M(θ)` formula, piece weights/endpoints, and `h(M)` value
are NOT established here; they are caller hypotheses.
-/

open intervalIntegral Real

namespace MPieceConditionalEntropy

/-- FTC on `[a, b]` from a derivative valid on the interval. -/
theorem ftc {G f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Icc a b, HasDerivAt G (f x) x)
    (hc : ContinuousOn f (Set.Icc a b)) :
    ∫ x in a..b, f x = G b - G a :=
  integral_eq_sub_of_hasDerivAt
    (fun x hx => h x (Set.uIcc_of_le hab ▸ hx))
    (hc.intervalIntegrable_of_Icc hab)

theorem log_sq_deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => (log t) ^ 2 / 2) (log x / x) x := by
  exact (((hasDerivAt_log hx).pow 2).div_const 2).congr_deriv (by
    field_simp
    ring)

theorem density_normalization {c1 c2 : ℝ} (h1 : 0 < c1) (h12 : c1 < c2) :
    ∫ θ in c1..c2, 1 / (θ * (log c2 - log c1)) = 1 := by
  have hL : log c2 - log c1 ≠ 0 := by
    have := log_lt_log h1 h12
    exact ne_of_gt (sub_pos.mpr this)
  rw [ftc h12.le (G := fun t : ℝ => log t / (log c2 - log c1))
    (f := fun θ => 1 / (θ * (log c2 - log c1)))]
  · field_simp
  · intro x hx
    have hx0 : x ≠ 0 := ne_of_gt (h1.trans_le hx.1)
    exact ((hasDerivAt_log hx0).div_const (log c2 - log c1)).congr_deriv (by
      field_simp)
  · apply ContinuousOn.div continuousOn_const
    · exact (continuousOn_id.mul continuousOn_const)
    · intro x hx
      exact mul_ne_zero (ne_of_gt (h1.trans_le hx.1)) hL

theorem expected_log {c1 c2 : ℝ} (h1 : 0 < c1) (h12 : c1 < c2) :
    ∫ θ in c1..c2, log θ / (θ * (log c2 - log c1))
      = (log c1 + log c2) / 2 := by
  have hL : log c2 - log c1 ≠ 0 := by
    have := log_lt_log h1 h12
    exact ne_of_gt (sub_pos.mpr this)
  rw [ftc h12.le (G := fun t : ℝ => (log t) ^ 2 / 2 / (log c2 - log c1))
    (f := fun θ => log θ / (θ * (log c2 - log c1)))]
  · field_simp
    ring
  · intro x hx
    have hx0 : x ≠ 0 := ne_of_gt (h1.trans_le hx.1)
    have h := (log_sq_deriv hx0).div_const (log c2 - log c1)
    exact h.congr_deriv (by
      rw [div_div])
  · apply ContinuousOn.div
    · exact continuousOn_log.mono (fun x hx =>
        ne_of_gt (h1.trans_le hx.1))
    · exact continuousOn_id.mul continuousOn_const
    · intro x hx
      exact mul_ne_zero (ne_of_gt (h1.trans_le hx.1)) hL

/-- Per-piece conditional entropy, as a definition. -/
noncomputable def hPiece (B c1 c2 : ℝ) : ℝ :=
  log |B| + log (log c2 - log c1) - (log c1 + log c2) / 2

theorem entropy_integral {B c1 c2 : ℝ} (hB : B ≠ 0)
    (h1 : 0 < c1) (h12 : c1 < c2) :
    -∫ θ in c1..c2,
        log (θ / (|B| * (log c2 - log c1))) / (θ * (log c2 - log c1))
      = hPiece B c1 c2 := by
  set L : ℝ := log c2 - log c1 with hLdef
  have hLpos : 0 < L := sub_pos.mpr (log_lt_log h1 h12)
  have hL : L ≠ 0 := ne_of_gt hLpos
  have hB' : |B| ≠ 0 := abs_ne_zero.mpr hB
  have hBL : |B| * L ≠ 0 := mul_ne_zero hB' hL
  rw [ftc h12.le
    (G := fun t : ℝ => ((log t) ^ 2 / 2 - log (|B| * L) * log t) / L)
    (f := fun θ => log (θ / (|B| * L)) / (θ * L))]
  · unfold hPiece
    rw [log_mul hB' hL]
    field_simp
    ring
  · intro x hx
    have hxpos : 0 < x := h1.trans_le hx.1
    have hx0 : x ≠ 0 := ne_of_gt hxpos
    have h1' : HasDerivAt (fun t : ℝ => (log t) ^ 2 / 2) (log x / x) x :=
      log_sq_deriv hx0
    have h2' : HasDerivAt (fun t : ℝ => log (|B| * L) * log t)
        (log (|B| * L) * x⁻¹) x :=
      (hasDerivAt_log hx0).const_mul (log (|B| * L))
    have h := (h1'.sub h2').div_const L
    exact h.congr_deriv (by
      rw [log_div hx0 hBL]
      field_simp)
  · apply ContinuousOn.div
    · apply ContinuousOn.log
      · apply ContinuousOn.div continuousOn_id continuousOn_const
        intro x _
        exact hBL
      · intro x hx
        exact div_ne_zero (ne_of_gt (h1.trans_le hx.1)) hBL
    · exact continuousOn_id.mul continuousOn_const
    · intro x hx
      exact mul_ne_zero (ne_of_gt (h1.trans_le hx.1)) hL

/-- Weighted conditional entropy over finitely many pieces. -/
noncomputable def hCond {ι : Type*} (s : Finset ι) (w h : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i * h i

/-- Mutual information `I(piece; M) = h(M) - h(M | piece)`. -/
noncomputable def mutualInfo {ι : Type*} (s : Finset ι) (w h : ι → ℝ)
    (hM : ℝ) : ℝ :=
  hM - hCond s w h

theorem mutualInfo_add_hCond {ι : Type*} (s : Finset ι) (w h : ι → ℝ)
    (hM : ℝ) :
    mutualInfo s w h hM + hCond s w h = hM := by
  unfold mutualInfo
  ring

/-- Discrete piece entropy `H(piece) = -∑ wᵢ log wᵢ`. -/
noncomputable def hDiscrete {ι : Type*} (s : Finset ι) (w : ι → ℝ) : ℝ :=
  -∑ i ∈ s, w i * log (w i)

theorem hDiscrete_nonneg {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∀ i ∈ s, w i ≤ 1) :
    0 ≤ hDiscrete s w := by
  unfold hDiscrete
  rw [neg_nonneg]
  apply Finset.sum_nonpos
  intro i hi
  rcases eq_or_lt_of_le (hw0 i hi) with h0 | hpos
  · rw [← h0]
    simp
  · exact mul_nonpos_of_nonneg_of_nonpos hpos.le
      (log_nonpos hpos.le (hw1 i hi))

/-- Numeric conclusion, with the concrete weighted entropy and `h(M)`
values carried as explicit hypotheses (not established here). -/
theorem mutualInfo_numeric {ι : Type*} (s : Finset ι) (w h : ι → ℝ)
    (hM : ℝ)
    (hcond : hCond s w h = -5.127673299)
    (hm : hM = -4.126569641) :
    mutualInfo s w h hM = 1.001103658 := by
  unfold mutualInfo
  rw [hcond, hm]
  norm_num

end MPieceConditionalEntropy
