import Mathlib

/-!
Abstract algebra for lean-2391cd04ff04 (thinking-f delegate):
(1) two-component geometric mixture survival: lower bound, log-convexity
    (correct sign: `S (t+1)^2 ≤ S t * S (t+2)`; the delegate's `≥` form is
    false in general), exact defect identity, adjacent hazard monotonicity;
(2) Dirichlet window: magnitude of a finite geometric phase sum;
(3) censored geometric mean identity.
Abstract only: no census instantiation, persistence not established.
-/

namespace MixtureSurvivalDirichletCensoring

/-- Two-component geometric mixture survival function. -/
noncomputable def S (w a b : ℝ) (t : ℕ) : ℝ :=
  w * a ^ t + (1 - w) * b ^ t

theorem S_ge (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (t : ℕ) : w * a ^ t ≤ S w a b t := by
  unfold S
  have h : 0 ≤ (1 - w) * b ^ t :=
    mul_nonneg (by linarith) (pow_nonneg hb0 t)
  linarith

/-- Exact log-convexity defect:
`S t * S (t+2) - S (t+1)^2 = w (1-w) (a b)^t (a - b)^2`. -/
theorem S_defect (w a b : ℝ) (t : ℕ) :
    S w a b t * S w a b (t + 2) - S w a b (t + 1) ^ 2
      = w * (1 - w) * (a * b) ^ t * (a - b) ^ 2 := by
  unfold S
  rw [pow_add, pow_add, mul_pow]
  ring

/-- Log-convexity, correct sign.  (The reversed inequality is false:
e.g. `w = 1/2, a = 1, b = 0, t = 0` gives `1/4 ≤ 1/2`, not `≥`.) -/
theorem S_logConvex (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (t : ℕ) : S w a b (t + 1) ^ 2 ≤ S w a b t * S w a b (t + 2) := by
  have h := S_defect w a b t
  have hnn : 0 ≤ w * (1 - w) * (a * b) ^ t * (a - b) ^ 2 := by
    apply mul_nonneg _ (sq_nonneg _)
    apply mul_nonneg _ (pow_nonneg (mul_nonneg ha0 hb0) t)
    exact mul_nonneg hw0 (by linarith)
  linarith

/-- Hazard `h t = 1 - S (t+1) / S t` is nonincreasing at adjacent steps
where the denominators are positive. -/
theorem hazard_antitone_adjacent (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (t : ℕ)
    (hSt : 0 < S w a b t) (hSt1 : 0 < S w a b (t + 1)) :
    1 - S w a b (t + 2) / S w a b (t + 1)
      ≤ 1 - S w a b (t + 1) / S w a b t := by
  have hlc := S_logConvex hw0 hw1 ha0 hb0 t
  have hratio : S w a b (t + 1) / S w a b t
      ≤ S w a b (t + 2) / S w a b (t + 1) := by
    rw [div_le_iff₀ hSt, div_mul_eq_mul_div, le_div_iff₀ hSt1]
    nlinarith [hlc]
  linarith

/-- Norm of `exp (φ i) - 1` is `2 |sin (φ/2)|`. -/
theorem norm_exp_sub_one (φ : ℝ) :
    ‖Complex.exp ((φ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (φ / 2)| := by
  have hsq : ‖Complex.exp ((φ : ℂ) * Complex.I) - 1‖ ^ 2
      = (2 * |Real.sin (φ / 2)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcos : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
      have h := Real.cos_two_mul (φ / 2)
      rw [show 2 * (φ / 2) = φ by ring] at h
      exact h
    have h1 := Real.cos_sq_add_sin_sq φ
    have h2 := Real.cos_sq_add_sin_sq (φ / 2)
    have h3 : |Real.sin (φ / 2)| ^ 2 = Real.sin (φ / 2) ^ 2 := sq_abs _
    nlinarith [h1, h2, hcos, h3]
  have h := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  rcases h with h | h
  · exact h
  · have hnn1 : 0 ≤ ‖Complex.exp ((φ : ℂ) * Complex.I) - 1‖ := norm_nonneg _
    have hnn2 : 0 ≤ 2 * |Real.sin (φ / 2)| := by positivity
    linarith

/-- Dirichlet window magnitude.  For `P > 1` (natural) and any `W`,
`|∑_{j<W} exp (2π i j / P)| = |sin (π W / P)| / |sin (π / P)|`.
In particular this is `0` when `P ∣ W` (see `dirichlet_norm_eq_zero`). -/
theorem dirichlet_norm (P W : ℕ) (hP : 1 < P) :
    ‖∑ j ∈ Finset.range W,
        Complex.exp (((2 * Real.pi * j / P : ℝ) : ℂ) * Complex.I)‖
      = |Real.sin (Real.pi * W / P)| / |Real.sin (Real.pi / P)| := by
  set θ : ℝ := 2 * Real.pi / P with hθ
  set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I) with hz
  have hterm : ∀ j : ℕ,
      Complex.exp (((2 * Real.pi * j / P : ℝ) : ℂ) * Complex.I) = z ^ j := by
    intro j
    rw [hz, ← Complex.exp_nat_mul]
    congr 1
    rw [hθ]
    push_cast
    ring
  have hsum : (∑ j ∈ Finset.range W,
        Complex.exp (((2 * Real.pi * j / P : ℝ) : ℂ) * Complex.I))
      = ∑ j ∈ Finset.range W, z ^ j :=
    Finset.sum_congr rfl fun j _ => hterm j
  have hgeom := geom_sum_mul z W
  have hnorm : ‖∑ j ∈ Finset.range W, z ^ j‖ * ‖z - 1‖ = ‖z ^ W - 1‖ := by
    have h := congrArg (fun u : ℂ => ‖u‖) hgeom
    simpa [norm_mul] using h
  have hzW : z ^ W = Complex.exp (((W * θ : ℝ) : ℂ) * Complex.I) := by
    rw [hz, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hnum : ‖z ^ W - 1‖ = 2 * |Real.sin (Real.pi * W / P)| := by
    rw [hzW, norm_exp_sub_one]
    have harg : W * θ / 2 = Real.pi * W / P := by rw [hθ]; ring
    rw [harg]
  have hden : ‖z - 1‖ = 2 * |Real.sin (Real.pi / P)| := by
    rw [hz, norm_exp_sub_one]
    have harg : θ / 2 = Real.pi / P := by rw [hθ]; ring
    rw [harg]
  have hsin_pos : 0 < Real.sin (Real.pi / P) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · apply div_lt_self Real.pi_pos
      exact_mod_cast hP
  rw [hsum]
  rw [eq_div_iff (ne_of_gt (abs_pos.mpr (ne_of_gt hsin_pos)))]
  have h := hnorm
  rw [hnum, hden] at h
  linarith [h]

/-- When `P ∣ W` and `P > 1`, the Dirichlet window sum vanishes in norm. -/
theorem dirichlet_norm_eq_zero (P W : ℕ) (hP : 1 < P) (hdvd : P ∣ W) :
    ‖∑ j ∈ Finset.range W,
        Complex.exp (((2 * Real.pi * j / P : ℝ) : ℂ) * Complex.I)‖ = 0 := by
  rw [dirichlet_norm P W hP]
  obtain ⟨k, rfl⟩ := hdvd
  have hP' : (P : ℝ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
  have harg : Real.pi * (P * k : ℕ) / P = k * Real.pi := by
    push_cast
    field_simp
  rw [harg, Real.sin_nat_mul_pi]
  simp

/-- Censored geometric mean identity: for `p > 0`,
`∑_{t<C} (1-p)^t = (1 - (1-p)^C) / p`. -/
theorem censored_geometric_sum (p : ℝ) (hp : 0 < p) (C : ℕ) :
    ∑ t ∈ Finset.range C, (1 - p) ^ t = (1 - (1 - p) ^ C) / p := by
  have hne : (1 - p : ℝ) ≠ 1 := by
    intro h
    have : p = 0 := by linarith
    exact ne_of_gt hp this
  rw [geom_sum_eq hne C]
  field_simp
  ring

#print axioms S_ge
#print axioms S_defect
#print axioms S_logConvex
#print axioms hazard_antitone_adjacent
#print axioms norm_exp_sub_one
#print axioms dirichlet_norm
#print axioms dirichlet_norm_eq_zero
#print axioms censored_geometric_sum

end MixtureSurvivalDirichletCensoring
