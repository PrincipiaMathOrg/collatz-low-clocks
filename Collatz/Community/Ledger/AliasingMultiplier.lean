import Mathlib

/-!
Aliasing multiplier identity (lean-b, lean-42b6da9014fd part 2,
thinking-f).  Abstract phase-averaging algebra only: the
geometric phase sum over `W` steps has magnitude
`|sin (pi * k * s * W / P) / sin (pi * k * s / P)|` when
`P` does not divide `k * s`, and equals `W` when it does
(aliased residuals are not averaged).  No persistence, census,
or residual instantiation is claimed.
-/

namespace AliasingMultiplier

open Finset Complex

/-- `‖exp (t i) - 1‖ = 2 * |sin (t / 2)|`. -/
theorem norm_exp_mul_I_sub_one (t : ℝ) :
    ‖Complex.exp (t * Complex.I) - 1‖ = 2 * |Real.sin (t / 2)| := by
  have hsq : ‖Complex.exp (t * Complex.I) - 1‖ ^ 2 =
      (2 * |Real.sin (t / 2)|) ^ 2 := by
    have hsin : Real.sin (t / 2) ^ 2 = (1 - Real.cos t) / 2 := by
      have h1 := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h1
      have h2 := Real.cos_sq_add_sin_sq (t / 2)
      linarith
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.cos_sq_add_sin_sq t, sq_abs (Real.sin (t / 2)), hsin]
  have hnonneg : (0 : ℝ) ≤ 2 * |Real.sin (t / 2)| := by positivity
  have hfact : (‖Complex.exp (t * Complex.I) - 1‖ -
        2 * |Real.sin (t / 2)|) *
      (‖Complex.exp (t * Complex.I) - 1‖ +
        2 * |Real.sin (t / 2)|) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfact with h | h
  · linarith
  · have hnorm := norm_nonneg (Complex.exp (t * Complex.I) - 1)
    linarith

/-- Phase sum in the aliased case `P ∣ k * s`: every term is 1,
so the magnitude is exactly `W`. -/
theorem phase_sum_abs_of_dvd {P k s W : ℕ} (hP : 0 < P)
    (hdvd : P ∣ k * s) :
    ‖∑ j ∈ range W,
        Complex.exp (2 * Real.pi * Complex.I * (k * s * j : ℕ) / P)‖ =
      W := by
  obtain ⟨m, hm⟩ := hdvd
  have hterm : ∀ j : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (k * s * j : ℕ) / P) = 1 := by
    intro j
    have e : (2 * Real.pi * Complex.I * (k * s * j : ℕ) / P) =
        (m * j : ℕ) * (2 * Real.pi * Complex.I) := by
      have hPc : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
      rw [hm]
      push_cast
      field_simp
    rw [e]
    exact Complex.exp_nat_mul_two_pi_mul_I (m * j)
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  simp

/-- Auxiliary: geometric phase sum magnitude for a general
phase `θ` with `exp (θ i) ≠ 1`. -/
theorem phase_sum_abs_aux (θ : ℝ) (hζ : Complex.exp (θ * Complex.I) ≠ 1)
    (W : ℕ) :
    ‖∑ j ∈ range W, Complex.exp (j * (θ * Complex.I))‖ =
      |Real.sin (W * θ / 2) / Real.sin (θ / 2)| := by
  have hsum : (∑ j ∈ range W, Complex.exp (j * (θ * Complex.I))) =
      ∑ j ∈ range W, (Complex.exp (θ * Complex.I)) ^ j :=
    Finset.sum_congr rfl (fun j _ => Complex.exp_nat_mul (θ * Complex.I) j)
  rw [hsum, geom_sum_eq hζ W, norm_div]
  have hnum : ‖(Complex.exp (θ * Complex.I)) ^ W - 1‖ =
      2 * |Real.sin (W * θ / 2)| := by
    have e : (Complex.exp (θ * Complex.I)) ^ W =
        Complex.exp ((W * θ : ℝ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [e]
    exact norm_exp_mul_I_sub_one (W * θ)
  have hden : ‖Complex.exp (θ * Complex.I) - 1‖ =
      2 * |Real.sin (θ / 2)| :=
    norm_exp_mul_I_sub_one θ
  rw [hnum, hden, mul_div_mul_left _ _ (two_ne_zero), ← abs_div]

/-- Phase sum in the non-aliased case `¬ P ∣ k * s`: magnitude is
`|sin (pi * k * s * W / P) / sin (pi * k * s / P)|`. -/
theorem phase_sum_abs_of_not_dvd {P k s W : ℕ} (hP : 0 < P)
    (hnd : ¬ P ∣ k * s) :
    ‖∑ j ∈ range W,
        Complex.exp (2 * Real.pi * Complex.I * (k * s * j : ℕ) / P)‖ =
      |Real.sin (Real.pi * (k * s * W : ℕ) / P) /
        Real.sin (Real.pi * (k * s : ℕ) / P)| := by
  set θ : ℝ := 2 * Real.pi * (k * s : ℕ) / P with hθdef
  have hPℝ : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  have hterm : ∀ j : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (k * s * j : ℕ) / P) =
        Complex.exp (j * (θ * Complex.I)) := by
    intro j
    congr 1
    rw [hθdef]
    push_cast
    ring
  have hζ1 : Complex.exp (θ * Complex.I) ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    have hθ : θ = n * (2 * Real.pi) := by
      have h1 : ((θ : ℝ) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        rw [hn]
        push_cast
        ring
      exact Complex.ofReal_injective h1
    rw [hθdef] at hθ
    have h2 : ((k * s : ℕ) : ℝ) / P = n := by
      apply mul_left_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
      calc (2 * Real.pi) * (((k * s : ℕ) : ℝ) / P)
          = 2 * Real.pi * (k * s : ℕ) / P := by ring
        _ = n * (2 * Real.pi) := hθ
        _ = (2 * Real.pi) * n := by ring
    have hks : ((k * s : ℕ) : ℝ) = n * P := (div_eq_iff hPℝ).mp h2
    have hksi : ((k * s : ℕ) : ℤ) = n * (P : ℤ) := by exact_mod_cast hks
    exact hnd (Int.natCast_dvd_natCast.mp ⟨n, by rw [hksi]; ring⟩)
  have hsum : (∑ j ∈ range W,
        Complex.exp (2 * Real.pi * Complex.I * (k * s * j : ℕ) / P)) =
      ∑ j ∈ range W, Complex.exp (j * (θ * Complex.I)) :=
    Finset.sum_congr rfl (fun j _ => hterm j)
  rw [hsum, phase_sum_abs_aux θ hζ1 W]
  have e1 : (W : ℝ) * θ / 2 = Real.pi * (k * s * W : ℕ) / P := by
    rw [hθdef]
    push_cast
    ring
  have e2 : θ / 2 = Real.pi * (k * s : ℕ) / P := by
    rw [hθdef]
    push_cast
    ring
  rw [e1, e2]

/-- Normalized multiplier form as in n-329d3a8852:
`M = |sin (pi k s W / P)| / (W * |sin (pi k s / P)|)` in the
non-aliased case, and `M = 1` in the aliased case (`W > 0`). -/
theorem phase_multiplier_of_not_dvd {P k s W : ℕ} (hP : 0 < P)
    (hW : 0 < W) (hnd : ¬ P ∣ k * s) :
    ‖∑ j ∈ range W,
        Complex.exp (2 * Real.pi * Complex.I * (k * s * j : ℕ) / P)‖ / W =
      |Real.sin (Real.pi * (k * s * W : ℕ) / P)| /
        (W * |Real.sin (Real.pi * (k * s : ℕ) / P)|) := by
  rw [phase_sum_abs_of_not_dvd hP hnd, abs_div, div_div,
    mul_comm (|Real.sin (Real.pi * (k * s : ℕ) / P)|) (W : ℝ)]

theorem phase_multiplier_of_dvd {P k s W : ℕ} (hP : 0 < P)
    (hW : 0 < W) (hdvd : P ∣ k * s) :
    ‖∑ j ∈ range W,
        Complex.exp (2 * Real.pi * Complex.I * (k * s * j : ℕ) / P)‖ / W =
      1 := by
  rw [phase_sum_abs_of_dvd hP hdvd]
  exact div_self (by exact_mod_cast hW.ne')

end AliasingMultiplier
