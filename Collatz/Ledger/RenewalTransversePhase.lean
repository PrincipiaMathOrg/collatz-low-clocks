import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Nondecay of the logarithmic reward on one renewal overshoot window -/

namespace CollatzConjecture

open Finset Filter
open scoped Topology

noncomputable def renewalWindowPhase (t v : ℝ) : ℂ :=
  Complex.exp (((-t*v : ℝ) : ℂ)*Complex.I)

private theorem norm_renewalWindowPhase (t v : ℝ) : ‖renewalWindowPhase t v‖ = 1 := by
  unfold renewalWindowPhase
  exact Complex.norm_exp_ofReal_mul_I _

/-- A nonnegative weighted phase sum in a real band cannot cancel at
frequencies for which that band is contained in a half circle. -/
theorem norm_renewalWindowPhase_sum_ge {ι : Type*} (S : Finset ι) (w z : ι → ℝ)
    {u L t : ℝ} (hf : |t| * L/2 ≤ Real.pi)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hz : ∀ i ∈ S, u ≤ z i ∧ z i ≤ u+L) :
    Real.cos (|t| * L/2)*(∑ i ∈ S, w i) ≤
      ‖∑ i ∈ S, (w i : ℂ)*renewalWindowPhase t (z i)‖ := by
  let mid := u+L/2
  let rot := renewalWindowPhase (-t) mid
  let K := ∑ i ∈ S, (w i : ℂ)*renewalWindowPhase t (z i)
  have hterm (i : ι) (hi : i ∈ S) :
      Real.cos (|t| * L/2)*w i ≤ (rot*((w i : ℂ)*renewalWindowPhase t (z i))).re := by
    have hreal : (rot*((w i : ℂ)*renewalWindowPhase t (z i))).re =
        w i * Real.cos (t*(mid-z i)) := by
      have he : rot*renewalWindowPhase t (z i) =
          Complex.exp (((t*(mid-z i) : ℝ) : ℂ)*Complex.I) := by
        unfold rot renewalWindowPhase
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [show rot*((w i : ℂ)*renewalWindowPhase t (z i)) =
          (w i : ℂ)*(rot*renewalWindowPhase t (z i)) by ring, he]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
    have habs : |t*(mid-z i)| ≤ |t| * L/2 := by
      have hZ := hz i hi
      have hm : |mid-z i| ≤ L/2 := abs_le.mpr ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
      rw [abs_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
    have hcos : Real.cos (|t| * L/2) ≤ Real.cos (t*(mid-z i)) := by
      rw [← Real.cos_abs (t*(mid-z i))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hf habs
    rw [hreal, mul_comm _ (w i)]
    exact mul_le_mul_of_nonneg_left hcos (hw i hi)
  calc
    _ = ∑ i ∈ S, Real.cos (|t| * L/2)*w i := mul_sum _ _ _
    _ ≤ ∑ i ∈ S, (rot*((w i : ℂ)*renewalWindowPhase t (z i))).re := sum_le_sum hterm
    _ = (rot*K).re := by
      unfold K
      rw [mul_sum, Complex.re_sum]
    _ ≤ ‖rot*K‖ := Complex.re_le_norm _
    _ = _ := by rw [norm_mul, norm_renewalWindowPhase, one_mul]

/-- The same band bound holds for summable renewal weights. -/
theorem norm_renewalWindowPhase_tsum_ge {ι : Type*} (w z : ι → ℝ)
    {u L t : ℝ} (hf : |t| * L/2 ≤ Real.pi)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, u ≤ z i ∧ z i ≤ u+L) (hws : Summable w) :
    Real.cos (|t| * L/2)*(∑' i, w i) ≤
      ‖∑' i, (w i : ℂ)*renewalWindowPhase t (z i)‖ := by
  have hn (i : ι) : ‖(w i : ℂ)*renewalWindowPhase t (z i)‖ = w i := by
    rw [norm_mul, norm_renewalWindowPhase, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)]
  have hsum : Summable (fun i => (w i : ℂ)*renewalWindowPhase t (z i)) :=
    (show Summable (fun i => ‖(w i : ℂ)*renewalWindowPhase t (z i)‖) by simpa only [hn] using hws).of_norm
  have hLlim : Tendsto (fun S : Finset ι => Real.cos (|t| * L/2)*(∑ i ∈ S, w i)) atTop
      (𝓝 (Real.cos (|t| * L/2)*(∑' i, w i))) := tendsto_const_nhds.mul hws.hasSum
  have hRlim : Tendsto (fun S : Finset ι =>
      ‖∑ i ∈ S, (w i : ℂ)*renewalWindowPhase t (z i)‖) atTop
      (𝓝 ‖∑' i, (w i : ℂ)*renewalWindowPhase t (z i)‖) := hsum.hasSum.norm
  exact le_of_tendsto_of_tendsto hLlim hRlim (Filter.Eventually.of_forall
    (fun S => norm_renewalWindowPhase_sum_ge S w z hf (fun i _ => hw i) (fun i _ => hz i)))

/-- The explicit Blackwell-window multiplier is nonzero for every
real frequency whenever the window length and drift are positive. -/
theorem renewalWindowMultiplier_ne_zero {L d : ℝ} (hL : 0 < L) (hd : 0 < d) (t : ℝ) :
    (Complex.exp (((1 : ℂ)-(t : ℂ)*Complex.I)*(L : ℂ))-1) /
      (((1 : ℂ)-(t : ℂ)*Complex.I)*(d : ℂ)) ≠ 0 := by
  have hRe (x : ℝ) :
      ((((1 : ℂ)-(t : ℂ)*Complex.I)*(x : ℂ)).re) = x := by
    simp [Complex.mul_re, Complex.sub_re]
  have hnum : Complex.exp (((1 : ℂ)-(t : ℂ)*Complex.I)*(L : ℂ))-1 ≠ 0 := by
    intro he
    have hn := congrArg norm (sub_eq_zero.mp he)
    rw [Complex.norm_exp, hRe L, norm_one] at hn
    exact (ne_of_gt (Real.one_lt_exp_iff.mpr hL)) hn
  have hden : ((1 : ℂ)-(t : ℂ)*Complex.I)*(d : ℂ) ≠ 0 := by
    intro he
    exact hd.ne' (by simpa [hRe d] using congrArg Complex.re he)
  exact div_ne_zero hnum hden

#print axioms norm_renewalWindowPhase_sum_ge
#print axioms norm_renewalWindowPhase_tsum_ge
#print axioms renewalWindowMultiplier_ne_zero

end CollatzConjecture
