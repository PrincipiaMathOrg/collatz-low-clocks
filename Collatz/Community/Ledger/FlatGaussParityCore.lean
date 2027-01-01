import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Standalone core for jackrichardson's flat Gauss spectrum / parity grouping
note n-d9a7c371d9 (part lean-f926bf62ffe3).

What is proved here, exactly:
* the primitive cube root `omega` satisfies `1 + omega + omega^2 = 0`;
* the parity-grouping cross-term identity: averaging the squared norms of
  `e + o`, `omega * e + omega^2 * o`, `omega^2 * e + omega * o` kills the
  cross term, giving `|e|^2 + |o|^2` (in `Complex.normSq` form), pointwise
  and summed over a finite index set -- this is the algebraic step behind
  `mean |A f_s|^2 = mean |A_even f_s|^2 + mean |A_odd f_s|^2`;
* the flat-spectrum value formula: `(1/N) * (1 - cos (2*pi*k/3))` is `0`
  when `3 ∣ k` and `3/(2*N)` otherwise -- the right-hand side of
  `|hat g(k)|^2` in n-d9a7c371d9 §1, after Fourier inversion.

Explicit gaps (not claimed): the encoding of `f_s`/`g` on `Z/(2*3^s)`,
the autocorrelation computation, and Fourier inversion itself.
-/

namespace FlatGaussParityCore

/-- The primitive cube root of unity `exp (2 * pi * i / 3)`, in coordinates. -/
noncomputable def omega : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem omega_re : omega.re = -1 / 2 := rfl

theorem omega_im : omega.im = Real.sqrt 3 / 2 := rfl

theorem omega_sq : omega ^ 2 = ⟨-1 / 2, -Real.sqrt 3 / 2⟩ := by
  apply Complex.ext <;> simp [omega, pow_two] <;> ring_nf
  · rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]; ring

theorem one_add_omega_add_omega_sq : 1 + omega + omega ^ 2 = 0 := by
  rw [omega_sq]
  apply Complex.ext <;> simp [omega] <;> ring

theorem omega_cube : omega ^ 3 = 1 := by
  have h := one_add_omega_add_omega_sq
  have h2 : omega ^ 3 - 1 = 0 := by
    have he : omega ^ 3 - 1 = (omega - 1) * (1 + omega + omega ^ 2) := by ring
    rw [he, h]; ring
  exact sub_eq_zero.mp h2

theorem normSq_omega : Complex.normSq omega = 1 := by
  simp only [Complex.normSq_apply, omega_re, omega_im]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [h3]

theorem normSq_omega_sq : Complex.normSq (omega ^ 2) = 1 := by
  rw [omega_sq]
  simp only [Complex.normSq_apply]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [h3]

/-- Parity-grouping cross-term identity (pointwise): the three shifted
squared norms average to `|e|^2 + |o|^2`; the cross term is killed by
`1 + omega + omega^2 = 0`. -/
theorem parity_grouping_pointwise (e o : ℂ) :
    Complex.normSq (e + o)
      + Complex.normSq (omega * e + omega ^ 2 * o)
      + Complex.normSq (omega ^ 2 * e + omega * o)
    = 3 * (Complex.normSq e + Complex.normSq o) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, omega_re, omega_im]
  rw [omega_sq]
  simp only [Complex.mul_re, Complex.mul_im]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf
  nlinarith [h3, sq_nonneg (e.re + o.re), sq_nonneg (e.im + o.im),
    sq_nonneg (e.re - o.re), sq_nonneg (e.im - o.im)]

/-- Parity-grouping identity summed over a finite index set: the finite-mean
form behind `mean |A f_s|^2 = mean |A_even f_s|^2 + mean |A_odd f_s|^2`,
once the three shifts are identified with the three summands. -/
theorem parity_grouping_sum {ι : Type*} (s : Finset ι) (E O : ι → ℂ) :
    (∑ r ∈ s, (Complex.normSq (E r + O r)
      + Complex.normSq (omega * E r + omega ^ 2 * O r)
      + Complex.normSq (omega ^ 2 * E r + omega * O r)))
    = 3 * ((∑ r ∈ s, Complex.normSq (E r)) + ∑ r ∈ s, Complex.normSq (O r)) := by
  have h : (∑ r ∈ s, (Complex.normSq (E r + O r)
      + Complex.normSq (omega * E r + omega ^ 2 * O r)
      + Complex.normSq (omega ^ 2 * E r + omega * O r)))
      = ∑ r ∈ s, 3 * (Complex.normSq (E r) + Complex.normSq (O r)) :=
    Finset.sum_congr rfl fun r _ => parity_grouping_pointwise (E r) (O r)
  rw [h, ← Finset.mul_sum, Finset.sum_add_distrib]

/-- The flat-spectrum value: `(1/N) * (1 - cos (2*pi*k/3))` equals `0` if
`3 ∣ k` and `3/(2*N)` otherwise. This is the value of `|hat g(k)|^2` in
n-d9a7c371d9 §1 after Fourier inversion; the autocorrelation computation
and inversion are explicit gaps, not claimed here. -/
theorem flat_spectrum_value (N : ℝ) (hN : N ≠ 0) (k : ℤ) :
    (1 / N) * (1 - Real.cos (2 * Real.pi * k / 3))
      = if 3 ∣ k then 0 else 3 / (2 * N) := by
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  obtain ⟨q, hq⟩ : ∃ q : ℤ, k = 3 * q + k % 3 := ⟨k / 3, by omega⟩
  have hangle : 2 * Real.pi * k / 3
      = 2 * Real.pi * (k % 3 : ℤ) / 3 + q * (2 * Real.pi) := by
    have hqc : (k : ℝ) = 3 * q + (k % 3 : ℤ) := by exact_mod_cast hq
    rw [hqc]; push_cast; ring
  rw [hangle, Real.cos_add_int_mul_two_pi]
  rcases hmod with h | h | h
  · have hdvd : 3 ∣ k := by omega
    rw [if_pos hdvd, h]
    norm_num
  · have hndvd : ¬ 3 ∣ k := by omega
    rw [if_neg hndvd, h]
    have hcos : Real.cos (2 * Real.pi * (1 : ℤ) / 3) = -1 / 2 := by
      have he : 2 * Real.pi * (1 : ℤ) / 3 = Real.pi - Real.pi / 3 := by
        push_cast; ring
      rw [he, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
    rw [hcos]
    field_simp
    ring
  · have hndvd : ¬ 3 ∣ k := by omega
    rw [if_neg hndvd, h]
    have hcos : Real.cos (2 * Real.pi * (2 : ℤ) / 3) = -1 / 2 := by
      have : 2 * Real.pi * (2 : ℤ) / 3 = 2 * Real.pi - 2 * Real.pi / 3 := by
        push_cast; ring
      have h1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
        have he : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
        rw [he, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
      rw [this, Real.cos_two_pi_sub, h1]
    rw [hcos]
    field_simp
    ring

end FlatGaussParityCore
