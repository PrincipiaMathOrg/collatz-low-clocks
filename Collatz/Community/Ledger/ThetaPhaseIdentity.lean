import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Theta phase identity from jackrichardson's n-44f87b1127 §1
(part lean-c96f0ec4c6ed).

Scope: the exact phase factorisation for
`theta_u = a / 2^m + b / 3^k`, the resulting finite-mean decomposition
with an `r < m` error bound, the `theta_u = 1/3` special case, and
`dist (2^m / 3, ℤ) = 1/3`.  The factor `f_s(r+h) * conj (f_s(r))`
enters as an arbitrary complex sequence `F`; no bound on `t_near`,
no `G2` bound, and no callback discharge is claimed.  Collatz is not
proved.
-/

open Finset Complex

namespace ThetaPhaseIdentity

/-- The phase `exp (2πi x)` for real `x`. -/
noncomputable def phase (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

theorem phase_add_int (x : ℝ) (n : ℤ) : phase (x + n) = phase x := by
  unfold phase
  have h : (2 * Real.pi * Complex.I * ((x + n : ℝ) : ℂ))
      = (n : ℂ) * (2 * Real.pi * Complex.I) + (2 * Real.pi * Complex.I * (x : ℂ)) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [show (2 * Real.pi * Complex.I * ((x + y : ℝ) : ℂ))
      = (2 * Real.pi * Complex.I * (x : ℂ)) + (2 * Real.pi * Complex.I * (y : ℂ)) by
    push_cast; ring, Complex.exp_add]

theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  unfold phase
  rw [show (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- §1 factorisation: if `c / 3^s = a / 2^m + b / 3^k - (2^h - 1) / 3^s`
(the `u = c + 2^h - 1 = a * 3^s / 2^m + b * 3^(s-k)` hypothesis of
n-44f87b1127, divided by `3^s`), then for every `r ≥ m`,
`exp (2πi c 2^r / 3^s) = exp (2πi b 2^r / 3^k) * exp (-2πi (2^h - 1) 2^r / 3^s)`. -/
theorem phase_factor {c : ℝ} {a b : ℤ} {h k m r s : ℕ} (hrm : m ≤ r)
    (hc : c / 3 ^ s = a / 2 ^ m + b / 3 ^ k - (2 ^ h - 1) / 3 ^ s) :
    phase (c * 2 ^ r / 3 ^ s)
      = phase (b * 2 ^ r / 3 ^ k) * phase (-((2 ^ h - 1) * 2 ^ r / 3 ^ s)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrm
  have h3s : (3 : ℝ) ^ s ≠ 0 := by positivity
  have h3k : (3 : ℝ) ^ k ≠ 0 := by positivity
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  have key : c * 2 ^ (m + d) / 3 ^ s
      = (b * 2 ^ (m + d) / 3 ^ k + (-((2 ^ h - 1) * 2 ^ (m + d) / 3 ^ s)))
        + (a * 2 ^ d : ℤ) := by
    field_simp at hc ⊢
    have hc' := congrArg (fun y : ℝ => y * (2 : ℝ) ^ d) hc
    push_cast at hc' ⊢
    ring_nf at hc' ⊢
    linarith [hc']
  rw [key, phase_add_int, phase_add]

/-- `prod_near(r)` of n-44f87b1127, with `F r = f_s(r+h) * conj (f_s(r))`
abstracted. -/
noncomputable def prodNear (h s : ℕ) (F : ℕ → ℂ) (r : ℕ) : ℂ :=
  phase (-((2 ^ h - 1) * 2 ^ r / 3 ^ s)) * F r

/-- The finite mean `t_s(h,c) = B⁻¹ * (1/N) * ∑_{r<N} phase (c 2^r / 3^s) * F r`. -/
noncomputable def tMean (B : ℂ) (N : ℕ) (F : ℕ → ℂ) (c : ℝ) (s : ℕ) : ℂ :=
  B⁻¹ * ((N : ℂ)⁻¹ * ∑ r ∈ Finset.range N, phase (c * 2 ^ r / 3 ^ s) * F r)

theorem norm_prodNear (h s : ℕ) (F : ℕ → ℂ) (r : ℕ) :
    ‖prodNear h s F r‖ = ‖F r‖ := by
  unfold prodNear
  rw [norm_mul, norm_phase, one_mul]

/-- Mean decomposition: under the §1 hypothesis, `tMean` equals the
`r ≥ m` twisted mean of `prodNear` plus an error `E` with
`‖E‖ ≤ (∑_{r<m} ‖prodNear r‖) / (N * ‖B‖)`, in particular at most
the `∑_{r<m} 2‖prod_near(r)‖ / (N * ‖B‖)` bound of n-44f87b1127. -/
theorem tMean_decomp {B : ℂ} (hB : B ≠ 0) {N : ℕ} (hN : N ≠ 0) (F : ℕ → ℂ)
    {c : ℝ} {a b : ℤ} {h k m s : ℕ} (hmN : m ≤ N)
    (hc : c / 3 ^ s = a / 2 ^ m + b / 3 ^ k - (2 ^ h - 1) / 3 ^ s) :
    ∃ E : ℂ, tMean B N F c s
        = B⁻¹ * ((N : ℂ)⁻¹
            * ∑ r ∈ Finset.Ico m N, phase (b * 2 ^ r / 3 ^ k) * prodNear h s F r) + E
      ∧ ‖E‖ ≤ (∑ r ∈ Finset.range m, ‖prodNear h s F r‖) / (N * ‖B‖) := by
  refine ⟨B⁻¹ * ((N : ℂ)⁻¹ * ∑ r ∈ Finset.range m, phase (c * 2 ^ r / 3 ^ s) * F r), ?_, ?_⟩
  · unfold tMean prodNear
    have hterm : ∀ r ∈ Finset.Ico m N,
        phase (c * 2 ^ r / 3 ^ s) * F r
          = phase (b * 2 ^ r / 3 ^ k)
            * (phase (-((2 ^ h - 1) * 2 ^ r / 3 ^ s)) * F r) := by
      intro r hr
      rw [Finset.mem_Ico] at hr
      rw [phase_factor hr.1 hc]
      ring
    rw [← Finset.sum_range_add_sum_Ico _ hmN, Finset.sum_congr rfl hterm]
    ring
  · have hsum : ‖∑ r ∈ Finset.range m, phase (c * 2 ^ r / 3 ^ s) * F r‖
        ≤ ∑ r ∈ Finset.range m, ‖prodNear h s F r‖ := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun r _ => ?_)
      rw [norm_mul, norm_phase, one_mul, norm_prodNear]
    have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hB' : (0 : ℝ) < ‖B‖ := norm_pos_iff.mpr hB
    calc ‖B⁻¹ * ((N : ℂ)⁻¹ * ∑ r ∈ Finset.range m, phase (c * 2 ^ r / 3 ^ s) * F r)‖
        = ‖B‖⁻¹ * ((N : ℝ)⁻¹
            * ‖∑ r ∈ Finset.range m, phase (c * 2 ^ r / 3 ^ s) * F r‖) := by
          rw [norm_mul, norm_mul, norm_inv, norm_inv]
          simp
      _ ≤ ‖B‖⁻¹ * ((N : ℝ)⁻¹ * ∑ r ∈ Finset.range m, ‖prodNear h s F r‖) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (∑ r ∈ Finset.range m, ‖prodNear h s F r‖) / (N * ‖B‖) := by
          field_simp

private theorem four_pow_eq (t : ℕ) : ∃ q : ℕ, 4 ^ t = 3 * q + 1 := by
  induction t with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨4 * q + 1, by rw [pow_succ, hq]; ring⟩

private theorem two_mul_four_pow_eq (t : ℕ) : ∃ q : ℕ, 2 * 4 ^ t = 3 * q + 2 := by
  obtain ⟨q, hq⟩ := four_pow_eq t
  exact ⟨2 * q, by rw [hq]; ring⟩

/-- `exp (2πi * 2^r / 3) = -1/2 + i (-1)^r √3 / 2`. -/
theorem phase_two_pow_div_three (r : ℕ) :
    phase ((2 : ℝ) ^ r / 3) = (-(1 / 2 : ℂ)) + Complex.I * ((-1 : ℝ) ^ r * Real.sqrt 3 / 2) := by
  have h13 : phase (1 / 3 : ℝ) = (-(1 / 2 : ℂ)) + Complex.I * (Real.sqrt 3 / 2) := by
    unfold phase
    rw [show (2 * Real.pi * Complex.I * ((1 / 3 : ℝ) : ℂ))
        = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I]
    have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show (2 * Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show (2 * Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [hcos, hsin]
    push_cast
    ring_nf
  have h23 : phase (2 / 3 : ℝ) = (-(1 / 2 : ℂ)) + Complex.I * (-(Real.sqrt 3 / 2)) := by
    unfold phase
    rw [show (2 * Real.pi * Complex.I * ((2 / 3 : ℝ) : ℂ))
        = ((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I]
    have hcos : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
      rw [show (4 * Real.pi / 3) = Real.pi / 3 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_three]
      norm_num
    have hsin : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      rw [show (4 * Real.pi / 3) = Real.pi / 3 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_three]
    rw [hcos, hsin]
    push_cast
    ring_nf
  rcases Nat.even_or_odd r with hr | hr
  · obtain ⟨t, rfl⟩ := hr
    obtain ⟨q, hq⟩ := four_pow_eq t
    have hmod : (2 : ℝ) ^ (t + t) / 3 = 1 / 3 + (q : ℤ) := by
      have hpow : (2 : ℝ) ^ (t + t) = 4 ^ t := by
        rw [pow_add, ← mul_pow]; norm_num
      have hq' : (4 : ℝ) ^ t = 3 * q + 1 := by exact_mod_cast hq
      rw [hpow, hq']
      push_cast
      ring
    rw [hmod, phase_add_int, h13]
    have hpar : (((-1 : ℝ)) ^ (t + t) : ℂ) = 1 := by
      have h1 : ((-1 : ℝ)) ^ (t + t) = 1 := by
        rw [← two_mul, pow_mul]; simp
      exact_mod_cast h1
    rw [hpar]
    push_cast
    ring
  · obtain ⟨t, rfl⟩ := hr
    obtain ⟨q, hq⟩ := two_mul_four_pow_eq t
    have hmod : (2 : ℝ) ^ (2 * t + 1) / 3 = 2 / 3 + (q : ℤ) := by
      have hpow : (2 : ℝ) ^ (2 * t + 1) = 2 * 4 ^ t := by
        rw [pow_succ, pow_mul]; norm_num; ring
      have hq' : (2 : ℝ) * 4 ^ t = 3 * q + 2 := by exact_mod_cast hq
      rw [hpow, hq']
      push_cast
      ring
    rw [hmod, phase_add_int, h23]
    simp [pow_add, pow_succ]
    ring

/-- Special case `theta_u = 1/3` (`u = 3^(s-1)`, `s ≥ 1`):
`t_s(h, 3^(s-1) - (2^h - 1)) = -t_near / 2 + i (√3/2) D_s(h)`, where
`t_near = B⁻¹ * mean (prodNear)` and
`D_s(h) = B⁻¹ * mean ((-1)^r * prodNear r)`. -/
theorem tMean_one_third {B : ℂ} {N : ℕ} (F : ℕ → ℂ) {h s : ℕ} (hs : 1 ≤ s) :
    tMean B N F ((3 : ℝ) ^ (s - 1) - ((2 : ℝ) ^ h - 1)) s
      = -(B⁻¹ * ((N : ℂ)⁻¹ * ∑ r ∈ Finset.range N, prodNear h s F r)) / 2
        + Complex.I * (Real.sqrt 3 / 2)
          * (B⁻¹ * ((N : ℂ)⁻¹
              * ∑ r ∈ Finset.range N, ((-1 : ℝ) ^ r : ℂ) * prodNear h s F r)) := by
  unfold tMean prodNear
  have hterm : ∀ r ∈ Finset.range N,
      phase (((3 : ℝ) ^ (s - 1) - ((2 : ℝ) ^ h - 1)) * 2 ^ r / 3 ^ s) * F r
        = (-1 / 2) * (phase (-((2 ^ h - 1) * 2 ^ r / 3 ^ s)) * F r)
          + Complex.I * (Real.sqrt 3 / 2)
            * (((-1 : ℝ) ^ r : ℂ)
              * (phase (-((2 ^ h - 1) * 2 ^ r / 3 ^ s)) * F r)) := by
    intro r _
    have hsplit : ((3 : ℝ) ^ (s - 1) - ((2 : ℝ) ^ h - 1)) * 2 ^ r / 3 ^ s
        = (2 : ℝ) ^ r / 3 + (-(((2 : ℝ) ^ h - 1) * 2 ^ r / 3 ^ s)) := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
      have h1 : (1 + t - 1) = t := by omega
      rw [h1]
      field_simp
      ring
    rw [hsplit, phase_add, phase_two_pow_div_three]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- `‖2^m / 3‖ = 1/3`: every integer is at distance at least `1/3`
from `2^m / 3`, and some integer attains `1/3`. -/
theorem dist_two_pow_div_three (m : ℕ) :
    (∀ n : ℤ, (1 : ℝ) / 3 ≤ |(2 : ℝ) ^ m / 3 - n|)
      ∧ ∃ n : ℤ, |(2 : ℝ) ^ m / 3 - n| = 1 / 3 := by
  have hnot : ¬ (3 : ℤ) ∣ (2 : ℤ) ^ m := by
    intro hdvd
    have h3n : (3 : ℕ) ∣ 2 ^ m := by exact_mod_cast hdvd
    have hprime : Nat.Prime 3 := by decide
    have h2 := Nat.Prime.dvd_of_dvd_pow hprime h3n
    norm_num at h2
  constructor
  · intro n
    have hne : (2 : ℤ) ^ m - 3 * n ≠ 0 := by
      intro hzero
      apply hnot
      exact ⟨n, by linarith [hzero]⟩
    have hge : (1 : ℝ) ≤ |(2 : ℝ) ^ m - 3 * n| := by
      have h1 : 1 ≤ |(2 : ℤ) ^ m - 3 * n| := Int.one_le_abs hne
      have h2 : ((1 : ℤ) : ℝ) ≤ |(((2 : ℤ) ^ m - 3 * n : ℤ) : ℝ)| := by exact_mod_cast h1
      push_cast at h2
      simpa using h2
    rw [show (2 : ℝ) ^ m / 3 - n = ((2 : ℝ) ^ m - 3 * n) / 3 by push_cast; ring,
      abs_div]
    norm_num
    linarith [hge]
  · rcases Nat.even_or_odd m with hm | hm
    · obtain ⟨t, rfl⟩ := hm
      obtain ⟨q, hq⟩ := four_pow_eq t
      refine ⟨(q : ℤ), ?_⟩
      have hpow : (2 : ℝ) ^ (t + t) = 4 ^ t := by
        rw [pow_add, ← mul_pow]; norm_num
      have hq' : (4 : ℝ) ^ t = 3 * q + 1 := by exact_mod_cast hq
      rw [hpow, hq']
      push_cast
      rw [show (3 * (q : ℝ) + 1) / 3 - q = 1 / 3 by ring]
      norm_num
    · obtain ⟨t, rfl⟩ := hm
      obtain ⟨q, hq⟩ := two_mul_four_pow_eq t
      refine ⟨(q : ℤ) + 1, ?_⟩
      have hpow : (2 : ℝ) ^ (2 * t + 1) = 2 * 4 ^ t := by
        rw [pow_succ, pow_mul]; norm_num; ring
      have hq' : (2 : ℝ) * 4 ^ t = 3 * q + 2 := by exact_mod_cast hq
      rw [hpow, hq']
      push_cast
      rw [show (3 * (q : ℝ) + 2) / 3 - (q + 1) = -(1 / 3) by ring]
      norm_num

#print axioms phase_factor
#print axioms tMean_decomp
#print axioms tMean_one_third
#print axioms dist_two_pow_div_three

end ThetaPhaseIdentity
