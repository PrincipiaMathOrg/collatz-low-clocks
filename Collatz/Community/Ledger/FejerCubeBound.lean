import Mathlib

/-!
# Pointwise bounds for the Fejér cube `G = f^3`

`f N θ = (sin(π N θ) / (N sin(π θ)))^2` (Lean's `x/0 = 0` makes `f = 0` at integers; the true
value there is `1`, so the upper bounds below hold for the genuine kernel too). With
`‖θ‖ = |θ - round θ|`, `N = ⌈K⌉₊`:
* `0 ≤ G ≤ 1`;
* `G ≤ (K‖θ‖)^{-5}` once `K‖θ‖ > 1`, hence `G ≤ min(1, (K‖θ‖)^{-5})`.
This is the pointwise half of lean-3e6238a44e65 (n-09b904d60c); the Fourier-coefficient half
is not here.
-/

namespace CollatzConjecture.FejerCubeBound


open Real

noncomputable def f (N : ℕ) (θ : ℝ) : ℝ := (sin (π * N * θ) / (N * sin (π * θ))) ^ 2

theorem abs_sin_nat_mul_le (n : ℕ) (x : ℝ) : |sin (n * x)| ≤ n * |sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, sin_add]
    have h1 : |sin (n * x) * cos x| ≤ |sin (n * x)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one x)
    have h2 : |cos (n * x) * sin x| ≤ |sin x| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
    linarith [abs_add_le (sin (n * x) * cos x) (cos (n * x) * sin x)]

/-- Jordan: `2|θ - round θ| ≤ |sin(π θ)|`. -/
theorem two_mul_abs_le_abs_sin (θ : ℝ) : 2 * |θ - round θ| ≤ |sin (π * θ)| := by
  have hr : |θ - round θ| ≤ 1 / 2 := abs_sub_round θ
  have hs : |sin (π * θ)| = |sin (π * (θ - round θ))| := by
    rw [show π * θ = π * (θ - round θ) + (round θ : ℤ) * π by ring, sin_add_int_mul_pi,
      abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hs]
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → 2 * x ≤ |sin (π * x)| := by
    intro x h0 h1
    have hj := mul_le_sin (show 0 ≤ π * x by positivity) (by nlinarith [pi_pos])
    rw [abs_of_nonneg (le_trans (by positivity) hj)]
    calc 2 * x = 2 / π * (π * x) := by field_simp
      _ ≤ sin (π * x) := hj
  rcases le_or_gt 0 (θ - round θ) with h | h
  · rw [abs_of_nonneg h] at hr ⊢; exact key _ h hr
  · rw [abs_of_neg h] at hr ⊢
    rw [show π * (θ - round θ) = -(π * -(θ - round θ)) by ring, sin_neg, abs_neg]
    exact key _ (by linarith) hr

theorem f_nonneg (N : ℕ) (θ : ℝ) : 0 ≤ f N θ := sq_nonneg _

theorem f_le_one (N : ℕ) (θ : ℝ) : f N θ ≤ 1 := by
  unfold f
  rw [div_pow]
  by_cases h : (N : ℝ) * sin (π * θ) = 0
  · simp [h]
  · rw [div_le_one (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h)))]
    rw [sq_le_sq, abs_mul, Nat.abs_cast]
    have := abs_sin_nat_mul_le N (π * θ)
    rwa [show (N : ℝ) * (π * θ) = π * N * θ by ring] at this

theorem f_le {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) (hd : θ - round θ ≠ 0) :
    f N θ ≤ 1 / (4 * N ^ 2 * (θ - round θ) ^ 2) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hj := two_mul_abs_le_abs_sin θ
  have hd2 : 0 < (θ - round θ) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hd))
  have hsq : 4 * (θ - round θ) ^ 2 ≤ sin (π * θ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hj 2
    rw [mul_pow, sq_abs, sq_abs] at this
    linarith
  have hpos : 0 < 4 * N ^ 2 * (θ - round θ) ^ 2 := by positivity
  unfold f
  rw [div_pow, mul_pow]
  calc sin (π * N * θ) ^ 2 / (N ^ 2 * sin (π * θ) ^ 2)
      ≤ 1 / (N ^ 2 * sin (π * θ) ^ 2) := by
        gcongr
        exact sin_sq_le_one _
    _ ≤ 1 / (4 * N ^ 2 * (θ - round θ) ^ 2) := by
        apply one_div_le_one_div_of_le hpos
        nlinarith

/-- `G = f^3 ≤ (K‖θ‖)^{-5}` once `K‖θ‖ > 1`, for any `N ≥ K`. -/
theorem cube_le {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : K ≤ N) (θ : ℝ)
    (h : 1 < K * |θ - round θ|) : f N θ ^ 3 ≤ 1 / (K * |θ - round θ|) ^ 5 := by
  set d := |θ - round θ| with hd
  have hd0 : 0 < d := by
    by_contra hc; push_neg at hc; nlinarith [abs_nonneg (θ - round θ)]
  have hne : θ - round θ ≠ 0 := fun e => by rw [hd, e, abs_zero] at hd0; exact lt_irrefl _ hd0
  have hN1 : 1 ≤ N := by
    have : (0 : ℝ) < N := lt_of_lt_of_le hK hN
    exact_mod_cast this
  have hf : f N θ ≤ 1 / (4 * N ^ 2 * d ^ 2) := by
    rw [hd, sq_abs]; exact f_le hN1 θ hne
  have hpos : 0 < 4 * (N : ℝ) ^ 2 * d ^ 2 := by
    have : (0 : ℝ) < N := lt_of_lt_of_le hK hN
    positivity
  calc f N θ ^ 3 ≤ (1 / (4 * N ^ 2 * d ^ 2)) ^ 3 :=
        pow_le_pow_left₀ (f_nonneg N θ) hf 3
    _ = 1 / (64 * ((N : ℝ) * d) ^ 6) := by ring
    _ ≤ 1 / (K * d) ^ 5 := by
        apply one_div_le_one_div_of_le (by positivity)
        have h1 : (K * d) ^ 5 ≤ (K * d) ^ 6 := pow_le_pow_right₀ h.le (by norm_num)
        have h2 : (K * d) ^ 6 ≤ ((N : ℝ) * d) ^ 6 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hN hd0.le) 6
        nlinarith [pow_nonneg (mul_nonneg (show (0 : ℝ) ≤ N by positivity) hd0.le) 6]

/-- With `N = ⌈K⌉₊`: `0 ≤ G ≤ min(1, (K‖θ‖)^{-5})`. -/
theorem cube_le_min {K : ℝ} (hK : 0 < K) (θ : ℝ) :
    0 ≤ f ⌈K⌉₊ θ ^ 3 ∧ f ⌈K⌉₊ θ ^ 3 ≤ 1 ∧
      (1 < K * |θ - round θ| → f ⌈K⌉₊ θ ^ 3 ≤ 1 / (K * |θ - round θ|) ^ 5) :=
  ⟨pow_nonneg (f_nonneg _ _) 3, pow_le_one₀ (f_nonneg _ _) (f_le_one _ _),
    cube_le hK (Nat.le_ceil K) θ⟩

end CollatzConjecture.FejerCubeBound
