import Mathlib

/-!
# Full-period second moment of a cosine product

For `M > 0` and integers `c₀, …, c_{t-1}` with no nonzero resonance — `M ∣ ∑ ε_j c_j` with
`ε ∈ {-1,0,1}^t` forces `ε = 0` — the full-period mean of `∏_j cos²(π m c_j / M)` is `2^{-t}`:
`(∑_{m<M} ∏_j cos(π m c_j / M)^2) / M = 1 / 2^t`.

Proof: `cos² x = (1 + cos 2x)/2`, `1 + cos θ = e^{-iθ}/2 + 1 + e^{iθ}/2`, expand the product over
`ε ∈ {-1,0,1}^t`, and use `∑_{m<M} e^{2πimk/M} = M·[M ∣ k]`. Only `ε = 0` survives.
With `SignedResonanceVanishing.eq_zero_of_dvd` this is item (2) of lean-113800ec664b.
-/

namespace CollatzConjecture.CosSecondMoment


open Complex Finset

/-- Full-period sum of additive characters. -/
theorem sum_exp_eq {M : ℕ} (hM : 0 < M) (k : ℤ) :
    ∑ m ∈ range M, exp (2 * Real.pi * I * m * k / M) = if (M : ℤ) ∣ k then (M : ℂ) else 0 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have hpow : ∀ m : ℕ, exp (2 * Real.pi * I * m * k / M) = exp (2 * Real.pi * I * k / M) ^ m := by
    intro m; rw [← exp_nat_mul]; congr 1; ring
  simp_rw [hpow]
  split_ifs with hd
  · obtain ⟨q, rfl⟩ := hd
    have h1 : exp (2 * Real.pi * I * ((M * q : ℤ) : ℂ) / M) = 1 := by
      rw [show 2 * Real.pi * I * ((M * q : ℤ) : ℂ) / M = q * (2 * Real.pi * I) by push_cast; field_simp]
      exact exp_int_mul_two_pi_mul_I q
    simp only [h1, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
  · have hne : exp (2 * Real.pi * I * k / M) ≠ 1 := by
      intro h1
      rw [exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      apply hd
      refine ⟨n, ?_⟩
      rw [div_eq_iff hM'] at hn
      have hk : (k : ℂ) = (M : ℂ) * n := mul_left_cancel₀ h2 (by rw [hn]; ring)
      exact_mod_cast hk
    have hM1 : exp (2 * Real.pi * I * k / M) ^ M = 1 := by
      rw [← exp_nat_mul, show (M : ℂ) * (2 * Real.pi * I * k / M) = k * (2 * Real.pi * I) by field_simp]
      exact exp_int_mul_two_pi_mul_I k
    rw [geom_sum_eq hne, hM1, sub_self, zero_div]

/-- The frequencies `{-1, 0, 1}`. -/
def S : Finset ℤ := {-1, 0, 1}

/-- Fourier weights of `1 + cos`: `1` at `0`, `1/2` at `±1`. -/
noncomputable def w (e : ℤ) : ℂ := if e = 0 then 1 else 1 / 2

theorem one_add_cos (θ : ℂ) : 1 + cos θ = ∑ e ∈ S, w e * exp (e * θ * I) := by
  rw [S, sum_insert (by decide), sum_insert (by decide), sum_singleton, Complex.cos]
  simp only [w]
  norm_num
  ring_nf

theorem prod_one_add_cos {t : ℕ} (θ : Fin t → ℂ) :
    ∏ j, (1 + cos (θ j)) = ∑ ε ∈ Fintype.piFinset (fun _ => S),
      (∏ j, w (ε j)) * exp ((∑ j, (ε j : ℂ) * θ j) * I) := by
  simp_rw [one_add_cos]
  rw [prod_univ_sum]
  apply sum_congr rfl
  intro ε _
  rw [sum_mul, exp_sum, ← prod_mul_distrib]

theorem sum_prod_one_add_cos {t M : ℕ} (hM : 0 < M) (c : Fin t → ℤ)
    (hres : ∀ ε : Fin t → ℤ, (∀ j, ε j ∈ S) → (M : ℤ) ∣ ∑ j, ε j * c j → ε = 0) :
    ∑ m ∈ range M, ∏ j, (1 + cos (2 * Real.pi * m * c j / M)) = M := by
  simp_rw [prod_one_add_cos]
  rw [sum_comm]
  have key : ∀ ε : Fin t → ℤ, ∑ m ∈ range M, (∏ j, w (ε j)) *
      exp ((∑ j, (ε j : ℂ) * (2 * Real.pi * m * c j / M)) * I) =
      (∏ j, w (ε j)) * (if (M : ℤ) ∣ ∑ j, ε j * c j then (M : ℂ) else 0) := by
    intro ε
    rw [← mul_sum, ← sum_exp_eq hM]
    refine congrArg _ (sum_congr rfl fun m _ => congrArg cexp ?_)
    push_cast
    simp only [sum_mul, mul_sum, sum_div]
    apply sum_congr rfl
    intro j _
    ring
  rw [sum_congr rfl (fun ε _ => key ε), sum_eq_single (0 : Fin t → ℤ)]
  · have h0 : (M : ℤ) ∣ ∑ j, (0 : Fin t → ℤ) j * c j := by simp
    rw [if_pos h0]
    simp only [Pi.zero_apply, w, eq_self_iff_true, ite_true, prod_const_one, one_mul]
  · intro ε hε hne
    have hnd : ¬ (M : ℤ) ∣ ∑ j, ε j * c j :=
      fun hd => hne (hres ε (Fintype.mem_piFinset.1 hε) hd)
    rw [if_neg hnd, mul_zero]
  · intro h
    exact absurd (Fintype.mem_piFinset.2 fun _ => by simp [S]) h

/-- Full-period mean of the squared cosine product is `2^{-t}` without resonance. -/
theorem mean_prod_cos_sq {t M : ℕ} (hM : 0 < M) (c : Fin t → ℤ)
    (hres : ∀ ε : Fin t → ℤ, (∀ j, ε j ∈ S) → (M : ℤ) ∣ ∑ j, ε j * c j → ε = 0) :
    (∑ m ∈ range M, ∏ j, Real.cos (Real.pi * m * c j / M) ^ 2) / M = 1 / 2 ^ t := by
  have hR : ∑ m ∈ range M, ∏ j, (1 + Real.cos (2 * Real.pi * m * c j / M)) = M := by
    have h : ((∑ m ∈ range M, ∏ j, (1 + Real.cos (2 * Real.pi * m * c j / M)) : ℝ) : ℂ) = (M : ℂ) := by
      push_cast [Complex.ofReal_cos]
      exact sum_prod_one_add_cos hM c hres
    exact_mod_cast h
  have hp : ∀ m : ℕ, ∏ j, Real.cos (Real.pi * m * c j / M) ^ 2 =
      (∏ j, (1 + Real.cos (2 * Real.pi * m * c j / M))) / 2 ^ t := by
    intro m
    rw [eq_div_iff (by positivity), show (2 : ℝ) ^ t = ∏ _j : Fin t, (2 : ℝ) by simp,
      ← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    rw [Real.cos_sq, show 2 * (Real.pi * m * c j / M) = 2 * Real.pi * m * c j / M by ring]
    ring
  simp_rw [hp]
  rw [← sum_div, hR]
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp

end CollatzConjecture.CosSecondMoment
