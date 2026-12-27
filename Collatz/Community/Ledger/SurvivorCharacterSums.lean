import Collatz.Community.Ledger.SurvivorModFour

/-!
# Character sums of surviving residues at `u = 2^{H-1}, 2^{H-2}` (n-3b71dbe013)

`Ahat H A u = Σ_{a ∈ A} exp(2π i a u / 2^H)` for a finite set `A` of naturals (residues mod `2^H`).

* `ahat_half`: if every `a ∈ A` is odd and `H ≥ 1`, then `Ahat H A (2^{H-1}) = -|A|`.
* `ahat_quarter`: if every `a ∈ A` is `3 mod 4` and `H ≥ 2`, then `Ahat H A (2^{H-2}) = -i·|A|`.
* `norm_ahat_half`, `norm_ahat_quarter`: both have absolute value `|A|`.
* `ahat_quarter_shift`: under the same hypothesis, `Ahat H A (u + 2^{H-2}) = -i · Ahat H A u`,
  so `‖Ahat‖` is invariant under the quarter shift (`norm_ahat_quarter_shift`).
* `survivors_*`: the same for the surviving set `SurvivorModFour.A H` (`H ≥ 2`), using
  `SurvivorModFour.mem_A_mod_four`.

Parseval `Σ_u ‖Ahat u‖^2 = 2^H |A|` is not proved here.
-/

namespace CollatzConjecture.SurvivorCharacterSums

/-- The additive character sum of `A` at frequency `u` modulo `2^H`. -/
noncomputable def Ahat (H : ℕ) (A : Finset ℕ) (u : ℕ) : ℂ :=
  ∑ a ∈ A, Complex.exp (2 * Real.pi * Complex.I * a * u / 2 ^ H)

theorem exp_pi_half_I : Complex.exp (Real.pi / 2 * Complex.I) = Complex.I := by
  first
    | exact Complex.exp_pi_div_two_mul_I
    | (rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring)

theorem term_half {H a : ℕ} (hH : 1 ≤ H) (ha : a % 2 = 1) :
    Complex.exp (2 * Real.pi * Complex.I * a * (2 ^ (H - 1) : ℕ) / 2 ^ H) = -1 := by
  obtain ⟨k, rfl⟩ : ∃ k, H = k + 1 := ⟨H - 1, by omega⟩
  have harg : 2 * Real.pi * Complex.I * a * ((2 ^ (k + 1 - 1) : ℕ) : ℂ) / 2 ^ (k + 1) =
      (a : ℂ) * (Real.pi * Complex.I) := by
    rw [show k + 1 - 1 = k by omega]
    push_cast
    field_simp
    ring
  rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  exact Odd.neg_one_pow (Nat.odd_iff.mpr ha)

theorem term_quarter {H a : ℕ} (hH : 2 ≤ H) (ha : a % 4 = 3) :
    Complex.exp (2 * Real.pi * Complex.I * a * (2 ^ (H - 2) : ℕ) / 2 ^ H) = -Complex.I := by
  obtain ⟨k, rfl⟩ : ∃ k, H = k + 2 := ⟨H - 2, by omega⟩
  have harg : 2 * Real.pi * Complex.I * a * ((2 ^ (k + 2 - 2) : ℕ) : ℂ) / 2 ^ (k + 2) =
      (a : ℂ) * (Real.pi / 2 * Complex.I) := by
    rw [show k + 2 - 2 = k by omega]
    push_cast
    field_simp
    ring
  rw [harg, Complex.exp_nat_mul, exp_pi_half_I]
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]; ring
  rw [show a = 4 * (a / 4) + 3 by omega, pow_add, pow_mul, hI4, one_pow, one_mul, hI3]

theorem ahat_half {H : ℕ} {A : Finset ℕ} (hH : 1 ≤ H) (hA : ∀ a ∈ A, a % 2 = 1) :
    Ahat H A (2 ^ (H - 1)) = -(A.card : ℂ) := by
  unfold Ahat
  rw [Finset.sum_congr rfl (fun a ha => term_half hH (hA a ha)), Finset.sum_const,
    nsmul_eq_mul]
  ring

theorem ahat_quarter {H : ℕ} {A : Finset ℕ} (hH : 2 ≤ H) (hA : ∀ a ∈ A, a % 4 = 3) :
    Ahat H A (2 ^ (H - 2)) = -Complex.I * (A.card : ℂ) := by
  unfold Ahat
  rw [Finset.sum_congr rfl (fun a ha => term_quarter hH (hA a ha)), Finset.sum_const,
    nsmul_eq_mul]
  ring

theorem norm_ahat_half {H : ℕ} {A : Finset ℕ} (hH : 1 ≤ H) (hA : ∀ a ∈ A, a % 2 = 1) :
    ‖Ahat H A (2 ^ (H - 1))‖ = A.card := by
  rw [ahat_half hH hA, norm_neg]
  simp

theorem norm_ahat_quarter {H : ℕ} {A : Finset ℕ} (hH : 2 ≤ H) (hA : ∀ a ∈ A, a % 4 = 3) :
    ‖Ahat H A (2 ^ (H - 2))‖ = A.card := by
  rw [ahat_quarter hH hA]
  simp

theorem ahat_quarter_shift {H : ℕ} {A : Finset ℕ} (hH : 2 ≤ H) (hA : ∀ a ∈ A, a % 4 = 3)
    (u : ℕ) : Ahat H A (u + 2 ^ (H - 2)) = -Complex.I * Ahat H A u := by
  unfold Ahat
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  have hsplit : 2 * Real.pi * Complex.I * a * ((u + 2 ^ (H - 2) : ℕ) : ℂ) / 2 ^ H =
      2 * Real.pi * Complex.I * a * (u : ℂ) / 2 ^ H +
        2 * Real.pi * Complex.I * a * ((2 ^ (H - 2) : ℕ) : ℂ) / 2 ^ H := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, term_quarter hH (hA a ha)]
  ring

theorem norm_ahat_quarter_shift {H : ℕ} {A : Finset ℕ} (hH : 2 ≤ H)
    (hA : ∀ a ∈ A, a % 4 = 3) (u : ℕ) :
    ‖Ahat H A (u + 2 ^ (H - 2))‖ = ‖Ahat H A u‖ := by
  rw [ahat_quarter_shift hH hA]
  simp

theorem survivors_mod_four {H : ℕ} (hH : 2 ≤ H) :
    ∀ a ∈ SurvivorModFour.A H, a % 4 = 3 :=
  fun _ ha => SurvivorModFour.mem_A_mod_four hH ha

theorem survivors_norm_half {H : ℕ} (hH : 2 ≤ H) :
    ‖Ahat H (SurvivorModFour.A H) (2 ^ (H - 1))‖ = SurvivorModFour.W H :=
  norm_ahat_half (by omega) (fun a ha => by have := survivors_mod_four hH a ha; omega)

theorem survivors_norm_quarter {H : ℕ} (hH : 2 ≤ H) :
    ‖Ahat H (SurvivorModFour.A H) (2 ^ (H - 2))‖ = SurvivorModFour.W H :=
  norm_ahat_quarter hH (survivors_mod_four hH)

theorem survivors_quarter_shift {H : ℕ} (hH : 2 ≤ H) (u : ℕ) :
    ‖Ahat H (SurvivorModFour.A H) (u + 2 ^ (H - 2))‖ = ‖Ahat H (SurvivorModFour.A H) u‖ :=
  norm_ahat_quarter_shift hH (survivors_mod_four hH) u

end CollatzConjecture.SurvivorCharacterSums
