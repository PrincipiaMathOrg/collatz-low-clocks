import Mathlib

/-!
# Two-numerator gcd and reduced-denominator separation

The finite arithmetic consequence of a bounded residue-preserving perturbation
in cycle-gram-saturation.md (G14). No word construction or asymptotic input.
-/

namespace CollatzConjecture.PerturbationDenominators

/-- A common cancelled factor divides the small part of a coprime perturbation. -/
theorem common_gcd_dvd {D N₁ N₂ M K : ℕ}
    (hN : N₁ = N₂ + M * K) (hDM : Nat.Coprime D M) :
    Nat.gcd (Nat.gcd D N₁) (Nat.gcd D N₂) ∣ K := by
  let g := Nat.gcd (Nat.gcd D N₁) (Nat.gcd D N₂)
  have hgD : g ∣ D :=
    (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left D N₁)
  have hgN₁ : g ∣ N₁ :=
    (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right D N₁)
  have hgN₂ : g ∣ N₂ :=
    (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right D N₂)
  have hgMK : g ∣ M * K := by
    have h := Nat.dvd_sub hgN₁ hgN₂
    simpa [hN] using h
  exact (hDM.of_dvd_left hgD).dvd_of_dvd_mul_left hgMK

/-- The gcd/lcm identity bounds the product of the cancelled factors. -/
theorem gcd_product_le {D N₁ N₂ M K C : ℕ} (hD : 0 < D)
    (hN : N₁ = N₂ + M * K) (hDM : Nat.Coprime D M)
    (hK : 0 < K) (hKC : K ≤ C) :
    Nat.gcd D N₁ * Nat.gcd D N₂ ≤ C * D := by
  have hg : Nat.gcd (Nat.gcd D N₁) (Nat.gcd D N₂) ≤ C :=
    (Nat.le_of_dvd hK (common_gcd_dvd hN hDM)).trans hKC
  have hl : Nat.lcm (Nat.gcd D N₁) (Nat.gcd D N₂) ≤ D :=
    Nat.le_of_dvd hD (Nat.lcm_dvd (Nat.gcd_dvd_left D N₁) (Nat.gcd_dvd_left D N₂))
  calc
    Nat.gcd D N₁ * Nat.gcd D N₂ =
        Nat.gcd (Nat.gcd D N₁) (Nat.gcd D N₂) *
          Nat.lcm (Nat.gcd D N₁) (Nat.gcd D N₂) :=
      (Nat.gcd_mul_lcm _ _).symm
    _ ≤ C * D := Nat.mul_le_mul hg hl

/-- Exact divisor quotients turn a cancellation-product bound into a
denominator-product lower bound. -/
theorem quotient_product_bound {D g₁ g₂ C : ℕ} (hD : 0 < D)
    (hg₁ : g₁ ∣ D) (hg₂ : g₂ ∣ D) (hprod : g₁ * g₂ ≤ C * D) :
    D ≤ C * (D / g₁) * (D / g₂) := by
  have h₁ : g₁ * (D / g₁) = D := Nat.mul_div_cancel' hg₁
  have h₂ : g₂ * (D / g₂) = D := Nat.mul_div_cancel' hg₂
  have heq : (g₁ * g₂) * ((D / g₁) * (D / g₂)) = D * D := by
    calc
      _ = (g₁ * (D / g₁)) * (g₂ * (D / g₂)) := by ring
      _ = D * D := by rw [h₁, h₂]
  have h := Nat.mul_le_mul_right ((D / g₁) * (D / g₂)) hprod
  rw [heq] at h
  have h' : D * D ≤ D * (C * (D / g₁) * (D / g₂)) := by
    nlinarith only [h]
  exact Nat.le_of_mul_le_mul_left h' hD

/-- At least one exact divisor quotient meets the square lower bound. -/
theorem quotient_square_bound {D g₁ g₂ C : ℕ} (hD : 0 < D)
    (hg₁ : g₁ ∣ D) (hg₂ : g₂ ∣ D) (hprod : g₁ * g₂ ≤ C * D) :
    D ≤ C * (D / g₁) ^ 2 ∨ D ≤ C * (D / g₂) ^ 2 := by
  have hb := quotient_product_bound hD hg₁ hg₂ hprod
  by_cases h : D / g₁ ≤ D / g₂
  · right
    calc
      D ≤ C * (D / g₁) * (D / g₂) := hb
      _ ≤ C * (D / g₂) * (D / g₂) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C h)
      _ = C * (D / g₂) ^ 2 := by ring
  · left
    have h' : D / g₂ ≤ D / g₁ := by omega
    calc
      D ≤ C * (D / g₁) * (D / g₂) := hb
      _ ≤ C * (D / g₁) * (D / g₁) := Nat.mul_le_mul_left _ h'
      _ = C * (D / g₁) ^ 2 := by ring

/-- The quotient used above is the actual reduced rational denominator. -/
theorem fraction_den_eq (D N : ℕ) (hD : 0 < D) :
    ((N : ℚ) / (D : ℚ)).den = D / Nat.gcd D N := by
  change (((N : ℤ) : ℚ) / ((D : ℤ) : ℚ)).den = _
  rw [Rat.intCast_div_eq_divInt, Rat.den_divInt]
  simp [Nat.ne_of_gt hD, Int.gcd]

/-- The product lower bound also holds for the actual reduced denominators. -/
theorem fraction_den_product_bound {D N₁ N₂ M K C : ℕ} (hD : 0 < D)
    (hN : N₁ = N₂ + M * K) (hDM : Nat.Coprime D M)
    (hK : 0 < K) (hKC : K ≤ C) :
    D ≤ C * ((N₁ : ℚ) / (D : ℚ)).den *
      ((N₂ : ℚ) / (D : ℚ)).den := by
  rw [fraction_den_eq D N₁ hD, fraction_den_eq D N₂ hD]
  exact quotient_product_bound hD (Nat.gcd_dvd_left D N₁) (Nat.gcd_dvd_left D N₂)
    (gcd_product_le hD hN hDM hK hKC)

/-- Coprime bounded perturbations separate the actual fraction denominators. -/
theorem fraction_den_square_bound {D N₁ N₂ M K C : ℕ} (hD : 0 < D)
    (hN : N₁ = N₂ + M * K) (hDM : Nat.Coprime D M)
    (hK : 0 < K) (hKC : K ≤ C) :
    D ≤ C * ((N₁ : ℚ) / (D : ℚ)).den ^ 2 ∨
      D ≤ C * ((N₂ : ℚ) / (D : ℚ)).den ^ 2 := by
  rw [fraction_den_eq D N₁ hD, fraction_den_eq D N₂ hD]
  exact quotient_square_bound hD (Nat.gcd_dvd_left D N₁) (Nat.gcd_dvd_left D N₂)
    (gcd_product_le hD hN hDM hK hKC)

/-- The exact natural square bound implies the source's real square-root bound. -/
theorem sqrt_le_of_square_bound {D C b : ℕ} (hC : 0 < C)
    (h : D ≤ C * b ^ 2) :
    Real.sqrt ((D : ℝ) / (C : ℝ)) ≤ (b : ℝ) := by
  have hCr : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hR : (D : ℝ) ≤ (C : ℝ) * (b : ℝ) ^ 2 := by exact_mod_cast h
  have hf : (D : ℝ) / (C : ℝ) ≤ (b : ℝ) ^ 2 :=
    (div_le_iff₀ hCr).mpr (by simpa [mul_comm] using hR)
  calc
    Real.sqrt ((D : ℝ) / (C : ℝ)) ≤ Real.sqrt ((b : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt hf
    _ = (b : ℝ) := Real.sqrt_sq (Nat.cast_nonneg b)

/-- One actual reduced denominator is at least sqrt(D/C). -/
theorem fraction_den_sqrt_bound {D N₁ N₂ M K C : ℕ} (hD : 0 < D)
    (hN : N₁ = N₂ + M * K) (hDM : Nat.Coprime D M)
    (hK : 0 < K) (hKC : K ≤ C) :
    Real.sqrt ((D : ℝ) / (C : ℝ)) ≤ (((N₁ : ℚ) / (D : ℚ)).den : ℝ) ∨
      Real.sqrt ((D : ℝ) / (C : ℝ)) ≤ (((N₂ : ℚ) / (D : ℚ)).den : ℝ) := by
  have hC : 0 < C := lt_of_lt_of_le hK hKC
  rcases fraction_den_square_bound hD hN hDM hK hKC with h | h
  · exact Or.inl (sqrt_le_of_square_bound hC h)
  · exact Or.inr (sqrt_le_of_square_bound hC h)

/-- The ternary factor in the cycle construction is coprime to D at every power. -/
theorem ternary_gcd_product_bound {D N₁ N₂ t K C : ℕ} (hD : 0 < D)
    (hN : N₁ = N₂ + 3 ^ t * K) (hD3 : Nat.Coprime D 3)
    (hK : 0 < K) (hKC : K ≤ C) :
    Nat.gcd D N₁ * Nat.gcd D N₂ ≤ C * D :=
  gcd_product_le hD hN (hD3.pow_right t) hK hKC

/-- The original natural-subtraction hypothesis forces the needed ordering. -/
theorem perturbation_eq_of_sub_eq {N₁ N₂ t K : ℕ}
    (hN : N₁ - N₂ = 3 ^ t * K) (hK : 0 < K) :
    N₁ = N₂ + 3 ^ t * K := by
  have hp : 0 < 3 ^ t * K := Nat.mul_pos (by positivity) hK
  omega

/-- Exact square-denominator separation with the source's subtraction input. -/
theorem ternary_fraction_den_square_bound {D N₁ N₂ t K C : ℕ} (hD : 0 < D)
    (hN : N₁ - N₂ = 3 ^ t * K) (hD3 : Nat.Coprime D 3)
    (hK : 0 < K) (hKC : K ≤ C) :
    D ≤ C * ((N₁ : ℚ) / (D : ℚ)).den ^ 2 ∨
      D ≤ C * ((N₂ : ℚ) / (D : ℚ)).den ^ 2 :=
  fraction_den_square_bound hD (perturbation_eq_of_sub_eq hN hK)
    (hD3.pow_right t) hK hKC

/-- The quantitative G14 denominator-separation conclusion for actual fractions. -/
theorem ternary_fraction_den_sqrt_bound {D N₁ N₂ t K C : ℕ} (hD : 0 < D)
    (hN : N₁ - N₂ = 3 ^ t * K) (hD3 : Nat.Coprime D 3)
    (hK : 0 < K) (hKC : K ≤ C) :
    Real.sqrt ((D : ℝ) / (C : ℝ)) ≤ (((N₁ : ℚ) / (D : ℚ)).den : ℝ) ∨
      Real.sqrt ((D : ℝ) / (C : ℝ)) ≤ (((N₂ : ℚ) / (D : ℚ)).den : ℝ) :=
  fraction_den_sqrt_bound hD (perturbation_eq_of_sub_eq hN hK)
    (hD3.pow_right t) hK hKC

end CollatzConjecture.PerturbationDenominators
