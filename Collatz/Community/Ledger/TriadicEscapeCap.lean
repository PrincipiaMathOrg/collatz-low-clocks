import Mathlib

namespace CollatzConjecture.TriadicEscapeCap

/-- Triadic proportion at depth `k`: exactly `3 ^ (-k)` as a real. -/
noncomputable def triadicProportion (k : ℕ) : ℝ := 1 / 3 ^ k

/-- For `k ≥ 6` the triadic proportion is at most `1 / 729`. -/
theorem proportion_le_of_ge_six {k : ℕ} (hk : 6 ≤ k) :
    triadicProportion k ≤ 1 / 729 := by
  unfold triadicProportion
  have hpow : (3 : ℝ) ^ 6 ≤ 3 ^ k :=
    pow_le_pow_right₀ (by norm_num) hk
  have hpos : (0 : ℝ) < 3 ^ k := by positivity
  rw [div_le_div_iff₀ hpos (by norm_num)]
  norm_num at hpow ⊢
  linarith

/-- Whole-piece cover is impossible: proportion `1` cannot equal `3⁻ᵏ`
for `k ≥ 6` (indeed it is `≤ 1/729`). -/
theorem whole_piece_impossible {k : ℕ} (hk : 6 ≤ k)
    (hwhole : triadicProportion k = 1) : False := by
  have h := proportion_le_of_ge_six hk
  rw [hwhole] at h
  norm_num at h

/-- The `η, η' < 1` enumeration component, stated as an explicit
hypothesis (decidable finite check in the source computation):
no feasible type with `k ≤ 49`, and `k = 50` is the first feasible
depth. Under it, every feasible depth has proportion `≤ 3⁻⁵⁰`. -/
theorem eta_cap {Feasible : ℕ → Prop}
    (henum : ∀ k, Feasible k → 50 ≤ k)
    {k : ℕ} (hk : Feasible k) :
    triadicProportion k ≤ 1 / 3 ^ 50 := by
  unfold triadicProportion
  have hpow : (3 : ℝ) ^ 50 ≤ 3 ^ k :=
    pow_le_pow_right₀ (by norm_num) (henum k hk)
  have hpos : (0 : ℝ) < 3 ^ k := by positivity
  rw [div_le_div_iff₀ hpos (by positivity)]
  simp only [one_mul]
  exact hpow

/-- First feasible depth is exactly the cap value. -/
theorem first_feasible_proportion :
    triadicProportion 50 = 1 / 3 ^ 50 := rfl

/-- Congruence uniqueness at `H = 32`: two lifts satisfying the
triadic gate congruence `m ≡ A * (1 + 4 * 3^30) (mod 3^32)` agree
modulo `3^32`; the gate is a single residue class. -/
theorem gate_single_class {A m₁ m₂ : ℤ}
    (h₁ : m₁ ≡ A * (1 + 4 * 3 ^ 30) [ZMOD 3 ^ 32])
    (h₂ : m₂ ≡ A * (1 + 4 * 3 ^ 30) [ZMOD 3 ^ 32]) :
    m₁ ≡ m₂ [ZMOD 3 ^ 32] :=
  h₁.trans h₂.symm

/-- Denominator bound in the `h < 0` branch, exact form:
`3^51 > 2.12 * 10^24`, so any `D ≥ 3^51` exceeds `2.12e24`. -/
theorem denominator_gt {D : ℕ} (hD : 3 ^ 51 ≤ D) :
    2120000000000000000000000 < D := by
  have h : 2120000000000000000000000 < 3 ^ 51 := by norm_num
  omega

/-- Proportion form of the denominator bound: `1 / D < 4.8e-25`
whenever `D ≥ 3^51` (exact rational comparison). -/
theorem inv_denominator_lt {D : ℕ} (hD : 3 ^ 51 ≤ D) :
    (1 : ℝ) / D < 48 / 10 ^ 26 := by
  have hDpos : (0 : ℝ) < D := by
    have : 0 < D := lt_of_lt_of_le (by positivity) hD
    exact_mod_cast this
  rw [div_lt_div_iff₀ hDpos (by positivity)]
  have h : (10 : ℝ) ^ 26 < 48 * 3 ^ 51 := by norm_num
  have hD' : (3 : ℝ) ^ 51 ≤ D := by exact_mod_cast hD
  nlinarith

end CollatzConjecture.TriadicEscapeCap
