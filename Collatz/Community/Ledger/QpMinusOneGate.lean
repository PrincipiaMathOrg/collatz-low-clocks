import Mathlib

/-!
# The `q = p - 1` gate on the exact family `E`

Abstract core of lean-ee5942aaaf06.  For `v` in `E` one has
`v₂(v+1) = 4` and `v+1` a 3-adic unit.  An affine map
`φ(v) = p·v + (p-1)` satisfies `φ(v)+1 = p·(v+1)`, so if
`p = 3^Δ · 2^h` (integer exponents, allowing descent types `p < 1`)
and `φ(v)` again lies in `E`, comparing 2-adic and 3-adic valuations
forces `h = 0`, `Δ = 0`, hence `p = 1`.  Every descent type `p < 1`
therefore has exact subproportion zero.  The dyadic half needs only a
common 2-adic valuation of `v+1` and `w+1` (the `H > 4` form).

The `E`-membership properties are explicit hypotheses; no census or
residue data is assumed.
-/

namespace QpMinusOneGate

/-- The affine identity behind the gate: `φ(v) + 1 = p·(v+1)`. -/
theorem phi_add_one (p v : ℚ) : p * v + (p - 1) + 1 = p * (v + 1) := by ring

/-- `padicValRat` of an integer power. -/
theorem padicValRat_zpow {p : ℕ} [Fact (Nat.Prime p)] (q : ℚ) (k : ℤ) :
    padicValRat p (q ^ k) = k * padicValRat p q := by
  rcases k with n | n
  · simp [padicValRat.pow]
  · rw [zpow_negSucc, padicValRat.inv, padicValRat.pow]
    simp only [Int.negSucc_eq]
    push_cast
    ring

/-- Valuation of `3^Δ · 2^h · (v+1)` at `2`: only `h` and `v+1` contribute. -/
theorem val_two_slope_mul (Δ h : ℤ) (v : ℕ) :
    padicValRat 2 ((3 : ℚ) ^ Δ * (2 : ℚ) ^ h * (v + 1 : ℕ))
      = h + multiplicity 2 (v + 1) := by
  have h3 : padicValRat 2 (3 : ℚ) = 0 := by
    rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_cast, padicValRat.of_nat]
    simp [multiplicity_eq_zero_of_not_dvd]
  have h2 : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by norm_num)
  rw [padicValRat.mul (by positivity) (by positivity),
    padicValRat.mul (by positivity) (by positivity),
    padicValRat_zpow, padicValRat_zpow, h3, h2,
    show ((v + 1 : ℕ) : ℚ) = ((v + 1 : ℕ) : ℚ) from rfl, padicValRat.of_nat]
  push_cast
  ring

/-- Valuation of `3^Δ · 2^h · (v+1)` at `3`: only `Δ` and `v+1` contribute. -/
theorem val_three_slope_mul (Δ h : ℤ) (v : ℕ) :
    padicValRat 3 ((3 : ℚ) ^ Δ * (2 : ℚ) ^ h * (v + 1 : ℕ))
      = Δ + multiplicity 3 (v + 1) := by
  have h2 : padicValRat 3 (2 : ℚ) = 0 := by
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_cast, padicValRat.of_nat]
    simp [multiplicity_eq_zero_of_not_dvd]
  have h3 : padicValRat 3 (3 : ℚ) = 1 := padicValRat.self (by norm_num)
  rw [padicValRat.mul (by positivity) (by positivity),
    padicValRat.mul (by positivity) (by positivity),
    padicValRat_zpow, padicValRat_zpow, h2, h3, padicValRat.of_nat]
  push_cast
  ring

/-- Dyadic half (`H > 4` form): a common 2-adic valuation of `v+1`
and `w+1` forces the dyadic exponent `h = 0`. -/
theorem h_eq_zero_of_common_val_two {v w : ℕ} {Δ h : ℤ} {a : ℕ}
    (heq : (w + 1 : ℕ) = (3 : ℚ) ^ Δ * (2 : ℚ) ^ h * (v + 1 : ℕ))
    (hv : multiplicity 2 (v + 1) = a) (hw : multiplicity 2 (w + 1) = a) :
    h = 0 := by
  have := congrArg (padicValRat 2) heq
  rw [padicValRat.of_nat, hw, val_two_slope_mul, hv] at this
  have hcast : (a : ℤ) = h + a := by exact_mod_cast this
  omega

/-- Main gate theorem: `v, w` with the `E` valuation properties and
`w + 1 = 3^Δ · 2^h · (v + 1)` force `h = 0`, `Δ = 0`, slope `= 1`. -/
theorem gate_forces_one {v w : ℕ} {Δ h : ℤ}
    (heq : (w + 1 : ℕ) = (3 : ℚ) ^ Δ * (2 : ℚ) ^ h * (v + 1 : ℕ))
    (hv2 : multiplicity 2 (v + 1) = 4) (hw2 : multiplicity 2 (w + 1) = 4)
    (hv3 : ¬ 3 ∣ v + 1) (hw3 : ¬ 3 ∣ w + 1) :
    h = 0 ∧ Δ = 0 ∧ (3 : ℚ) ^ Δ * (2 : ℚ) ^ h = 1 := by
  have hh : h = 0 := h_eq_zero_of_common_val_two heq hv2 hw2
  have hΔ : Δ = 0 := by
    have hval := congrArg (padicValRat 3) heq
    rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hw3,
      val_three_slope_mul, multiplicity_eq_zero_of_not_dvd hv3] at hval
    simpa using hval.symm
  exact ⟨hh, hΔ, by rw [hh, hΔ]; norm_num⟩

/-- No descent type: under the gate hypotheses the slope cannot be
`< 1`, so every `p < 1` piece has exact subproportion zero. -/
theorem no_descent_slope {v w : ℕ} {Δ h : ℤ}
    (heq : (w + 1 : ℕ) = (3 : ℚ) ^ Δ * (2 : ℚ) ^ h * (v + 1 : ℕ))
    (hv2 : multiplicity 2 (v + 1) = 4) (hw2 : multiplicity 2 (w + 1) = 4)
    (hv3 : ¬ 3 ∣ v + 1) (hw3 : ¬ 3 ∣ w + 1) :
    ¬ (3 : ℚ) ^ Δ * (2 : ℚ) ^ h < 1 := by
  rw [(gate_forces_one heq hv2 hw2 hv3 hw3).2.2]
  norm_num

end QpMinusOneGate
