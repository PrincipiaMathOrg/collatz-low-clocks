import Collatz.Community.Ledger.SignedMinusOneClearance

/-! # The alpha-prime assembly for the signed -1 clearance

Uniform floors from the landed phase tables `fractional_L` and `fractional_L'`
(`SignedMinusOneClearance`): every admissible `L` phase has `2^a (2/3)^p >= 32/81`, so the signed
slope factor `(27/8) 2^a (2/3)^p` is at least `4/3 > 9/8`; every `L'` phase gives at least `27/8`. -/

namespace SignedClearance

/-- Uniform phase floor for the `L` test: every phase minimum is at least `32/81`, so
`2^a (2/3)^p ≥ 32/81` whenever the `fractional_L` hypotheses hold. -/
theorem phase_floor (r : Fin 11) (a p : ℕ) (ha : (2 : ℤ) ^ a < Ls.getD r 0)
    (hp : (3 : ℤ) ^ p ∣ 2 ^ δs.getD r 0 - Ls.getD r 0 * 2 ^ a) :
    32 * 3 ^ p ≤ 81 * 2 ^ a * 2 ^ p := by
  have h := fractional_L r a p ha hp
  have hm : ∀ r : Fin 11, 32 * (mins.getD r (0,0)).2 ≤ 81 * (mins.getD r (0,0)).1 := by decide
  have m2pos : ∀ r : Fin 11, 0 < (mins.getD r (0,0)).2 := by decide
  have hr := hm r
  generalize (mins.getD r (0,0)).1 = m1 at h hr
  have hpos := m2pos r
  generalize (mins.getD r (0,0)).2 = m2 at h hr hpos
  apply Nat.le_of_mul_le_mul_right (c := m2) _ hpos
  calc 32 * 3 ^ p * m2 = (32 * m2) * 3 ^ p := by ring
    _ ≤ (81 * m1) * 3 ^ p := Nat.mul_le_mul_right _ hr
    _ = 81 * (m1 * 3 ^ p) := by ring
    _ ≤ 81 * (m2 * 2 ^ a * 2 ^ p) := Nat.mul_le_mul_left _ h
    _ = 81 * 2 ^ a * 2 ^ p * m2 := by ring

/-- The α′ assembly: with the `27/8` prefactor of the signed slope, every admissible `L` phase
gives slope factor `(27/8)·2^a(2/3)^p ≥ 4/3 > 9/8`. -/
theorem alpha_floor (r : Fin 11) (a p : ℕ) (ha : (2 : ℤ) ^ a < Ls.getD r 0)
    (hp : (3 : ℤ) ^ p ∣ 2 ^ δs.getD r 0 - Ls.getD r 0 * 2 ^ a) :
    (9 : ℚ) / 8 < 27 / 8 * (2 ^ a * 2 ^ p / 3 ^ p) := by
  have h := phase_floor r a p ha hp
  have h' : (32 : ℚ) * 3 ^ p ≤ 81 * 2 ^ a * 2 ^ p := by exact_mod_cast h
  have h3 : (0 : ℚ) < 3 ^ p := by positivity
  rw [mul_div_assoc', lt_div_iff₀ h3]
  nlinarith

/-- The `L'` phases: `2^a (2/3)^p ≥ 1`, hence slope factor `≥ 27/8`. -/
theorem alpha_floor' (r : Fin 11) (a p : ℕ) (ha : (2 : ℤ) ^ a < Ls'.getD r 0)
    (hp : (3 : ℤ) ^ p ∣ 2 ^ (δs.getD r 0 + 1) - Ls'.getD r 0 * 2 ^ a) :
    (27 : ℚ) / 8 ≤ 27 / 8 * (2 ^ a * 2 ^ p / 3 ^ p) := by
  have h := fractional_L' r a p ha hp
  have h' : (3 : ℚ) ^ p ≤ 2 ^ a * 2 ^ p := by exact_mod_cast h
  have h3 : (0 : ℚ) < 3 ^ p := by positivity
  have : (1 : ℚ) ≤ 2 ^ a * 2 ^ p / 3 ^ p := by rw [le_div_iff₀ h3]; linarith
  nlinarith

#print axioms phase_floor
#print axioms alpha_floor
#print axioms alpha_floor'

end SignedClearance
