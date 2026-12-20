import Mathlib.Tactic

namespace CollatzConjecture.SUnitGap

/-- S-unit equality is trivial: `2^a = 3^b` only for `a = b = 0`. -/
theorem pow2_eq_pow3 {a b : ℕ} (h : 2 ^ a = 3 ^ b) : a = 0 ∧ b = 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp at h
    constructor
    · rfl
    · by_contra hb
      have : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
      rw [← h] at this
      norm_num at this
  · exfalso
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    rw [h] at h2
    have hodd : Odd (3 ^ b) := Odd.pow (by norm_num)
    obtain ⟨k, hk⟩ := h2
    obtain ⟨m, hm⟩ := hodd
    omega

/-- Gap bound: distinct S-units differ by at least 1. -/
theorem sunit_gap {a b : ℕ} (h : ¬ (a = 0 ∧ b = 0)) :
    1 ≤ |(2 : ℤ) ^ a - 3 ^ b| := by
  have hne : (2 : ℤ) ^ a ≠ 3 ^ b := by
    intro heq
    apply h
    apply pow2_eq_pow3
    exact_mod_cast heq
  have : (2 : ℤ) ^ a - 3 ^ b ≠ 0 := sub_ne_zero.mpr hne
  exact Int.one_le_abs this

/-- Relative gap: for `b ≥ 1`, `|2^a - 3^b| / 3^b ≥ 1 / 3^b`, so a
    Gamma-type approximation `|2^a/3^b - 1| < 1/3^b` forces the
    trivial solution.  Finite obligation form: checking a bound
    below this threshold at each level is a finite check. -/
theorem gamma_forces_trivial {a b : ℕ} {ε : ℚ}
    (hε : ε < 1 / 3 ^ b)
    (happrox : |(2 : ℚ) ^ a / 3 ^ b - 1| ≤ ε) :
    a = 0 ∧ b = 0 := by
  by_contra h
  have hgap := sunit_gap h
  have hpos : (0 : ℚ) < 3 ^ b := by positivity
  have hrewrite : (2 : ℚ) ^ a / 3 ^ b - 1
      = ((2 : ℚ) ^ a - 3 ^ b) / 3 ^ b := by field_simp
  rw [hrewrite, abs_div] at happrox
  have habs : |(3 : ℚ) ^ b| = 3 ^ b := abs_of_pos hpos
  rw [habs] at happrox
  have hgapQ : (1 : ℚ) ≤ |(2 : ℚ) ^ a - 3 ^ b| := by
    have hcast : ((|(2 : ℤ) ^ a - 3 ^ b| : ℤ) : ℚ)
        = |(2 : ℚ) ^ a - 3 ^ b| := by
      simp only [Int.cast_abs, Int.cast_pow, Int.cast_ofNat, Int.cast_sub]
    rw [← hcast]
    exact_mod_cast hgap
  have : 1 / 3 ^ b ≤ |(2 : ℚ) ^ a - 3 ^ b| / 3 ^ b := by
    gcongr
  linarith

end CollatzConjecture.SUnitGap
