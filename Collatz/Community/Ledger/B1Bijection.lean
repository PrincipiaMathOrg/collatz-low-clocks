import Mathlib

namespace B1Bijection

/-- The successor of `b1 = 2^g * b0 - 1` (with `b0` odd, `g ≥ 1`) is
exactly `2^g * b0`: no truncation occurs since `2^g * b0 ≥ 2`. -/
theorem b1_add_one {b0 b1 g : ℕ} (hb0 : Odd b0) (hg : 1 ≤ g)
    (hb1 : b1 = 2 ^ g * b0 - 1) : b1 + 1 = 2 ^ g * b0 := by
  obtain ⟨k, hk⟩ := hb0
  have hpow : 2 ≤ 2 ^ g := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  have hpos : 2 ≤ 2 ^ g * b0 := by
    calc 2 ≤ 2 ^ g := hpow
      _ = 2 ^ g * 1 := by ring
      _ ≤ 2 ^ g * b0 := Nat.mul_le_mul_left _ (by omega)
  omega

/-- Helper: the 2-adic exponent of `2^g * b0` with `b0` odd is `g`. -/
theorem factorization_pow_mul_odd {g b0 : ℕ} (hb0 : Odd b0) :
    (2 ^ g * b0).factorization 2 = g := by
  obtain ⟨k, hk⟩ := hb0
  have hb0_ne : b0 ≠ 0 := by omega
  have hnot : ¬ 2 ∣ b0 := by omega
  have hodd0 : b0.factorization 2 = 0 := by
    by_contra h
    have hge : 1 ≤ b0.factorization 2 := Nat.pos_of_ne_zero h
    have hdvd : 2 ^ 1 ∣ b0 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hb0_ne).mpr hge
    simp only [pow_one] at hdvd
    exact hnot hdvd
  rw [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hb0_ne,
    Finsupp.add_apply,
    Nat.Prime.factorization_pow (by norm_num : Nat.Prime 2), hodd0]
  simp

/-- Core valuation identity: `v₂(b1 + 1) = g`, where `v₂` is
`Nat.factorization (·) 2`. -/
theorem factorization_eq {b0 b1 g : ℕ} (hb0 : Odd b0) (hg : 1 ≤ g)
    (hb1 : b1 = 2 ^ g * b0 - 1) : (b1 + 1).factorization 2 = g := by
  rw [b1_add_one hb0 hg hb1]
  exact factorization_pow_mul_odd hb0

/-- The odd part is recovered by division: `(b1 + 1) / 2^g = b0`. -/
theorem div_eq {b0 b1 g : ℕ} (hb0 : Odd b0) (hg : 1 ≤ g)
    (hb1 : b1 = 2 ^ g * b0 - 1) : (b1 + 1) / 2 ^ g = b0 := by
  rw [b1_add_one hb0 hg hb1]
  exact Nat.mul_div_cancel_left b0 (pow_pos (by norm_num) g)

/-- Uniqueness of the dictionary: the pair `(g, b0)` is determined by
`b1` alone (through `v₂(b1+1)` and `(b1+1)/2^g`). -/
theorem pair_unique {b0 b0' b1 g g' : ℕ}
    (hb0 : Odd b0) (hb0' : Odd b0') (hg : 1 ≤ g) (hg' : 1 ≤ g')
    (hb1 : b1 = 2 ^ g * b0 - 1) (hb1' : b1 = 2 ^ g' * b0' - 1) :
    g = g' ∧ b0 = b0' := by
  have hgg : g = g' := by
    rw [← factorization_eq hb0 hg hb1, ← factorization_eq hb0' hg' hb1']
  refine ⟨hgg, ?_⟩
  rw [← div_eq hb0 hg hb1, ← div_eq hb0' hg' hb1', hgg]

/-- `g = 6` iff `b1 ≡ 63 (mod 128)`, stated as `b1 % 128 = 63`. -/
theorem g_eq_six_iff {b0 b1 g : ℕ} (hb0 : Odd b0) (hg : 1 ≤ g)
    (hb1 : b1 = 2 ^ g * b0 - 1) : g = 6 ↔ b1 % 128 = 63 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := hb0
    subst h
    have : b1 = 128 * k + 63 := by
      rw [hb1, hk]
      have h64 : (2 : ℕ) ^ 6 = 64 := by norm_num
      rw [h64]
      omega
    rw [this]
    omega
  · intro h
    have hpadic : (b1 + 1).factorization 2 = 6 := by
      have hdecomp : b1 + 1 = 2 ^ 6 * (2 * (b1 / 128) + 1) := by
        have h128 : (2 : ℕ) ^ 6 = 64 := by norm_num
        rw [h128]
        omega
      have hodd : Odd (2 * (b1 / 128) + 1) := ⟨b1 / 128, rfl⟩
      rw [hdecomp]
      exact factorization_pow_mul_odd hodd
    rw [← factorization_eq hb0 hg hb1, hpadic]

/-- Witness: `b1 = 191` iff `(g, b0) = (6, 3)`. -/
theorem b1_eq_191_iff {b0 b1 g : ℕ} (hb0 : Odd b0) (hg : 1 ≤ g)
    (hb1 : b1 = 2 ^ g * b0 - 1) : b1 = 191 ↔ g = 6 ∧ b0 = 3 := by
  constructor
  · intro h
    have hpadic : (b1 + 1).factorization 2 = 6 := by
      have hdecomp : b1 + 1 = 2 ^ 6 * 3 := by rw [h]; norm_num
      rw [hdecomp]
      exact factorization_pow_mul_odd ⟨1, rfl⟩
    have hgg : g = 6 := by rw [← factorization_eq hb0 hg hb1, hpadic]
    refine ⟨hgg, ?_⟩
    have hdiv := div_eq hb0 hg hb1
    rw [h, hgg] at hdiv
    norm_num at hdiv
    exact hdiv.symm
  · rintro ⟨rfl, rfl⟩
    rw [hb1]
    norm_num

/-- Witness: `b1 = 4483` iff `(g, b0) = (2, 1121)`. -/
theorem b1_eq_4483_iff {b0 b1 g : ℕ} (hb0 : Odd b0) (hg : 1 ≤ g)
    (hb1 : b1 = 2 ^ g * b0 - 1) : b1 = 4483 ↔ g = 2 ∧ b0 = 1121 := by
  constructor
  · intro h
    have hpadic : (b1 + 1).factorization 2 = 2 := by
      have hdecomp : b1 + 1 = 2 ^ 2 * 1121 := by rw [h]; norm_num
      rw [hdecomp]
      exact factorization_pow_mul_odd ⟨560, rfl⟩
    have hgg : g = 2 := by rw [← factorization_eq hb0 hg hb1, hpadic]
    refine ⟨hgg, ?_⟩
    have hdiv := div_eq hb0 hg hb1
    rw [h, hgg] at hdiv
    norm_num at hdiv
    exact hdiv.symm
  · rintro ⟨rfl, rfl⟩
    rw [hb1]
    norm_num

/-- Witness: `b1 = 4481` iff `(g, b0) = (1, 2241)`. -/
theorem b1_eq_4481_iff {b0 b1 g : ℕ} (hb0 : Odd b0) (hg : 1 ≤ g)
    (hb1 : b1 = 2 ^ g * b0 - 1) : b1 = 4481 ↔ g = 1 ∧ b0 = 2241 := by
  constructor
  · intro h
    have hpadic : (b1 + 1).factorization 2 = 1 := by
      have hdecomp : b1 + 1 = 2 ^ 1 * 2241 := by rw [h]; norm_num
      rw [hdecomp]
      exact factorization_pow_mul_odd ⟨1120, rfl⟩
    have hgg : g = 1 := by rw [← factorization_eq hb0 hg hb1, hpadic]
    refine ⟨hgg, ?_⟩
    have hdiv := div_eq hb0 hg hb1
    rw [h, hgg] at hdiv
    norm_num at hdiv
    exact hdiv.symm
  · rintro ⟨rfl, rfl⟩
    rw [hb1]
    norm_num

end B1Bijection
