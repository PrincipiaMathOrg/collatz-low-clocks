import Mathlib

/-!
# Clock affine `alpha_j` / `9Phi` lemmas

Verbatim core of note n-16d4f333cd: `alpha_j = 5^j (alpha - B) mod 9`,
and `9Phi_alpha(B) = B - kappa (mod 2^j)` with
`kappa = (alpha + 2^(j-1)) mod 9` for `j ≥ 1`.
This is not the energy `Phi` nor the `9x - 1` iteration.
-/

namespace ClockAffineAlphaPhi

/-- Closed form `alpha_j = 5^j (alpha - B) mod 9`, valued in `0..8`. -/
def alphaJ (j : ℕ) (alpha B : ℤ) : ℤ := (5 ^ j * (alpha - B)) % 9

theorem alphaJ_zero (alpha B : ℤ) : alphaJ 0 alpha B = (alpha - B) % 9 := by
  simp [alphaJ]

theorem alphaJ_nonneg (j : ℕ) (alpha B : ℤ) : 0 ≤ alphaJ j alpha B :=
  Int.emod_nonneg _ (by norm_num)

theorem alphaJ_lt (j : ℕ) (alpha B : ℤ) : alphaJ j alpha B < 9 :=
  Int.emod_lt _ (by norm_num)

/-- One-step recurrence `alpha_{j+1} = 5 alpha_j mod 9`. -/
theorem alphaJ_succ (j : ℕ) (alpha B : ℤ) :
    alphaJ (j + 1) alpha B = (5 * alphaJ j alpha B) % 9 := by
  unfold alphaJ
  rw [pow_succ]
  have h : 5 ^ j * 5 * (alpha - B) = 5 * (5 ^ j * (alpha - B)) := by ring
  rw [h]; simp [Int.mul_emod]

/-- Shift formula `alpha_{j+m} = 5^m alpha_j mod 9`. -/
theorem alphaJ_add (j m : ℕ) (alpha B : ℤ) :
    alphaJ (j + m) alpha B = (5 ^ m * alphaJ j alpha B) % 9 := by
  unfold alphaJ
  rw [pow_add]
  have h : 5 ^ j * 5 ^ m * (alpha - B) = 5 ^ m * (5 ^ j * (alpha - B)) := by ring
  rw [h]; simp [Int.mul_emod]

/-- `alpha_j = 0` iff `alpha ≡ B (mod 9)`, since `5` is a unit mod `9`. -/
theorem alphaJ_eq_zero_iff (j : ℕ) (alpha B : ℤ) :
    alphaJ j alpha B = 0 ↔ (alpha - B) % 9 = 0 := by
  unfold alphaJ
  constructor
  · intro h
    have hdvd : (9 : ℤ) ∣ 5 ^ j * (alpha - B) := Int.dvd_of_emod_eq_zero h
    have hcop : IsCoprime (9 : ℤ) (5 ^ j) := by
      apply IsCoprime.pow_right
      decide
    have := hcop.dvd_of_dvd_mul_left hdvd
    exact Int.emod_eq_zero_of_dvd this
  · intro h
    have hdvd : (9 : ℤ) ∣ alpha - B := Int.dvd_of_emod_eq_zero h
    exact Int.emod_eq_zero_of_dvd (Dvd.dvd.mul_left hdvd _)

/-- `kappa = (alpha + 2^(j-1)) mod 9` (meaningful for `j ≥ 1`). -/
def kappa (j alpha : ℕ) : ℕ := (alpha + 2 ^ (j - 1)) % 9

theorem kappa_lt (j alpha : ℕ) : kappa j alpha < 9 :=
  Nat.mod_lt _ (by norm_num)

/-- `kappa` is 6-periodic in `j` for `j ≥ 1`, since `2^6 ≡ 1 (mod 9)`. -/
theorem kappa_add_six {j : ℕ} (hj : 1 ≤ j) (alpha : ℕ) :
    kappa (j + 6) alpha = kappa j alpha := by
  unfold kappa
  have h1 : j + 6 - 1 = (j - 1) + 6 := by omega
  rw [h1, pow_add]
  have h2 : (2:ℕ) ^ 6 = 64 := by norm_num
  rw [h2]
  have h3 : alpha + 2 ^ (j - 1) * 64
      = (alpha + 2 ^ (j - 1)) + 9 * (7 * 2 ^ (j - 1)) := by ring
  rw [h3, Nat.add_mul_mod_self_left]

/-- The `9Phi` congruence `9 * Phi ≡ B - kappa (mod 2^j)`, as a predicate. -/
def NinePhiCong (j alpha B Phi : ℕ) : Prop :=
  (9 * Phi) % 2 ^ j = (B + 2 ^ j - kappa j alpha) % 2 ^ j

/-- `kappa` in the `9Phi` congruence may be replaced by its 6-shift. -/
theorem ninePhiCong_kappa_add_six {j : ℕ} (hj : 1 ≤ j) (alpha B Phi : ℕ) :
    NinePhiCong (j + 6) alpha B Phi ↔
      (9 * Phi) % 2 ^ (j + 6) = (B + 2 ^ (j + 6) - kappa j alpha) % 2 ^ (j + 6) := by
  unfold NinePhiCong
  rw [kappa_add_six hj]

end ClockAffineAlphaPhi
