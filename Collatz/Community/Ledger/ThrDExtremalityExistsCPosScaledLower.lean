import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityExistsCPosScaledC

/-! [lean-c] Stage 103 for lean-18a4a177c455: scaled lower bound form of stage102. Chosen c has 80/247 <= 2^D*c and scaled term < 2^D*c, with scaled term <73/288. Remaining hcase identification. Extremality/Gamma NOT established. -/

namespace CollatzConjecture.ThrDExtremalityExistsCPosScaledLower

open CollatzConjecture.ThrDExtremalityExistsCPosScaledC

theorem cdea_exists_c_pos_scaled_lower (s delta r k : ℕ)
    {A0 eps corr z3 : ℝ} {D : ℕ}
    (hsr : s < r) (hrk : r ≤ k) (hrle : r ≤ 2 * s + delta)
    (hD : 3 ≤ D)
    (hcase :
      ((2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ 43 / 256
        ∧ eps ≤ 17 / 512 ∧ 2 < ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ∧ ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ≤ 3)
      ∨ (8 / 3 < ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ∧ ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ≤ 3 ∧ 3 * ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) / 4 ≤ z3
        ∧ (2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 1 / 144)
      ∨ (2 < ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ∧ ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ≤ 8 / 3 ∧ 9 * ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) / 8 ≤ z3
        ∧ (2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 5 / 96)) :
    (∃ c : ℝ, 0 < c ∧ (80 / 247 : ℝ) ≤ 2 ^ D * c ∧ (2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) < 2 ^ D * c)
      ∧ (2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) < 73 / 288 := by
  obtain ⟨⟨c, hcpos, hscaledc, -, hclow⟩, hscaled⟩ :=
    cdea_exists_c_pos_scaled_c s delta r k hsr hrk hrle hD hcase
  have hpos : (0 : ℝ) < 2 ^ D := by positivity
  have hlow : (80 / 247 : ℝ) ≤ 2 ^ D * c := by
    have h := mul_le_mul_of_nonneg_left hclow hpos.le
    rwa [mul_div_cancel₀ _ (ne_of_gt hpos)] at h
  exact ⟨⟨c, hcpos, hlow, hscaledc⟩, hscaled⟩

end CollatzConjecture.ThrDExtremalityExistsCPosScaledLower
