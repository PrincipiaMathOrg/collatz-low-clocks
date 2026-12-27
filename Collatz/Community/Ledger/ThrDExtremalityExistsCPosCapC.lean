import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityExistsCPosStrictCap

/-! [lean-c] Stage 101 for lean-18a4a177c455: consumer packaging of stage100. The chosen c strictly exceeds the unscaled threshold term, that term is <73/2304, c >= (80/247)/2^D, and scaled term <73/288. No uniform gap to 73/288 is claimed (case4 approaches it as z3 -> 9/4+). Remaining: hsr/hrk/hrle, hD, 3-case hcase identification. Extremality/Gamma NOT established. -/

namespace CollatzConjecture.ThrDExtremalityExistsCPosCapC

open CollatzConjecture.ThrDExtremalityExistsCPosStrictCap

theorem cdea_exists_c_pos_cap_c (s delta r k : ℕ)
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
    (∃ c : ℝ, 0 < c ∧ ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) < c ∧ ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) < 73 / 2304 ∧ (80 / 247) / 2 ^ D ≤ c)
      ∧ (2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) < 73 / 288 := by
  obtain ⟨⟨c, hcpos, hclow, -, -, hTc, -, -⟩, hscaled, hunscaled⟩ :=
    cdea_le_max_sandwich_exists_c_pos_strict_cap s delta r k hsr hrk hrle hD hcase
  rw [mul_div_cancel_left₀ _ (pow_ne_zero D (by norm_num : (2 : ℝ) ≠ 0))] at hunscaled
  exact ⟨⟨c, hcpos, hTc, hunscaled, hclow⟩, hscaled⟩

end CollatzConjecture.ThrDExtremalityExistsCPosCapC
