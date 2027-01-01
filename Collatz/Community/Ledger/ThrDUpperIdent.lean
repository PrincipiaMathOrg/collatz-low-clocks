import Mathlib
import Collatz.Community.Ledger.ThrDIdentFeed
import Collatz.Community.Ledger.ThrDNormalizedIdent

/-! [lean-c] Stage 38 draft for lean-18a4a177c455: thr_D upper
bound and positivity.  For 2 < z, D >= 3, W = z*2^(D+2), the
normalized min (stage 32) is positive and below 80/247, since
it is at most (5/2)/(4z-e2) with 4z-e2 > 247/32 (z > 2 and
e2 = (9/4)/2^D <= 9/32).  Hence 0 < thr_D < (80/247)/2^D.
Identification of z with z*(D) is a later stage, NOT claimed. -/

namespace CollatzConjecture.ThrDUpperIdent

open CollatzConjecture.ThrDIdentFeed
open CollatzConjecture.ThrDNormalizedIdent

theorem thrD_pos_and_lt {z W : ℝ} {D : ℕ}
    (hW : W = z * 2 ^ (D + 2)) (hz : 2 < z) (hD : 3 ≤ D) :
    0 < min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
          ((5 / 2) / (W - 9 / 4))
      ∧ min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
          ((5 / 2) / (W - 9 / 4))
        < (80 / 247) / 2 ^ D := by
  obtain ⟨he1, hd1, he2, hd2⟩ := e1_e2_bounds hz hD
  have hp : (0 : ℝ) < 2 ^ D := pow_pos (by norm_num) D
  have h8 : (8 : ℝ) ≤ 2 ^ D := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) hD
  have he2le : (9 / 4 : ℝ) / 2 ^ D ≤ 9 / 32 := by
    have h832 : (9 : ℝ) / 32 = (9 / 4) / 8 := by norm_num
    rw [h832]
    gcongr
  have hden : (247 : ℝ) / 32 < 4 * z - (9 / 4) / 2 ^ D := by
    linarith
  have hnorm_pos : 0 < min ((2 * z + 1 / 2)
        / (8 * z - (z + 9 / 4) / 2 ^ D))
      ((5 / 2) / (4 * z - (9 / 4) / 2 ^ D)) := by
    apply lt_min
    · apply div_pos (by linarith) (by linarith)
    · apply div_pos (by norm_num) (by linarith)
  have hnorm_lt : min ((2 * z + 1 / 2)
        / (8 * z - (z + 9 / 4) / 2 ^ D))
      ((5 / 2) / (4 * z - (9 / 4) / 2 ^ D)) < 80 / 247 := by
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    have heq : (80 : ℝ) / 247 = (5 / 2) / (247 / 32) := by norm_num
    rw [heq]
    gcongr
  rw [thrD_eq_normalized_div z W D hW]
  constructor
  · exact div_pos hnorm_pos hp
  · gcongr

end CollatzConjecture.ThrDUpperIdent
