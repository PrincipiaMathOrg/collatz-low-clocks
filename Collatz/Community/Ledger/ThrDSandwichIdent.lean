import Mathlib
import Collatz.Community.Ledger.ThrDLowerIdent
import Collatz.Community.Ledger.ThrDUpperIdent

/-! [lean-c] Stage 39 draft for lean-18a4a177c455: thr_D sandwich
combining stages 37/38.  For 2 < z <= 3, D >= 3, W = z*2^(D+2):
(5/24)/2^D < thr_D < (80/247)/2^D <= 10/247 < 1/20, and any
c >= (80/247)/2^D satisfies thr_D <= c (the dispatch hypothesis
shape).  Identification of z with z*(D) NOT claimed. -/

namespace CollatzConjecture.ThrDSandwichIdent

open CollatzConjecture.ThrDLowerIdent
open CollatzConjecture.ThrDUpperIdent

theorem thrD_sandwich {z W c : ℝ} {D : ℕ}
    (hW : W = z * 2 ^ (D + 2)) (hz1 : 2 < z) (hz2 : z ≤ 3)
    (hD : 3 ≤ D) (hc : (80 / 247) / 2 ^ D ≤ c) :
    (5 / 24) / 2 ^ D
        < min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
            ((5 / 2) / (W - 9 / 4))
      ∧ min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
            ((5 / 2) / (W - 9 / 4)) < 1 / 20
      ∧ min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
            ((5 / 2) / (W - 9 / 4)) ≤ c := by
  obtain ⟨hpos, hlt⟩ := thrD_pos_and_lt hW hz1 hD
  have hp : (0 : ℝ) < 2 ^ D := pow_pos (by norm_num) D
  have h8 : (8 : ℝ) ≤ 2 ^ D := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) hD
  have hcap : (80 / 247 : ℝ) / 2 ^ D ≤ 10 / 247 := by
    rw [div_le_iff₀ hp]
    nlinarith [h8]
  refine ⟨thrD_gt hW hz1 hz2 hD, by linarith, le_of_lt (lt_of_lt_of_le hlt hc)⟩

end CollatzConjecture.ThrDSandwichIdent
