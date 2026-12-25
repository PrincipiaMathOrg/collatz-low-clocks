import Mathlib
import Collatz.Community.Ledger.ThrDNormalizedIdent
import Collatz.Community.Ledger.ThrDCaseThrFeed

/-! [lean-c] Stage 32 draft for lean-18a4a177c455: thr_D itself
(not just thr_D*2^D) as normalized min divided by 2^D, and the
dispatch feeder specialized to scale = 2^D.  With W = z*2^(D+2)
(stage 31), thr_D = min ((2z+1/2)/(8z-e1)) ((5/2)/(4z-e2)) / 2^D
with e1 = (z+9/4)/2^D, e2 = (9/4)/2^D; hence a case bound
AN < that normalized min with cA = AN/2^D gives min cA cM <= thr_D
(stage 30).  z* existence/uniqueness and identification of AN
with a case root are later stages, NOT claimed here. -/

namespace CollatzConjecture.ThrDIdentFeed

open CollatzConjecture.ThrDNormalizedIdent
open CollatzConjecture.ThrDCaseThrFeed

theorem thrD_eq_normalized_div (z W : ℝ) (D : ℕ)
    (hW : W = z * 2 ^ (D + 2)) :
    min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4)) ((5 / 2) / (W - 9 / 4))
      = min ((2 * z + 1 / 2) / (8 * z - (z + 9 / 4) / 2 ^ D))
          ((5 / 2) / (4 * z - (9 / 4) / 2 ^ D)) / 2 ^ D := by
  have h2 : (2 : ℝ) ^ D ≠ 0 := ne_of_gt (pow_pos (by norm_num) D)
  rw [eq_div_iff h2]
  exact thrD_mul_pow_eq_normalized z W D hW

theorem min_le_thrD_of_case_lt {cA cM AN z W : ℝ} {D : ℕ}
    (hW : W = z * 2 ^ (D + 2)) (hcA : cA = AN / 2 ^ D)
    (h : AN < min ((2 * z + 1 / 2) / (8 * z - (z + 9 / 4) / 2 ^ D))
      ((5 / 2) / (4 * z - (9 / 4) / 2 ^ D))) :
    min cA cM
      ≤ min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
          ((5 / 2) / (W - 9 / 4)) := by
  rw [thrD_eq_normalized_div z W D hW]
  exact min_le_thr_of_normalized_min_lt
    (pow_pos (show (0 : ℝ) < 2 by norm_num) D) hcA rfl h

end CollatzConjecture.ThrDIdentFeed
