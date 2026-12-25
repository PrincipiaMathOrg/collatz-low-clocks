import Mathlib
import Collatz.Community.Ledger.ThrDCase4Ident
import Collatz.Community.Ledger.ThrDIdentFeed

/-! [lean-c] Stage 42 draft for lean-18a4a177c455: case (iv)
antitone transfer in thr_D (W) form.  For 2 < zstar <= z, D >= 3,
W = z*2^(D+2), Wstar = zstar*2^(D+2): thr_D(z,W) <= thr_D(zstar,
Wstar), from stage 36 normalized antitone divided by 2^D (stage
32).  Hence min cA cM <= thr_D(z,W) implies <= thr_D(zstar,Wstar).
Identification of zstar with z*(D) NOT claimed. -/

namespace CollatzConjecture.ThrDCase4Transfer

open CollatzConjecture.ThrDCase4Ident
open CollatzConjecture.ThrDIdentFeed

theorem thrD_antitone {z zstar W Wstar : ℝ} {D : ℕ}
    (hW : W = z * 2 ^ (D + 2)) (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hzstar : 2 < zstar) (hz : zstar ≤ z) (hD : 3 ≤ D) :
    min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4)) ((5 / 2) / (W - 9 / 4))
      ≤ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
          ((5 / 2) / (Wstar - 9 / 4)) := by
  rw [thrD_eq_normalized_div z W D hW,
    thrD_eq_normalized_div zstar Wstar D hWs]
  have hp : (0 : ℝ) < 2 ^ D := pow_pos (by norm_num) D
  have h := case_iv_min_antitone_ident hzstar hz hD
  have hc : (0 : ℝ) ≤ (2 ^ D)⁻¹ := inv_nonneg.mpr hp.le
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right h hc

theorem min_le_thrD_star_of_min_le {cA cM z zstar W Wstar : ℝ} {D : ℕ}
    (hW : W = z * 2 ^ (D + 2)) (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hzstar : 2 < zstar) (hz : zstar ≤ z) (hD : 3 ≤ D)
    (h : min cA cM
      ≤ min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
          ((5 / 2) / (W - 9 / 4))) :
    min cA cM
      ≤ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
          ((5 / 2) / (Wstar - 9 / 4)) :=
  le_trans h (thrD_antitone hW hWs hzstar hz hD)

end CollatzConjecture.ThrDCase4Transfer
