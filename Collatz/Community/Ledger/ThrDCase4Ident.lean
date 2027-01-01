import Mathlib
import Collatz.Community.Ledger.ThrDCase4Thr
import Collatz.Community.Ledger.ThrDNormalizedIdent

/-! [lean-c] Stage 36 draft for lean-18a4a177c455: case (iv)
antitone specialized to d = 1/2^D, so e1 = d*z+9/4*d is exactly
(z+9/4)/2^D and e2 = 9/4*d is (9/4)/2^D (stage 31 form).
Denominator positivity follows from stage 31 e1/e2 bounds for
2 < zstar <= z, D >= 3.  Identification of zstar with z*(D) is
a later stage, NOT claimed here. -/

namespace CollatzConjecture.ThrDCase4Ident

open CollatzConjecture.ThrDCase4Thr
open CollatzConjecture.ThrDNormalizedIdent

theorem case_iv_min_antitone_ident {z zstar : ℝ} {D : ℕ}
    (hzstar : 2 < zstar) (hz : zstar ≤ z) (hD : 3 ≤ D) :
    min ((2 * z + 1 / 2) / (8 * z - (z + 9 / 4) / 2 ^ D))
        ((5 / 2) / (4 * z - (9 / 4) / 2 ^ D))
      ≤ min ((2 * zstar + 1 / 2)
            / (8 * zstar - (zstar + 9 / 4) / 2 ^ D))
          ((5 / 2) / (4 * zstar - (9 / 4) / 2 ^ D)) := by
  have hp : (0 : ℝ) < 2 ^ D := pow_pos (by norm_num) D
  have hz2 : 2 < z := lt_of_lt_of_le hzstar hz
  obtain ⟨he1, hd1, he2, hd2⟩ := e1_e2_bounds hz2 hD
  obtain ⟨he1s, hd1s, he2s, hd2s⟩ := e1_e2_bounds hzstar hD
  have eform : ∀ w : ℝ, (1 / 2 ^ D) * w + 9 / 4 * (1 / 2 ^ D)
      = (w + 9 / 4) / 2 ^ D := by
    intro w; conv_rhs => rw [← mul_one_div]
    ring
  have eform2 : 9 / 4 * (1 / (2 : ℝ) ^ D) = (9 / 4) / 2 ^ D := by
    rw [mul_one_div]
  have h := case_iv_min_antitone_eform (d := 1 / 2 ^ D) hz
    (by positivity)
    (by have : (8 - 1 / (2 : ℝ) ^ D) * zstar - 9 / 4 * (1 / 2 ^ D)
          = 8 * zstar - (zstar + 9 / 4) / 2 ^ D := by
          rw [← eform zstar]; ring
        rw [this]; linarith)
    (by have : (8 - 1 / (2 : ℝ) ^ D) * z - 9 / 4 * (1 / 2 ^ D)
          = 8 * z - (z + 9 / 4) / 2 ^ D := by
          rw [← eform z]; ring
        rw [this]; linarith)
    (by have : 4 * zstar - 9 / 4 * (1 / (2 : ℝ) ^ D)
          = 4 * zstar - (9 / 4) / 2 ^ D := by rw [eform2]
        rw [this]; linarith)
    (by have : 4 * z - 9 / 4 * (1 / (2 : ℝ) ^ D)
          = 4 * z - (9 / 4) / 2 ^ D := by rw [eform2]
        rw [this]; linarith)
  rw [eform z, eform zstar, eform2] at h
  exact h

end CollatzConjecture.ThrDCase4Ident
