import Mathlib
import Collatz.Community.Ledger.ThrDFinalIdent

/-! [lean-c] Stage 45 draft for lean-18a4a177c455: stage 44 with
zstar = z, Wstar = W (no case-(iv) transfer needed):
(5/24)/2^D < thr_D(z,W) < 1/20, min cA cM <= thr_D(z,W),
AN < 80/247 under cases (i)/(ii)/(iii).  Identification with the
(3,1) parameters NOT claimed, extremality NOT established. -/

namespace CollatzConjecture.ThrDFinalSelf

open CollatzConjecture.ThrDFinalIdent

theorem final_self {cA cM AN A0 eps corr z z3 W : ℝ} {D : ℕ}
    (hW : W = z * 2 ^ (D + 2)) (hcA : cA = AN / 2 ^ D) (hD : 3 ≤ D)
    (hz1 : 2 < z) (hz2 : z ≤ 3)
    (hcase :
      (AN ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ (1 / 2) * (9 / 32)
        ∧ eps ≤ 17 / 1024 ∧ 2 < z ∧ z ≤ 3)
      ∨ (AN ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ 43 / 256
        ∧ eps ≤ 17 / 512 ∧ 2 < z ∧ z ≤ 3)
      ∨ (8 / 3 < z ∧ z ≤ 3 ∧ 3 * z / 4 ≤ z3
        ∧ AN ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 1 / 144)
      ∨ (2 < z ∧ z ≤ 8 / 3 ∧ 9 * z / 8 ≤ z3
        ∧ AN ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 5 / 96)) :
    (5 / 24) / 2 ^ D
        < min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
            ((5 / 2) / (W - 9 / 4))
      ∧ min cA cM
        ≤ min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
            ((5 / 2) / (W - 9 / 4))
      ∧ min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
            ((5 / 2) / (W - 9 / 4)) < 1 / 20
      ∧ AN < 80 / 247 := by
  obtain ⟨hgt, hle, hcAle, hlt20, hAN⟩ :=
    final_ident (cM := cM) hW hW hcA hD hz1 hz2 hz1 (le_refl z) hcase
  exact ⟨hgt, hle, hlt20, hAN⟩

end CollatzConjecture.ThrDFinalSelf
