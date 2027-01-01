import Mathlib
import Collatz.Community.Ledger.ThrDAssemblyIdent
import Collatz.Community.Ledger.ThrDSandwichIdent

/-! [lean-c] Stage 44 draft for lean-18a4a177c455: final abstract
package.  Stage 43 assembly plus stage 39 sandwich at zstar:
(5/24)/2^D < thr_D(zstar,Wstar) < 1/20, min cA cM <= thr_D(zstar,
Wstar), cA <= thr_D(zstar,Wstar), AN < 80/247.  Identification of
z/zstar/A0/eps/corr/z3/AN with the (3,1) parameters is NOT claimed,
extremality NOT established. -/

namespace CollatzConjecture.ThrDFinalIdent

open CollatzConjecture.ThrDAssemblyIdent
open CollatzConjecture.ThrDSandwichIdent

theorem final_ident {cA cM AN A0 eps corr z z3 zstar W Wstar : ℝ}
    {D : ℕ}
    (hW : W = z * 2 ^ (D + 2)) (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hcA : cA = AN / 2 ^ D) (hD : 3 ≤ D)
    (hz1 : 2 < z) (hz2 : z ≤ 3) (hzstar : 2 < zstar) (hzle : zstar ≤ z)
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
        < min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ min cA cM
        ≤ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ cA ≤ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) < 1 / 20
      ∧ AN < 80 / 247 := by
  obtain ⟨hle, hlt20, hcAle, hAN⟩ :=
    assembly_ident (cM := cM) hW hWs hcA hD hz1 hz2 hzstar hzle hcase
  obtain ⟨hgt, hlt20s, hlec⟩ :=
    thrD_sandwich (c := (80 / 247) / 2 ^ D) hWs hzstar (le_trans hzle hz2) hD (le_refl _)
  exact ⟨hgt, hle, hcAle, hlt20, hAN⟩

end CollatzConjecture.ThrDFinalIdent
