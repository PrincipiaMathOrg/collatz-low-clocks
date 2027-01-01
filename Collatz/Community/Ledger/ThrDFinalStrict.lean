import Mathlib
import Collatz.Community.Ledger.ThrDFinalIdent
import Collatz.Community.Ledger.ThrDAssemblyStrict

/-! [lean-c] Stage 47 draft for lean-18a4a177c455: final abstract
package with strict bounds.  Stage 44 sandwich/AN package plus
stage 46 strict cA and min bounds at zstar.  Identification of
z/zstar/A0/eps/corr/z3/AN with the (3,1) parameters is NOT
claimed, extremality NOT established. -/

namespace CollatzConjecture.ThrDFinalStrict

open CollatzConjecture.ThrDFinalIdent
open CollatzConjecture.ThrDAssemblyStrict

theorem final_strict {cA cM AN A0 eps corr z z3 zstar W Wstar : ℝ}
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
        < min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ cA < min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) < 1 / 20
      ∧ AN < 80 / 247 := by
  obtain ⟨hgt, hle, hcAle, hlt20, hAN⟩ :=
    final_ident (cM := cM) hW hWs hcA hD hz1 hz2 hzstar hzle hcase
  obtain ⟨hcAlt, hminlt⟩ :=
    assembly_strict (cM := cM) hW hWs hcA hD hz1 hz2 hzstar hzle hcase
  exact ⟨hgt, hminlt, hcAlt, hlt20, hAN⟩

end CollatzConjecture.ThrDFinalStrict
