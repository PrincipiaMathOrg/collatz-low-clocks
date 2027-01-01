import Mathlib
import Collatz.Community.Ledger.ThrDFinalStrict
import Collatz.Community.Ledger.ThrDSandwichIdent

/-! [lean-c] Stage 51 DRAFT do-not-submit seq-gated after stages
47-50 for lean-18a4a177c455: zstar c-consumer. Under cases
(i)/(ii)/(iii)/(iv) at z with antitone transfer to zstar, any
c >= (80/247)/2^D satisfies min cA cM < c, cA < c,
thr_D(zstar,Wstar) <= c, with sandwich lower bound.
Identification NOT claimed, extremality NOT established. -/

namespace CollatzConjecture.ThrDCConsumerStar

open CollatzConjecture.ThrDFinalStrict
open CollatzConjecture.ThrDSandwichIdent

theorem min_lt_c_of_case_star {cA cM AN A0 eps corr z z3 zstar W Wstar c : ℝ}
    {D : ℕ}
    (hW : W = z * 2 ^ (D + 2)) (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hcA : cA = AN / 2 ^ D) (hD : 3 ≤ D)
    (hz1 : 2 < z) (hz2 : z ≤ 3) (hzstar : 2 < zstar) (hzle : zstar ≤ z)
    (hc : (80 / 247) / 2 ^ D ≤ c)
    (hcase :
      (AN ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ (1 / 2) * (9 / 32)
        ∧ eps ≤ 17 / 1024 ∧ 2 < z ∧ z ≤ 3)
      ∨ (AN ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ 43 / 256
        ∧ eps ≤ 17 / 512 ∧ 2 < z ∧ z ≤ 3)
      ∨ (8 / 3 < z ∧ z ≤ 3 ∧ 3 * z / 4 ≤ z3
        ∧ AN ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 1 / 144)
      ∨ (2 < z ∧ z ≤ 8 / 3 ∧ 9 * z / 8 ≤ z3
        ∧ AN ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 5 / 96)) :
    min cA cM < c ∧ cA < c
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c
      ∧ (5 / 24) / 2 ^ D
        < min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) := by
  obtain ⟨hgt, hminlt, hcAlt, hlt20, hAN⟩ :=
    final_strict (cM := cM) hW hWs hcA hD hz1 hz2 hzstar hzle hcase
  obtain ⟨hgt2, hlt202, hlec⟩ :=
    thrD_sandwich hWs hzstar (le_trans hzle hz2) hD hc
  exact ⟨lt_of_lt_of_le hminlt hlec, lt_of_lt_of_le hcAlt hlec,
    hlec, hgt⟩

end CollatzConjecture.ThrDCConsumerStar
