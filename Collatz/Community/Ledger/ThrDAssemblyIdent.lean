import Mathlib
import Collatz.Community.Ledger.ThrDDispatchSandwich
import Collatz.Community.Ledger.ThrDCase4Transfer
import Collatz.Community.Ledger.ThrDSandwichIdent

/-! [lean-c] Stage 43 draft for lean-18a4a177c455: assembled
consumer.  Any case (i)/(ii)/(iii) at z (2<z<=3) plus case-(iv)
antitone to zstar (2<zstar<=z) gives min cA cM <= thr_D(zstar,
Wstar) < 1/20 and AN < 80/247.  This is the abstract assembly
shape; identification of z/zstar/A0/eps/corr/z3/AN with the (3,1)
parameters is NOT claimed, extremality NOT established. -/

namespace CollatzConjecture.ThrDAssemblyIdent

open CollatzConjecture.ThrDDispatchSandwich
open CollatzConjecture.ThrDCase4Transfer
open CollatzConjecture.ThrDSandwichIdent

theorem assembly_ident {cA cM AN A0 eps corr z z3 zstar W Wstar : ℝ}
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
    min cA cM
        ≤ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) < 1 / 20
      ∧ cA ≤ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ AN < 80 / 247 := by
  obtain ⟨hle, hlt20, hcAlt, hAN⟩ :=
    dispatch_sandwich (cM := cM) hW hcA hD hz1 hz2 hcase
  have hzstar2 : zstar ≤ 3 := le_trans hzle hz2
  obtain ⟨hgt, hlt20s, hlec⟩ :=
    thrD_sandwich (c := (80 / 247) / 2 ^ D) hWs hzstar hzstar2 hD (le_refl _)
  exact ⟨min_le_thrD_star_of_min_le hW hWs hzstar hzle hD hle,
    hlt20s,
    le_trans (le_of_lt hcAlt) (thrD_antitone hW hWs hzstar hzle hD),
    hAN⟩

end CollatzConjecture.ThrDAssemblyIdent
