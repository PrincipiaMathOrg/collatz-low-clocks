import Mathlib
import Collatz.Community.Ledger.ThrDDispatchSandwich
import Collatz.Community.Ledger.ThrDCase4Transfer

/-! [lean-c] Stage 46 draft for lean-18a4a177c455: strict form of
the stage 43 assembly.  Stage 41 gives cA < thr_D(z,W) strictly;
stage 42 antitone transfers to zstar, so cA < thr_D(zstar,Wstar)
and hence min cA cM < thr_D(zstar,Wstar) (min_le_left).  Stage 43
only recorded the non-strict cA bound.  Identification of
z/zstar/A0/eps/corr/z3/AN with the (3,1) parameters is NOT
claimed, extremality NOT established. -/

namespace CollatzConjecture.ThrDAssemblyStrict

open CollatzConjecture.ThrDDispatchSandwich
open CollatzConjecture.ThrDCase4Transfer

theorem assembly_strict {cA cM AN A0 eps corr z z3 zstar W Wstar : ℝ}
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
    cA < min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ min cA cM
        < min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) := by
  obtain ⟨hle, hlt20, hcAlt, hAN⟩ :=
    dispatch_sandwich (cM := cM) hW hcA hD hz1 hz2 hcase
  have hanti := thrD_antitone hW hWs hzstar hzle hD
  have hcA' : cA < min ((2 * zstar + 1 / 2)
        / (2 * Wstar - zstar - 9 / 4)) ((5 / 2) / (Wstar - 9 / 4)) :=
    lt_of_lt_of_le hcAlt hanti
  exact ⟨hcA', lt_of_le_of_lt (min_le_left cA cM) hcA'⟩

end CollatzConjecture.ThrDAssemblyStrict
