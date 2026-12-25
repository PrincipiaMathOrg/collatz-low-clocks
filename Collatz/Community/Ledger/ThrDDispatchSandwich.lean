import Mathlib
import Collatz.Community.Ledger.ThrDCaseDispatchIdent
import Collatz.Community.Ledger.ThrDSandwichIdent
import Collatz.Community.Ledger.ThrDUpperIdent

/-! [lean-c] Stage 41 draft for lean-18a4a177c455: dispatch +
sandwich consumer.  Under any case (i)/(ii)/(iii) with 2<z<=3,
min cA cM <= thr_D < 1/20 and (5/24)/2^D < thr_D; also
AN/2^D <= thr_D < (80/247)/2^D hence AN < 80/247.
Identification with (3,1) parameters NOT claimed. -/

namespace CollatzConjecture.ThrDDispatchSandwich

open CollatzConjecture.ThrDCaseDispatchIdent
open CollatzConjecture.ThrDSandwichIdent
open CollatzConjecture.ThrDUpperIdent

theorem dispatch_sandwich {cA cM AN A0 eps corr z z3 W : ℝ} {D : ℕ}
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
    min cA cM ≤ min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
          ((5 / 2) / (W - 9 / 4))
      ∧ min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
          ((5 / 2) / (W - 9 / 4)) < 1 / 20
      ∧ cA < min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
          ((5 / 2) / (W - 9 / 4))
      ∧ AN < 80 / 247 := by
  have hle := min_le_thrD_of_any_case (cM := cM) hW hcA hD hcase
  obtain ⟨hgt, hlt20, hlec⟩ :=
    thrD_sandwich (c := (80 / 247) / 2 ^ D) hW hz1 hz2 hD (le_refl _)
  obtain ⟨hpos, hlt⟩ := thrD_pos_and_lt hW hz1 hD
  have hp : (0 : ℝ) < 2 ^ D := pow_pos (by norm_num) D
  have hcA_lt : cA < min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
          ((5 / 2) / (W - 9 / 4)) :=
    cA_lt_thrD_of_any_case (cM := cM) hW hcA hD hcase
  have hcA_le : AN / 2 ^ D ≤ min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
          ((5 / 2) / (W - 9 / 4)) := by
    rw [← hcA]; exact le_of_lt hcA_lt
  have hAN : AN / 2 ^ D < (80 / 247) / 2 ^ D :=
    lt_of_le_of_lt hcA_le hlt
  have hAN2 : AN < 80 / 247 := by
    by_contra hcon
    have hcon : (80 : ℝ) / 247 ≤ AN := le_of_not_gt hcon
    have hle : (80 / 247 : ℝ) / 2 ^ D ≤ AN / 2 ^ D := by gcongr
    linarith
  exact ⟨hle, hlt20, hcA_lt, hAN2⟩

end CollatzConjecture.ThrDDispatchSandwich
