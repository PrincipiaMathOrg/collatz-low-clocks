import Mathlib
import Collatz.Community.Ledger.ThrDCase12Ident
import Collatz.Community.Ledger.ThrDCase3Ident

/-! [lean-c] Stage 40 draft for lean-18a4a177c455: unified case
dispatch.  Any of cases (i), (ii), (iii-gt), (iii-le) in their
identified forms (stages 34/35) gives min cA cM <= thr_D.
Case (iv) antitone transfer is stage 36, separate.  Identification
of z/A0/eps/corr/z3 with the (3,1) parameters NOT claimed. -/

namespace CollatzConjecture.ThrDCaseDispatchIdent

open CollatzConjecture.ThrDCase12Ident
open CollatzConjecture.ThrDCase3Ident

theorem min_le_thrD_of_any_case {cA cM AN A0 eps corr z z3 W : ℝ} {D : ℕ}
    (hW : W = z * 2 ^ (D + 2)) (hcA : cA = AN / 2 ^ D) (hD : 3 ≤ D)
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
          ((5 / 2) / (W - 9 / 4)) := by
  rcases hcase with ⟨h1,h2,h3,h4,h5,h6⟩ | ⟨h1,h2,h3,h4,h5,h6⟩
    | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩
  · exact min_le_thrD_of_case_i hW hcA h1 h2 h3 h4 h5 h6 hD
  · exact min_le_thrD_of_case_ii hW hcA h1 h2 h3 h4 h5 h6 hD
  · exact min_le_thrD_of_case_iii_gt hW hcA h1 h2 h3 h4 h5 hD
  · exact min_le_thrD_of_case_iii_le hW hcA h1 h2 h3 h4 h5 hD

theorem cA_lt_thrD_of_any_case {cA cM AN A0 eps corr z z3 W : ℝ} {D : ℕ}
    (hW : W = z * 2 ^ (D + 2)) (hcA : cA = AN / 2 ^ D) (hD : 3 ≤ D)
    (hcase :
      (AN ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ (1 / 2) * (9 / 32)
        ∧ eps ≤ 17 / 1024 ∧ 2 < z ∧ z ≤ 3)
      ∨ (AN ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ 43 / 256
        ∧ eps ≤ 17 / 512 ∧ 2 < z ∧ z ≤ 3)
      ∨ (8 / 3 < z ∧ z ≤ 3 ∧ 3 * z / 4 ≤ z3
        ∧ AN ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 1 / 144)
      ∨ (2 < z ∧ z ≤ 8 / 3 ∧ 9 * z / 8 ≤ z3
        ∧ AN ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 5 / 96)) :
    cA < min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
          ((5 / 2) / (W - 9 / 4)) := by
  rcases hcase with ⟨h1,h2,h3,h4,h5,h6⟩ | ⟨h1,h2,h3,h4,h5,h6⟩
    | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩
  · exact cA_lt_thrD_of_case_i hW hcA h1 h2 h3 h4 h5 h6 hD
  · exact cA_lt_thrD_of_case_ii hW hcA h1 h2 h3 h4 h5 h6 hD
  · exact cA_lt_thrD_of_case_iii_gt hW hcA h1 h2 h3 h4 h5 hD
  · exact cA_lt_thrD_of_case_iii_le hW hcA h1 h2 h3 h4 h5 hD

end CollatzConjecture.ThrDCaseDispatchIdent
