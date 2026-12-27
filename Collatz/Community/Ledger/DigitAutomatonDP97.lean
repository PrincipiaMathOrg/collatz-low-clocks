import Collatz.Community.Ledger.DigitAutomatonDP

/-!
# Paired Two-Arm Tranche Count `C(9, 7) = 9648` via Digit-Automaton Subset DP Reflection

Core Lean only (no Mathlib, no `native_decide`, standard axioms only).
Extends `CollatzConjecture.DigitAutomatonDP.runDP_eq_count` to `N = 9, J = 7`
(`3^10 = 59049` residues), certified via `decide +kernel`.

Finite certificate only; does not prove Collatz or discharge any open step.
-/

namespace CollatzConjecture.DigitAutomatonDP97

open TrancheCount (cheapB2)
open CollatzConjecture.DigitAutomatonDP (runDP runDP_eq_count)

theorem dp_9_7 : runDP 9 7 = 9648 := by decide +kernel

theorem count_9_7 :
    ((List.range (3 ^ 10)).filter
      (fun x => cheapB2 9 7 x && cheapB2 9 7 ((9 * x + 8) % 3 ^ 10))).length = 9648 :=
  (runDP_eq_count 9 7 (by omega) (by omega)).symm.trans dp_9_7

#print axioms count_9_7

end CollatzConjecture.DigitAutomatonDP97
