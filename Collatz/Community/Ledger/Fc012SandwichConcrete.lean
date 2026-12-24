import Mathlib
import Collatz.Community.Ledger.Fc012Params
import Collatz.Community.Ledger.Fc012FsBound
import Collatz.Community.Ledger.Fc012GapConcrete

/-! Fc012SandwichConcrete stage9 prep DO-NOT-SUBMIT until stage3
Fc012FsBound and stage8 Fc012GapConcrete land. Assembles the
5/8 - 4/V <= S <= 5/8 - 1/V sandwich from the stage3 F_s upper bound
and stage8 gap lower bound for lean-0f0d6887cae1. Identification of S
with E_peak / F_s and the gap formulas are explicit hypotheses,
NOT established. -/
namespace Fc012SandwichConcrete

open Fc012Params Fc012FsBound Fc012GapConcrete

theorem sandwich_of_gap_and_fs {s : ℕ} (hs : 16 ≤ s) {S gap : ℝ}
    (hSgap : S = gap)
    (hgap : 5 / 8 - 4 / (3 / 2 : ℝ) ^ s ≤ gap)
    (hfs : S ≤ 5 / 8 - 1 / (3 / 2 : ℝ) ^ s) :
    1 / (3 / 2 : ℝ) ^ s ≤ 5 / 8 - S
      ∧ 5 / 8 - S ≤ 4 / (3 / 2 : ℝ) ^ s :=
  sandwich_of_bounds (by rw [hSgap]; exact hgap) hfs

theorem sandwich_width (s : ℕ) :
    (5 / 8 - 1 / (3 / 2 : ℝ) ^ s) - (5 / 8 - 4 / (3 / 2 : ℝ) ^ s)
      = 3 / (3 / 2 : ℝ) ^ s := by
  ring

end Fc012SandwichConcrete
