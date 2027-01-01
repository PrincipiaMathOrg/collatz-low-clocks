import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage48

/-! Stage49 lean-282e40ac071f DO NOT SUBMIT until stage48 verdict:
concrete-alpha summed strict difference positivity, instantiating
stage48 at alpha = (3/2)^(m+2) * (1/2)^a, t = (2/3)^(m+2), m >= 6.
Concrete CDEA predicate identification and redundancy gap_other
assembly NOT in this file; persistence/gamma/StepOnS NOT
established. -/
namespace BandJ2Stage49

open BandJ2Stage1 BandJ2Stage48

theorem sum_sub_pos_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m)
    (ha1 : (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a ≠ (8/3 : ℝ))
    (ha2 : (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a ≠ (16/9 : ℝ))
    (ha3 : (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a ≠ (32/27 : ℝ)) :
    (0 : ℝ) < (|gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| - |gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))|) +
        (|gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| - |gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))|) +
        (|gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| - |gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))|) :=
  sum_sub_pos hm ha1 ha2 ha3

end BandJ2Stage49
