import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage46

/-! Stage47 lean-282e40ac071f DO NOT SUBMIT until stage46 verdict:
concrete-alpha summed reciprocal bound, instantiating stage46 at
alpha = (3/2)^(m+2) * (1/2)^a, t = (2/3)^(m+2), m >= 6.
Concrete CDEA predicate identification and redundancy gap_other
assembly NOT in this file; persistence/gamma/StepOnS NOT
established. -/
namespace BandJ2Stage47

open BandJ2Stage1 BandJ2Stage46

theorem sum_abs_le_recip_sub_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m) :
    |gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| +
        |gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| +
        |gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| ≤
      (81965/22916 : ℝ) * (|gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| - |gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))|) +
        (296335/119188 : ℝ) * (|gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| - |gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))|) +
        (989885/458444 : ℝ) * (|gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| - |gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))|) :=
  sum_abs_le_recip_sub hm

end BandJ2Stage47
