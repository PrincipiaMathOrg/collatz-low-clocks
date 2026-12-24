import Mathlib
import Collatz.Community.Ledger.BandJ2Stage7
import Collatz.Community.Ledger.BandJ2Stage82
import Collatz.Community.Ledger.BandJ2Stage91

/-! Stage92 lean-282e40ac071f DO NOT SUBMIT until stage91 verdict:
concrete-alpha/t strict single-bound CornerTriplesLT: m>=6, 1<=a,
1<alpha, c<hi2(d=3) at concrete t (hi2 ordering stage91,
alpha*t<1 stage82). Packaging/stage only; gap_other assembly,
concrete CDEA predicate, persistence, gamma, StepOnS NOT
established. -/
namespace BandJ2Stage92

open BandJ2Stage7 BandJ2Stage82 BandJ2Stage86 BandJ2Stage91

theorem cornerTriplesLT_concrete_single_bound {m a : ℕ} {c : ℝ}
    (hm : 6 ≤ m) (ha : 1 ≤ a)
    (h1 : 1 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
    (hc : c < 118 / 157 - (128 / 157) * (2 / 3 : ℝ) ^ (m + 2)) :
    CornerTriplesLT ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
      ((2 / 3 : ℝ) ^ (m + 2)) c :=
  cornerTriplesLT_of_bounds (t_pos m) h1
    (alpha_mul_t_lt_one_of_a_pos ha)
    (lt_trans hc (hi2_3_lt_hi2_1_concrete hm))
    (lt_trans hc (hi2_3_lt_hi2_2_concrete hm)) hc

end BandJ2Stage92
