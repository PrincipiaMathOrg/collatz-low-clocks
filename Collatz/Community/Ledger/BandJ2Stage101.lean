import Mathlib
import Collatz.Community.Ledger.BandJ2Stage96
import Collatz.Community.Ledger.BandJ2Stage100

/-! Stage101 lean-282e40ac071f DO NOT SUBMIT until stage100 verdict:
concrete hi2 positivity projections Packaging/stage only; gap_other assembly over all pairs/i,
concrete CDEA predicate identification, persistence, gamma, StepOnS
NOT established. -/
namespace BandJ2Stage101

open BandJ2Stage96
theorem hi2_1_concrete_pos {m : ℕ} (hm : 6 ≤ m) :
    0 < 22 / 13 - (32 / 13) * (2 / 3 : ℝ) ^ (m + 2) :=
  (hi2_all_concrete_pos hm).1

theorem hi2_2_concrete_pos {m : ℕ} (hm : 6 ≤ m) :
    0 < 50 / 47 - (64 / 47) * (2 / 3 : ℝ) ^ (m + 2) :=
  (hi2_all_concrete_pos hm).2.1

end BandJ2Stage101
