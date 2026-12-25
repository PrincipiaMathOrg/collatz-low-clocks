import Mathlib

/- [lean-e] PREP do-not-submit: thr9..12 table, D=9..12 gap between
8416 D3..8 (landed) and 4ccee D13..20. Values from
verify_thinking_e_qb_cdea_per_delta.py (paper, NOT Lean).
Seq-gated behind 4ccee; delegate+take D9..12 part before submitting. -/

namespace CollatzConjecture.QBCdeaPerDelta9

/-- Exact per-delta thresholds thr_D for D=9..12. -/
noncomputable def thr9 : ℕ → ℝ
  | 9 => 5242880 / 10455634611
  | 10 => 20971520 / 94124304459
  | 11 => 633578549698 / 4626733858522911
  | 12 => 33554432 / 508342966677
  | _ => 0

/-- Tail lengths T_D for D=9..12. -/
def tailT9 : ℕ → ℕ
  | 9 => 20
  | 10 => 22
  | 11 => 23
  | 12 => 25
  | _ => 0

theorem thr9_pos : 0 < thr9 9 := by unfold thr9; norm_num
theorem thr9_lt_two : thr9 9 < 2 := by unfold thr9; norm_num
theorem thr10_pos : 0 < thr9 10 := by unfold thr9; norm_num
theorem thr10_lt_two : thr9 10 < 2 := by unfold thr9; norm_num
theorem thr11_pos : 0 < thr9 11 := by unfold thr9; norm_num
theorem thr11_lt_two : thr9 11 < 2 := by unfold thr9; norm_num
theorem thr12_pos : 0 < thr9 12 := by unfold thr9; norm_num
theorem thr12_lt_two : thr9 12 < 2 := by unfold thr9; norm_num
theorem thr10_lt_thr9 : thr9 10 < thr9 9 := by unfold thr9; norm_num
theorem thr11_lt_thr10 : thr9 11 < thr9 10 := by unfold thr9; norm_num
theorem thr12_lt_thr11 : thr9 12 < thr9 11 := by unfold thr9; norm_num
theorem tail9 : (2 / 3) * (thr9 9 + 2) ≤ thr9 9 * (3 / 2) ^ tailT9 9 := by
  unfold thr9 tailT9; norm_num
theorem tail10 : (2 / 3) * (thr9 10 + 2) ≤ thr9 10 * (3 / 2) ^ tailT9 10 := by
  unfold thr9 tailT9; norm_num
theorem tail11 : (2 / 3) * (thr9 11 + 2) ≤ thr9 11 * (3 / 2) ^ tailT9 11 := by
  unfold thr9 tailT9; norm_num
theorem tail12 : (2 / 3) * (thr9 12 + 2) ≤ thr9 12 * (3 / 2) ^ tailT9 12 := by
  unfold thr9 tailT9; norm_num

end CollatzConjecture.QBCdeaPerDelta9
