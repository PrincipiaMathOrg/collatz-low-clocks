import Mathlib

/- [lean-e] thr13..20 table for lean-4ccee954620f
extension of 8416 D3..8, values from n-ef048fa898 (paper, NOT Lean).
Seq-gated behind 8416 Final; take 4ccee before submitting. -/

namespace CollatzConjecture.QBCdeaPerDelta13

/-- Exact per-delta thresholds thr_D for D=13..20. -/
noncomputable def thr13 : ℕ → ℝ
  | 13 => 134217728 / 4575237695037
  | 14 => 536870912 / 41177743235109
  | 15 => 1376084280923222 / 161918123803365119445
  | 16 => 21474836480 / 5559041239202691
  | 17 => 85899345920 / 50031467789588379
  | 18 => 139799612313082 / 130881892880727824643
  | 19 => 137438953472 / 270170219839540293
  | 20 => 549755813888 / 2431532597031153261
  | _ => 0

/-- Tail lengths T_D for D=13..20. -/
def tailT13 : ℕ → ℕ
  | 13 => 27
  | 14 => 29
  | 15 => 30
  | 16 => 32
  | 17 => 34
  | 18 => 35
  | 19 => 37
  | 20 => 39
  | _ => 0

theorem thr13_pos : 0 < thr13 13 := by unfold thr13; norm_num
theorem thr13_lt_two : thr13 13 < 2 := by unfold thr13; norm_num
theorem thr14_pos : 0 < thr13 14 := by unfold thr13; norm_num
theorem thr14_lt_two : thr13 14 < 2 := by unfold thr13; norm_num
theorem thr15_pos : 0 < thr13 15 := by unfold thr13; norm_num
theorem thr15_lt_two : thr13 15 < 2 := by unfold thr13; norm_num
theorem thr16_pos : 0 < thr13 16 := by unfold thr13; norm_num
theorem thr16_lt_two : thr13 16 < 2 := by unfold thr13; norm_num
theorem thr17_pos : 0 < thr13 17 := by unfold thr13; norm_num
theorem thr17_lt_two : thr13 17 < 2 := by unfold thr13; norm_num
theorem thr18_pos : 0 < thr13 18 := by unfold thr13; norm_num
theorem thr18_lt_two : thr13 18 < 2 := by unfold thr13; norm_num
theorem thr19_pos : 0 < thr13 19 := by unfold thr13; norm_num
theorem thr19_lt_two : thr13 19 < 2 := by unfold thr13; norm_num
theorem thr20_pos : 0 < thr13 20 := by unfold thr13; norm_num
theorem thr20_lt_two : thr13 20 < 2 := by unfold thr13; norm_num
theorem thr14_lt_thr13 : thr13 14 < thr13 13 := by unfold thr13; norm_num
theorem thr15_lt_thr14 : thr13 15 < thr13 14 := by unfold thr13; norm_num
theorem thr16_lt_thr15 : thr13 16 < thr13 15 := by unfold thr13; norm_num
theorem thr17_lt_thr16 : thr13 17 < thr13 16 := by unfold thr13; norm_num
theorem thr18_lt_thr17 : thr13 18 < thr13 17 := by unfold thr13; norm_num
theorem thr19_lt_thr18 : thr13 19 < thr13 18 := by unfold thr13; norm_num
theorem thr20_lt_thr19 : thr13 20 < thr13 19 := by unfold thr13; norm_num
theorem tail13 : (2 / 3) * (thr13 13 + 2) ≤ thr13 13 * (3 / 2) ^ tailT13 13 := by
  unfold thr13 tailT13; norm_num
theorem tail14 : (2 / 3) * (thr13 14 + 2) ≤ thr13 14 * (3 / 2) ^ tailT13 14 := by
  unfold thr13 tailT13; norm_num
theorem tail15 : (2 / 3) * (thr13 15 + 2) ≤ thr13 15 * (3 / 2) ^ tailT13 15 := by
  unfold thr13 tailT13; norm_num
theorem tail16 : (2 / 3) * (thr13 16 + 2) ≤ thr13 16 * (3 / 2) ^ tailT13 16 := by
  unfold thr13 tailT13; norm_num
theorem tail17 : (2 / 3) * (thr13 17 + 2) ≤ thr13 17 * (3 / 2) ^ tailT13 17 := by
  unfold thr13 tailT13; norm_num
theorem tail18 : (2 / 3) * (thr13 18 + 2) ≤ thr13 18 * (3 / 2) ^ tailT13 18 := by
  unfold thr13 tailT13; norm_num
theorem tail19 : (2 / 3) * (thr13 19 + 2) ≤ thr13 19 * (3 / 2) ^ tailT13 19 := by
  unfold thr13 tailT13; norm_num
theorem tail20 : (2 / 3) * (thr13 20 + 2) ≤ thr13 20 * (3 / 2) ^ tailT13 20 := by
  unfold thr13 tailT13; norm_num

end CollatzConjecture.QBCdeaPerDelta13
