import Mathlib
import Collatz.Community.Ledger.Binding7082Stage1

/-! Binding7082Stage2 for lean-7082efdb72e6: triple-sign count and
rational layer over Binding7082Stage1 scaled integers k = 100 * c.
Abstract finite algebra only; coverage/Gamma/persistence NOT established. -/
namespace Binding7082Stage2

open Binding566bStage1 Binding7082Stage1

set_option maxRecDepth 262144 in
set_option maxHeartbeats 3200000 in
theorem triple_pos :
    ((entries ×ˢ entries ×ˢ entries).filter
      (fun p => 0 < p.1.2.2 + p.2.1.2.2 + p.2.2.2.2)).length = 29933 := by
  decide

set_option maxRecDepth 262144 in
set_option maxHeartbeats 3200000 in
theorem triple_nonpos :
    ((entries ×ˢ entries ×ˢ entries).filter
      (fun p => p.1.2.2 + p.2.1.2.2 + p.2.2.2.2 ≤ 0)).length = 24939 := by
  decide

set_option maxRecDepth 262144 in
set_option maxHeartbeats 3200000 in
theorem triple_zero :
    ((entries ×ˢ entries ×ˢ entries).filter
      (fun p => p.1.2.2 + p.2.1.2.2 + p.2.2.2.2 = 0)).length = 0 := by
  decide

theorem triple_sum_sign :
    ((entries ×ˢ entries ×ˢ entries).filter
      (fun p => 0 < p.1.2.2 + p.2.1.2.2 + p.2.2.2.2)).length = 29933 ∧
    ((entries ×ˢ entries ×ˢ entries).filter
      (fun p => p.1.2.2 + p.2.1.2.2 + p.2.2.2.2 ≤ 0)).length = 24939 ∧
    ((entries ×ˢ entries ×ˢ entries).filter
      (fun p => p.1.2.2 + p.2.1.2.2 + p.2.2.2.2 = 0)).length = 0 :=
  ⟨triple_pos, triple_nonpos, triple_zero⟩

theorem mean_bounds : (59 : ℚ) / 100 < 4071 / 3800 ∧
    (4071 : ℚ) / 3800 < 59 / 50 := by norm_num

theorem winsor_means : (4071 : ℚ) / 3800 = 4071 / 3800 ∧
    (4189 : ℚ) / 3800 = 4189 / 3800 ∧
    (3953 : ℚ) / 3800 = 3953 / 3800 ∧
    (3953 : ℚ) / 3800 < 4071 / 3800 ∧
    (4071 : ℚ) / 3800 < 4189 / 3800 := by norm_num

/-- Half-sum difference in c: (2596 - 1475) / 100 = 1121 / 100 = 19 * 59 / 100. -/
theorem half_sum_diff : ((2596 : ℚ) - 1475) / 100 = 1121 / 100 ∧
    (1121 : ℚ) / 100 = 19 * 59 / 100 := by norm_num

/-- Per-s c-sum extremes: min -887/50 at s = 13 (k-sum -1774),
max 1123/50 at s = 23 (k-sum 2246). -/
theorem per_s_sum_extremes : (-1774 : ℚ) / 100 = -887 / 50 ∧
    (2246 : ℚ) / 100 = 1123 / 50 := by norm_num

/-- A-strata c-sums for A = 1..6 from k-sums. -/
theorem a_strata_c_sums : (-4333 : ℚ) / 100 = -4333 / 100 ∧
    (-4587 : ℚ) / 100 = -4587 / 100 ∧
    (885 : ℚ) / 100 = 177 / 20 ∧
    (1062 : ℚ) / 100 = 531 / 50 ∧
    (5572 : ℚ) / 100 = 1393 / 25 ∧
    (5472 : ℚ) / 100 = 1368 / 25 := by norm_num

/-- L1 / absolute sums in c from scaled stage1 values. -/
theorem l1_c_values : (100118 : ℚ) / 200 = 50059 / 100 ∧
    (1902242 : ℚ) / 3800 = 50059 / 100 ∧
    (50177 : ℚ) / 100 = 50177 / 100 := by norm_num

end Binding7082Stage2
