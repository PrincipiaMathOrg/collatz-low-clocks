import Mathlib
import Collatz.Community.Ledger.Binding566bStage1

/-! Binding566bStage2 for lean-566b4c054855: rational layer over stage1
scaled integers k = 100c. Abstract finite algebra only; coverage/Gamma/
persistence NOT established. Land2: Rat decide stuck in kernel, replaced
by literal entries_eq (integer decide) + norm_num; statements unchanged. -/
namespace Binding566bStage2

open Binding566bStage1

theorem entries_eq : entries = [
    (8, 1, -1892),
    (8, 2, 608),
    (9, 1, -2441),
    (9, 2, 59),
    (9, 3, 2559),
    (10, 2, -490),
    (10, 3, 2010),
    (11, 2, -1039),
    (11, 3, 1461),
    (12, 2, -1588),
    (12, 3, 912),
    (13, 2, -2137),
    (13, 3, 363),
    (14, 3, -186),
    (14, 4, 2314),
    (15, 3, -735),
    (15, 4, 1765),
    (16, 3, -1284),
    (16, 4, 1216),
    (17, 3, -1833),
    (17, 4, 667),
    (18, 3, -2382),
    (18, 4, 118),
    (18, 5, 2618),
    (19, 4, -431),
    (19, 5, 2069),
    (20, 4, -980),
    (20, 5, 1520),
    (21, 4, -1529),
    (21, 5, 971),
    (22, 4, -2078),
    (22, 5, 422),
    (23, 5, -127),
    (23, 6, 2373),
    (24, 5, -676),
    (24, 6, 1824),
    (25, 5, -1225),
    (25, 6, 1275)] := by decide

theorem c_div_s_bounds : ∀ e ∈ entries,
    -2441 / 900 ≤ (e.2.2 : ℚ) / (100 * e.1) ∧
    (e.2.2 : ℚ) / (100 * e.1) ≤ 853 / 300 := by
  intro e he
  rw [entries_eq] at he
  fin_cases he <;> norm_num

theorem c_div_s_min_witness : (9, 1, -2441) ∈ entries ∧
    ((-2441 : ℚ) / (100 * 9)) = -2441 / 900 := by
  constructor <;> [decide; norm_num]

theorem c_div_s_max_witness : (9, 3, 2559) ∈ entries ∧
    ((2559 : ℚ) / (100 * 9)) = 853 / 300 := by
  constructor <;> [decide; norm_num]

theorem sum_c_div_s : (entries.map
    fun e => (e.2.2 : ℚ) / (100 * e.1)).sum = 5445917283 / 2974571600 := by
  rw [entries_eq]; norm_num [List.map_cons, List.sum_cons]

theorem mean_c_div_s : (entries.map
    fun e => (e.2.2 : ℚ) / (100 * e.1)).sum / 38 =
    5445917283 / 113033720800 ∧
    (0 : ℚ) < 5445917283 / 113033720800 ∧
    (5445917283 : ℚ) / 113033720800 < 1 / 20 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [sum_c_div_s]
  norm_num

theorem a_div_s_bounds : ∀ e ∈ entries,
    1 / 9 ≤ (e.2.1 : ℚ) / e.1 ∧ (e.2.1 : ℚ) / e.1 ≤ 1 / 3 := by
  intro e he
  rw [entries_eq] at he
  fin_cases he <;> norm_num

theorem mean_a_div_s : (entries.map
    fun e => (e.2.1 : ℚ) / e.1).sum / 38 = 25040041779 / 113033720800 := by
  rw [entries_eq]; norm_num [List.map_cons, List.sum_cons]

theorem median_c : ((59 : ℚ) / 100 + 118 / 100) / 2 = 177 / 200 := by norm_num

theorem trimmed_means :
    (3894 : ℚ) / (100 * 36) = 649 / 600 ∧
    (3717 : ℚ) / (100 * 34) = 3717 / 3400 ∧
    (3481 : ℚ) / (100 * 32) = 3481 / 3200 ∧
    (3068 : ℚ) / (100 * 28) = 767 / 700 ∧
    1 < (649 : ℚ) / 600 ∧ 1 < (3717 : ℚ) / 3400 ∧
    1 < (3481 : ℚ) / 3200 ∧ 1 < (767 : ℚ) / 700 := by norm_num

theorem cov_s_c : (84925 : ℚ) / (100 * 38) -
    (621 / 38) * (4071 / (100 * 38)) = 699059 / 144400 := by norm_num

theorem var_s : (11175 : ℚ) / 38 - (621 / 38) ^ 2 = 39009 / 1444 := by
  norm_num

theorem slope : (699059 : ℚ) / 144400 / (39009 / 1444) = 699059 / 3900900 ∧
    (699059 : ℚ) / 3900900 < 1 / 5 := by norm_num

theorem cov_a_c : (54088 : ℚ) / (100 * 38) -
    (138 / 38) * (4071 / (100 * 38)) = 746773 / 72200 ∧
    2 * (699059 : ℚ) / 144400 < 746773 / 72200 := by norm_num

end Binding566bStage2
