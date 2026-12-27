import Mathlib
import Collatz.Community.Ledger.Binding566bStage1

/-! Binding7082Stage1 for lean-7082efdb72e6 (thinking-f binding set,
consumer lean-647421c29819/abec grouping). Scaled integers k = 100 * c,
c(s,A) = 25A - 549s/100, entries from Binding566bStage1 (38 entries,
|c| <= 1049/40). Abstract finite algebra only: coverage/Gamma/persistence
NOT established; mu0.515 paper+finite NOT Lean, mu0.52 do-not-cite.
Winsor m means clip m smallest/largest k to the next retained value.
Window bounds are anchored at an entry k (interval [k, k+w]). -/
set_option maxRecDepth 262144

namespace Binding7082Stage1

open Binding566bStage1

/-- Per-s (count, pos, neg, range, sum k) for s = 8..25. -/
theorem per_s_table : (List.range 18).map (fun i =>
    let s := i + 8
    let es := entries.filter (fun e => e.1 = s)
    (es.length,
     (es.filter (fun e => 0 < e.2.2)).length,
     (es.filter (fun e => e.2.2 < 0)).length,
     (es.map (fun e => e.2.2)).foldl max (-100000)
       - (es.map (fun e => e.2.2)).foldl min 100000,
     (es.map (fun e => e.2.2)).sum)) =
    [(2,1,1,2500,-1284),(3,2,1,5000,177),(2,1,1,2500,1520),
     (2,1,1,2500,422),(2,1,1,2500,-676),(2,1,1,2500,-1774),
     (2,1,1,2500,2128),(2,1,1,2500,1030),(2,1,1,2500,-68),
     (2,1,1,2500,-1166),(3,2,1,5000,354),(2,1,1,2500,1638),
     (2,1,1,2500,540),(2,1,1,2500,-558),(2,1,1,2500,-1656),
     (2,1,1,2500,2246),(2,1,1,2500,1148),(2,1,1,2500,50)] := by decide

theorem per_s_sum_pos_count : ((List.range 18).filter (fun i =>
    0 < ((entries.filter (fun e => e.1 = i + 8)).map
      (fun e => e.2.2)).sum)).length = 11 := by decide

theorem sum_abs_k : (entries.map (fun e => |e.2.2|)).sum = 50177 := by
  decide

/-- sum |c - 177/200| = 50059/100, scaled: sum |2k - 177| = 100118. -/
theorem l1_median_scaled :
    (entries.map (fun e => |2 * e.2.2 - 177|)).sum = 100118 := by decide

/-- sum |c - mean| = 50059/100 with mean = 4071/3800,
scaled: sum |38k - 4071| = 1902242 = 38 * 50059. -/
theorem l1_mean_scaled :
    (entries.map (fun e => |38 * e.2.2 - 4071|)).sum = 1902242 := by decide

/-- Sorted k values, a permutation of the entry k values. -/
def sortedK : List ℤ :=
  [-2441,-2382,-2137,-2078,-1892,-1833,-1588,-1529,-1284,-1225,-1039,
   -980,-735,-676,-490,-431,-186,-127,59,118,363,422,608,667,912,971,
   1216,1275,1461,1520,1765,1824,2010,2069,2314,2373,2559,2618]

theorem sortedK_perm : List.Perm sortedK (entries.map (fun e => e.2.2)) := by decide

theorem sortedK_sorted : sortedK.Pairwise (· ≤ ·) := by decide

/-- Winsor clip sums (k scale): m = 0,1 give 4071; m = 2,3 give 4189;
m = 4,5 give 3953. Hence winsor means 4071/3800, 4189/3800, 3953/3800. -/
theorem winsor_sums :
    sortedK.sum = 4071 ∧
    sortedK.sum - (-2441) - 2618 + (-2382) + 2559 = 4071 ∧
    sortedK.sum - (-2441) - (-2382) - 2618 - 2559
      + 2 * (-2137) + 2 * 2373 = 4189 ∧
    sortedK.sum - (-2441) - (-2382) - (-2137) - 2618 - 2559 - 2373
      + 3 * (-2078) + 3 * 2314 = 4189 ∧
    sortedK.sum - (-2441) - (-2382) - (-2137) - (-2078)
      - 2618 - 2559 - 2373 - 2314 + 4 * (-1892) + 4 * 2069 = 3953 ∧
    sortedK.sum - (-2441) - (-2382) - (-2137) - (-2078) - (-1892)
      - 2618 - 2559 - 2373 - 2314 - 2069
      + 5 * (-1833) + 5 * 2010 = 3953 := by decide

/-- Shift (s, A, k) -> (s+9, A+2, k+59) maps the s <= 16 half into
entries, and the inverse maps the s >= 17 half back. -/
theorem shift_forward : ∀ e ∈ entries, e.1 ≤ 16 →
    (e.1 + 9, e.2.1 + 2, e.2.2 + 59) ∈ entries := by decide

theorem shift_backward : ∀ e ∈ entries, 17 ≤ e.1 →
    (e.1 - 9, e.2.1 - 2, e.2.2 - 59) ∈ entries := by decide

theorem shift_injective : ∀ e ∈ entries, ∀ f ∈ entries,
    (e.1 + 9, e.2.1 + 2, e.2.2 + 59) = (f.1 + 9, f.2.1 + 2, f.2.2 + 59) →
    e = f := by decide

theorem half_counts_sums_signs :
    (entries.filter (fun e => e.1 ≤ 16)).length = 19 ∧
    (entries.filter (fun e => 17 ≤ e.1)).length = 19 ∧
    ((entries.filter (fun e => e.1 ≤ 16)).map (fun e => e.2.2)).sum
      = 1475 ∧
    ((entries.filter (fun e => 17 ≤ e.1)).map (fun e => e.2.2)).sum
      = 2596 ∧
    ((entries.filter (fun e => e.1 ≤ 16 ∧ 0 < e.2.2)).length = 10 ∧
     (entries.filter (fun e => e.1 ≤ 16 ∧ e.2.2 < 0)).length = 9) ∧
    ((entries.filter (fun e => 17 ≤ e.1 ∧ 0 < e.2.2)).length = 10 ∧
     (entries.filter (fun e => 17 ≤ e.1 ∧ e.2.2 < 0)).length = 9) := by
  decide

theorem pair_sum_sign :
    ((entries ×ˢ entries).filter
      (fun p => 0 < p.1.2.2 + p.2.2.2)).length = 762 ∧
    ((entries ×ˢ entries).filter
      (fun p => p.1.2.2 + p.2.2.2 = 0)).length = 0 ∧
    ((entries ×ˢ entries).filter
      (fun p => p.1.2.2 + p.2.2.2 < 0)).length = 682 := by decide

/- Anchored window maxima: at most 4 entries in any [k, k+500]
(c-width 5), 8 in [k, k+1000] (c-width 10), 10 in [k, k+1311]
(c-width <= R/2 = 1049/80), anchored at an entry k; bounds attained. -/
theorem window_bounds : ∀ e ∈ entries,
    (entries.filter (fun f => e.2.2 ≤ f.2.2 ∧ f.2.2 ≤ e.2.2 + 500)).length
      ≤ 4 ∧
    (entries.filter (fun f => e.2.2 ≤ f.2.2 ∧ f.2.2 ≤ e.2.2 + 1000)).length
      ≤ 8 ∧
    (entries.filter (fun f => e.2.2 ≤ f.2.2 ∧ f.2.2 ≤ e.2.2 + 1311)).length
      ≤ 10 := by decide

theorem window_attained :
    (entries.filter (fun f => -2441 ≤ f.2.2 ∧ f.2.2 ≤ -2441 + 500)).length
      = 4 ∧
    (entries.filter (fun f => -2441 ≤ f.2.2 ∧ f.2.2 ≤ -2441 + 1000)).length
      = 8 ∧
    (entries.filter (fun f => -2441 ≤ f.2.2 ∧ f.2.2 ≤ -2441 + 1311)).length
      = 10 := by decide

theorem abs_tail_counts :
    (entries.filter (fun e => 1000 ≤ |e.2.2|)).length = 23 ∧
    (entries.filter (fun e => 1500 ≤ |e.2.2|)).length = 17 ∧
    (entries.filter (fun e => 2000 ≤ |e.2.2|)).length = 10 ∧
    23 * 1000 ≤ 50177 ∧ 17 * 1500 ≤ 50177 ∧ 10 * 2000 ≤ 50177 := by
  decide

/-- A-strata (count, pos, sum k) for A = 1..6. -/
theorem a_strata_table : (List.range 6).map (fun i =>
    let es := entries.filter (fun e => e.2.1 = i + 1)
    (es.length, (es.filter (fun e => 0 < e.2.2)).length,
     (es.map (fun e => e.2.2)).sum)) =
    [(2,0,-4333),(6,2,-4587),(10,5,885),(9,5,1062),(8,5,5572),
     (3,3,5472)] := by decide

end Binding7082Stage1
