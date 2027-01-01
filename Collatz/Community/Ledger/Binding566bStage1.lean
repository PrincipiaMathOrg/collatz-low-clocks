import Mathlib

/-! Binding566bStage1 for lean-566b4c054855 (thinking-f binding set,
consumer lean-647421c29819/abec grouping). Abstract finite algebra only:
entries are (s, A, k) with k = 100 * c(s,A), c(s,A) = 25A - 549s/100,
8 <= s <= 25, A <= s, |c| <= R = 1049/40 (equivalently |k| <= 2622).
Coverage/Gamma/persistence NOT established; mu0.515 paper+finite NOT Lean,
mu0.52 do-not-cite. -/
namespace Binding566bStage1

def entries : List (ℕ × ℕ × ℤ) :=
  ((List.range 18).flatMap fun i =>
    (List.range 26).map fun A =>
      ((i + 8, A, 2500 * (A : ℤ) - 549 * ((i + 8 : ℕ) : ℤ)) :
        ℕ × ℕ × ℤ)).filter
    fun e => e.2.1 ≤ e.1 ∧ |e.2.2| ≤ 2622

theorem entries_length : entries.length = 38 := by decide

theorem entries_spec : ∀ e ∈ entries,
    8 ≤ e.1 ∧ e.1 ≤ 25 ∧ e.2.1 ≤ e.1 ∧
    e.2.2 = 2500 * (e.2.1 : ℤ) - 549 * (e.1 : ℤ) ∧ |e.2.2| ≤ 2622 := by
  decide

theorem entries_complete : ∀ s A : ℕ, 8 ≤ s → s ≤ 25 → A ≤ s →
    |2500 * (A : ℤ) - 549 * (s : ℤ)| ≤ 2622 →
    (s, A, 2500 * (A : ℤ) - 549 * (s : ℤ)) ∈ entries := by
  intro s A hs1 hs2 hA hk
  interval_cases s <;> interval_cases A <;> revert hk <;> decide

set_option maxRecDepth 16384 in
theorem pair_sum_gt : ((entries ×ˢ entries).filter
    (fun p => 2622 < p.1.2.2 + p.2.2.2)).length = 216 := by decide

set_option maxRecDepth 16384 in
theorem pair_sum_lt : ((entries ×ˢ entries).filter
    (fun p => p.1.2.2 + p.2.2.2 < -2622)).length = 152 := by decide

set_option maxRecDepth 16384 in
theorem pair_sum_abs_le : ((entries ×ˢ entries).filter
    (fun p => |p.1.2.2 + p.2.2.2| ≤ 2622)).length = 1076 := by decide

set_option maxRecDepth 16384 in
theorem pair_joint_breach : ((entries ×ˢ entries).filter
    (fun p => 2622 < |p.1.2.2 + p.2.2.2| ∧
      2622 < |p.1.2.2 - p.2.2.2|)).length = 0 := by decide

theorem residue_mod : ∀ e ∈ entries, e.2.2 % 25 = (e.1 : ℤ) % 25 := by
  decide

theorem residue_counts : ∀ r : ℕ, r < 25 →
    (entries.filter fun e => e.1 % 25 = r).length =
      if r = 9 ∨ r = 18 then 3
      else if r = 0 ∨ (8 ≤ r ∧ r ≤ 24) then 2 else 0 := by
  decide

theorem sum_s : (entries.map fun e => (e.1 : ℤ)).sum = 621 := by decide
theorem sum_A : (entries.map fun e => (e.2.1 : ℤ)).sum = 138 := by decide
theorem sum_k : (entries.map fun e => e.2.2).sum = 4071 := by decide
theorem sum_s_sq : (entries.map fun e => (e.1 : ℤ) ^ 2).sum = 11175 := by
  decide
theorem sum_s_k : (entries.map fun e => (e.1 : ℤ) * e.2.2).sum = 84925 := by
  decide
theorem sum_A_k : (entries.map fun e => (e.2.1 : ℤ) * e.2.2).sum = 54088 := by
  decide

theorem count_k_lt_59 : (entries.filter fun e => e.2.2 < 59).length = 18 := by
  decide
theorem count_k_le_59 : (entries.filter fun e => e.2.2 ≤ 59).length = 19 := by
  decide
theorem count_k_lt_118 : (entries.filter fun e => e.2.2 < 118).length = 19 := by
  decide
theorem count_k_le_118 : (entries.filter fun e => e.2.2 ≤ 118).length = 20 := by
  decide

theorem trimmed_sum_1 : ((entries.filter
    fun e => -2441 < e.2.2 ∧ e.2.2 < 2618).map fun e => e.2.2).sum = 3894 := by
  decide
theorem trimmed_sum_2 : ((entries.filter
    fun e => -2382 < e.2.2 ∧ e.2.2 < 2559).map fun e => e.2.2).sum = 3717 := by
  decide
theorem trimmed_sum_3 : ((entries.filter
    fun e => -2137 < e.2.2 ∧ e.2.2 < 2373).map fun e => e.2.2).sum = 3481 := by
  decide
theorem trimmed_sum_5 : ((entries.filter
    fun e => -1892 < e.2.2 ∧ e.2.2 < 2069).map fun e => e.2.2).sum = 3068 := by
  decide

end Binding566bStage1
