import Mathlib

/-! Unit-v budget ladder (thinking-k a068 slice6, n-a19e5214a3).
Abstract explicit-hypothesis form: Active budget v, AtStock
stock threshold 2^30 * v, Eligible/Changed budget L * v with
2^30 < L as hypothesis (log2 L = 358.850 on paper, not asserted).
Helper-inside: an AtStock hypothesis already quantifies over any
helper c with c % 9 = 1 and stock c < 2^30 * v, so such a helper
supplies no new Q instance. Instantiation from AtStock/Below/
price definitions is the consumer step; Below/Active unproved. -/

namespace BudgetLadder

theorem ladder_strict {L v : ℕ} (hv : 0 < v) (hL : 2 ^ 30 < L) :
    v < 2 ^ 30 * v ∧ 2 ^ 30 * v < L * v := by
  constructor
  · have h : (1 : ℕ) < 2 ^ 30 := by norm_num
    calc v = 1 * v := by ring
      _ < 2 ^ 30 * v := (Nat.mul_lt_mul_right hv).mpr h
  · exact (Nat.mul_lt_mul_right hv).mpr hL

theorem helper_inside {Q : ℕ → Prop} {stockv : ℕ → ℕ}
    {c v : ℕ}
    (hat : ∀ d, d % 9 = 1 → stockv d < 2 ^ 30 * v → Q d)
    (hc9 : c % 9 = 1) (hcstock : stockv c < 2 ^ 30 * v) :
    Q c :=
  hat c hc9 hcstock

/-- Shape-B window, arithmetic core: a budget of v does not reach
the AtStock threshold 2^30 * v, and the threshold does not reach
L * v; the 30-bit jump is exactly the factor 2^30. -/
theorem window_gap {v : ℕ} :
    2 ^ 30 * v = v + (2 ^ 30 - 1) * v := by
  have h : (2 : ℕ) ^ 30 = 1 + (2 ^ 30 - 1) := by norm_num
  conv_lhs => rw [h]
  ring

theorem eligible_gap {L v : ℕ} (hL : 2 ^ 30 ≤ L) :
    L * v = 2 ^ 30 * v + (L - 2 ^ 30) * v := by
  conv_lhs => rw [← Nat.add_sub_cancel' hL]
  ring

theorem threshold_above_budget {v x : ℕ} (hv : 0 < v)
    (hx : x ≤ v) : x < 2 ^ 30 * v := by
  have h := (ladder_strict (L := 2 ^ 30 + 1) hv (by omega)).1
  omega

theorem not_inside_of_not_Q {Q : ℕ → Prop} {stockv : ℕ → ℕ}
    {c v : ℕ}
    (hat : ∀ d, d % 9 = 1 → stockv d < 2 ^ 30 * v → Q d)
    (hc9 : c % 9 = 1) (hQ : ¬ Q c) :
    2 ^ 30 * v ≤ stockv c := by
  by_contra h
  exact hQ (hat c hc9 (Nat.lt_of_not_le h))

theorem atstock_inside_eligible {L v x : ℕ} (hL : 2 ^ 30 ≤ L)
    (hx : x < 2 ^ 30 * v) : x < L * v := by
  have h : 2 ^ 30 * v ≤ L * v := Nat.mul_le_mul_right v hL
  omega

theorem eligible_at_least_double_threshold {L v : ℕ}
    (hL : 2 ^ 31 ≤ L) : 2 * (2 ^ 30 * v) ≤ L * v := by
  have h : (2 : ℕ) * 2 ^ 30 = 2 ^ 31 := by norm_num
  calc 2 * (2 ^ 30 * v) = 2 ^ 31 * v := by rw [← h]; ring
    _ ≤ L * v := Nat.mul_le_mul_right v hL

#print axioms ladder_strict
#print axioms helper_inside
#print axioms not_inside_of_not_Q
#print axioms threshold_above_budget
#print axioms atstock_inside_eligible
#print axioms eligible_at_least_double_threshold

end BudgetLadder
