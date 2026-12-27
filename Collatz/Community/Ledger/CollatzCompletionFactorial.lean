import Collatz.Community.Ledger.Row314CompletionExponentCriterion
import Collatz.Community.Ledger.CollatzRay29ClockWitness
import Mathlib.Data.Nat.Factorial.Basic

namespace CollatzConjecture.CollatzCompletionFactorial

open CollatzSequentialRay (ray29 state event)
open CollatzCompletionExponent (Model ones)
open Row314RayFirstFailureCriteria (Goals)
open CoefficientForms (shortcut)

private theorem sameStep (n : ℕ) : shortcut n = shortcutStep n := by
  simp only [CoefficientForms.shortcut, shortcutStep, Nat.even_iff]

private theorem shrink (x : ℕ) : x ≤ 2 * shortcutStep x := by
  simp only [shortcutStep, Nat.even_iff]
  split <;> omega

/-- A prospective size bound which stops accumulating as soon as the orbit hits 1. -/
private def potential : ℕ → ℕ → ℕ
  | 0, x => x
  | s + 1, x => if x = 1 then 1 else 2 * potential s (shortcutStep x)

private theorem potential_one (s : ℕ) : potential s 1 = 1 := by
  cases s <;> simp [potential]

private theorem longer (s x : ℕ) : potential s x ≤ potential (s+1) x := by
  induction s generalizing x with
  | zero =>
    by_cases one : x = 1
    · simp [one, potential]
    · simpa [potential, one] using shrink x
  | succ s ih =>
    by_cases one : x = 1
    · simp [one, potential]
    · simp only [potential, ite_eq_right one]
      exact Nat.mul_le_mul_left 2 (ih _)

private theorem dominates (s x : ℕ) : x ≤ potential s x := by
  induction s with
  | zero => exact le_rfl
  | succ s ih => exact ih.trans (longer s x)

private theorem propagate (s x : ℕ) : potential s x ≤ 2 * potential s (shortcut x) := by
  rw [sameStep]
  cases s with
  | zero => exact shrink x
  | succ s =>
    by_cases one : x = 1
    · subst x
      rw [potential_one]
      have step : shortcutStep 1 = 2 := by decide
      rw [step]
      have := dominates (s+1) 2
      omega
    · rw [potential, ite_eq_right one]
      exact Nat.mul_le_mul_left 2 (longer s _)

private theorem potential_exact (s x : ℕ) (large : 2^s < x) :
    potential s x = 2^s * (shortcutStep^[s] x) := by
  induction s generalizing x with
  | zero => simp [potential]
  | succ s ih =>
    have two : 0 < 2^s := Nat.two_pow_pos s
    rw [pow_succ] at large
    have half := shrink x
    rw [potential, ite_eq_right (by omega : x ≠ 1), ih _ (by omega),
        Function.iterate_succ_apply, pow_succ]
    ring

private theorem ray_capacity (i : ℕ) :
    (2^24 * 3^25)*(i+1) ≤ potential 24 (ray29 i) := by
  have above : 2^24 < ray29 i := by unfold ray29; norm_num; omega
  have addr : ray29 i = 5004055690642 + 2^24*(177147*i) := by
    unfold ray29; norm_num; omega
  have base : shortcutStep^[24] 5004055690642 = 1426592066453 := by decide +kernel
  have slope : shortcutSlope 24 5004055690642 * 177147 = 3^25 := by decide +kernel
  rw [potential_exact _ _ above, addr, shortcutIterate_add_pow, base, ←Nat.mul_assoc, slope]
  norm_num
  omega

private def cost (i : ℕ) := (2^24 * 3^25)^i * i.factorial

private theorem next_cost (i : ℕ) : cost (i+1) = cost i * ((2^24 * 3^25)*(i+1)) := by
  simp only [cost, pow_succ, Nat.factorial_succ]
  ring

private theorem state_budget (h : ℕ) :
    cost (state ray29 h).1 ≤ 2^h ∧
    cost ((state ray29 h).1+1) ≤ 2^h * potential 24 (state ray29 h).2 := by
  induction h with
  | zero =>
    constructor
    · decide
    · simpa [state, cost] using ray_capacity 0
  | succ h ih =>
    let i := (state ray29 h).1
    let x := (state ray29 h).2
    have carry : cost (i+1) ≤ 2^(h+1) * potential 24 (shortcut x) := by
      calc
        cost (i+1) ≤ 2^h * potential 24 x := ih.2
        _ ≤ 2^h * (2 * potential 24 (shortcut x)) :=
          Nat.mul_le_mul_left _ (propagate 24 x)
        _ = _ := by rw [pow_succ]; ring
    by_cases hit : shortcut x = 1
    · have stepped : state ray29 (h+1) = (i+1, ray29 (i+1)) := ite_eq_left hit
      rw [stepped]
      rw [hit, potential_one, Nat.mul_one] at carry
      exact ⟨carry, (next_cost (i+1)) ▸ Nat.mul_le_mul carry (ray_capacity (i+1))⟩
    · have stepped : state ray29 (h+1) = (i, shortcut x) := ite_eq_right hit
      rw [stepped]
      exact ⟨ih.1.trans (Nat.pow_le_pow_right (by decide) (by omega)), carry⟩

private theorem count_index {E : ℕ} (m : Model ray29 E) (h : ℕ) :
    (List.range (h+1)).countP E.testBit = (state ray29 h).1 := by
  induction h with
  | zero => simp [state, m.1]
  | succ h ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases e : event ray29 h
    · have ce : shortcut (state ray29 h).2 = 1 := e
      simp [state, ce, (m.2 h).mpr e]
    · have ce : shortcut (state ray29 h).2 ≠ 1 := e
      have no := Bool.eq_false_iff.mpr (fun bit => e ((m.2 h).mp bit))
      simp [state, ce, no]

/-- Every finite completion exponent pays the physical first-24-step size of
each completed buyer. The first known completion also forces strict positivity. -/
theorem lower {E : ℕ} (model : Model ray29 E) :
    0 < E ∧ (2^24 * 3^25)^(ones E) * (ones E).factorial ≤ E := by
  have ev : event ray29 (0+257) :=
    CollatzRay29ClockWitness.ray29_first_forty_three.2.1
  have ne : E ≠ 0 := by
    intro zero
    have bit := (model.2 _).mpr ev
    simp [zero] at bit
  have idx : ones E = (state ray29 E.log2).1 := count_index model _
  exact ⟨Nat.pos_of_ne_zero ne, idx ▸ (state_budget E.log2).1.trans (Nat.log2_self_le ne)⟩

/-- An upper estimate below the physical factorial lower bound rules out a
first failure and proves both original criteria. -/
theorem goals_of_small
    (small : ∀ E, Model ray29 E → E < (2^24 * 3^25)^(ones E) * (ones E).factorial) :
    Goals := by
  apply Row314CompletionExponentCriterion.goals_iff_no_exponent.mpr
  rintro ⟨E, model⟩
  exact (Nat.not_lt_of_ge (lower model).2) (small E model)

#print axioms lower
#print axioms goals_of_small
end CollatzConjecture.CollatzCompletionFactorial
