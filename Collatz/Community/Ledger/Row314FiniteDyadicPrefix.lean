import Collatz.Ledger.MixedResiduesMore
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A verified finite row forcing an entire shortcut first-arrival prefix. -/

namespace CollatzConjecture.Row314FiniteDyadicPrefix

open Function
open scoped BigOperators

/-- Arrival at some clock through the stated deadline, including zero. -/
def Hit (H n : ℕ) : Prop := ∃ k ≤ H, shortcutStep^[k] n = 1

private theorem hit_of_double {H n : ℕ} (hit : Hit H (2 * n)) : Hit H n := by
  obtain ⟨k, hk, hx⟩ := hit
  cases k with
  | zero =>
    simp only [iterate_zero_apply] at hx
    omega
  | succ k =>
    have heven : shortcutStep (2 * n) = n := by simp [shortcutStep]
    rw [iterate_succ_apply, heven] at hx
    exact ⟨k, by omega, hx⟩

/-- A positive timeout has a timed-out dyadic multiple in the top octave. -/
theorem missing_octave (H i n : ℕ) (hn : 0 < n) (hni : n ≤ i) (h : ¬ Hit H n) :
    ∃ e : ℕ, 2 ^ e * n ≤ i ∧ i < 2 * (2 ^ e * n) ∧ ¬ Hit H (2 ^ e * n) := by
  by_cases hdouble : 2 * n ≤ i
  · obtain ⟨e, hle, hlt, hmiss⟩ := missing_octave H i (2 * n) (by omega) hdouble
      (fun he => h (hit_of_double he))
    exact ⟨e + 1, by simpa [pow_succ, Nat.mul_assoc] using hle,
      by simpa [pow_succ, Nat.mul_assoc] using hlt,
      by simpa [pow_succ, Nat.mul_assoc] using hmiss⟩
  · exact ⟨0, by simpa using hni, by simpa using Nat.lt_of_not_ge hdouble, by simpa using h⟩
termination_by i - n
decreasing_by omega

/-- The integer kernel estimate on the closed octave, sharp at its upper endpoint. -/
theorem octave_cost {i j : ℕ} (hle : j ≤ i) (hoct : i ≤ 2 * j) :
    (i + j) ^ 8 ≤ 256 * i ^ 5 * j ^ 3 := by
  let x := i - j
  let y := 2 * j - i
  have hi : 2 * x + y = i := by dsimp [x, y]; omega
  have hj : x + y = j := by dsimp [x, y]; omega
  have hsum : i + j = 3 * x + 2 * y := by omega
  calc
    (i + j) ^ 8 = (3 * x + 2 * y) ^ 8 := by rw [hsum]
    _ ≤ 256 * (2 * x + y) ^ 5 * (x + y) ^ 3 := by ring_nf; omega
    _ = 256 * i ^ 5 * j ^ 3 := by rw [hi, hj]

/-- The actual rational E4 matrix entry with the full cubic divisor sum. -/
def entry (i j : ℕ) : ℚ :=
  (i : ℚ) ^ 4 * (ArithmeticFunction.sigma 3 j : ℕ) / ((i : ℚ) + j) ^ 8

theorem entry_floor {i j : ℕ} (hj : 0 < j) (hle : j ≤ i) (hoct : i ≤ 2 * j) :
    1 / (256 * (i : ℚ)) ≤ entry i j := by
  have hσ : j ^ 3 ≤ ArithmeticFunction.sigma 3 j := by
    rw [ArithmeticFunction.sigma_apply]
    exact Finset.single_le_sum (f := fun d : ℕ => d ^ 3) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self j (by omega))
  have hi : 0 < (i : ℚ) := by exact_mod_cast (show 0 < i by omega)
  have hcost : ((i : ℚ) + j) ^ 8 ≤ 256 * (i : ℚ) ^ 5 * (j : ℚ) ^ 3 := by
    exact_mod_cast octave_cost hle hoct
  have hσq : (j : ℚ)^3 ≤ (ArithmeticFunction.sigma 3 j : ℕ) := by exact_mod_cast hσ
  unfold entry
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    1 * ((i : ℚ) + j) ^ 8 ≤ 256 * (i : ℚ) ^ 5 * (j : ℚ) ^ 3 := by simpa using hcost
    _ ≤ 256 * (i : ℚ) ^ 5 * (ArithmeticFunction.sigma 3 j : ℕ) :=
      mul_le_mul_of_nonneg_left hσq (by positivity)
    _ = _ := by ring

/-- Application to any finite set of physically verified columns. The sole analytic input
is an upper bound on all finite positive row sums at this one fixed index. -/
theorem prefix_of_row {i H : ℕ} (s : Finset ℕ) (C : ℝ)
    (rooted : ∀ j ∈ s, 0 < j ∧ Hit H j)
    (row_cap : ∀ z : Finset ℕ, (∀ j ∈ z, 0 < j) → (∑ j ∈ z, (entry i j : ℝ)) ≤ C)
    (close : C - (∑ j ∈ s, (entry i j : ℝ)) < 1 / (256 * (i : ℝ))) :
    ∀ n, 0 < n → n ≤ i → Hit H n := by
  intro n hn hni
  by_contra h
  obtain ⟨e, hle, hlt, hmiss⟩ := missing_octave H i n hn hni h
  let j := 2 ^ e * n
  have hj : 0 < j := by dsimp [j]; positivity
  have hnot : j ∉ s := fun hjmem => hmiss (rooted j hjmem).2
  have hf : 1 / (256 * (i : ℝ)) ≤ (entry i j : ℝ) := by
    have hr := (Rat.cast_le (K := ℝ)).2 (entry_floor hj hle (Nat.le_of_lt hlt))
    push_cast at hr
    exact hr
  have cap := row_cap (insert j s) (by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hj
    · exact (rooted k hk).1)
  rw [Finset.sum_insert hnot] at cap
  linarith

end CollatzConjecture.Row314FiniteDyadicPrefix
