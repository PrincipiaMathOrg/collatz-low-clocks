import Mathlib
import Collatz.Community.Ledger.OneTwoSieve

/-!
# Arithmetic behind the residue search for cycles with bounded excess valuation

Supporting lemmas for card B02 (cycles whose excess `∑ (e_i - 2)_+` over one lap is at most 2),
in the notation of `OneTwoSieve`: a backward walk `3 * y (j+1) + 1 = 2 ^ e j * y j`.
Nothing here asserts that a search was exhaustive.

* `backward_exponent_parity`: the residue of the target modulo 3 fixes the parity of the exponent;
* `cycle_product_bound`: a closed walk of `N` steps through values `≥ m` has
  `2 ^ S * m ^ N ≤ (3 m + 1) ^ N`;
* `short_cycle`: with all values `≥ 2 ^ 71` a closed walk has more than 200 steps;
* `window_budget`: an initial and a final window of a lap are disjoint when their lengths add up
  to at most the lap length, so their sums add up to at most the sum over the lap.
-/

namespace CollatzConjecture
namespace BudgetSieve

open OneTwoSieve

theorem two_pow_even_mod_three (k : ℕ) : 2 ^ (k + k) % 3 = 1 := by
  rw [← two_mul, pow_mul, Nat.pow_mod]; norm_num

theorem two_pow_odd_mod_three (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num

/-- A backward step of any exponent: the target is prime to 3, and the exponent is even exactly
when the target is `1` modulo 3. -/
theorem backward_exponent_parity (y y' e : ℕ) (h : 3 * y' + 1 = 2 ^ e * y) :
    y % 3 ≠ 0 ∧ (Even e ↔ y % 3 = 1) := by
  have h3 : (2 ^ e % 3 * (y % 3)) % 3 = 1 := by
    rw [← Nat.mul_mod, ← h]; omega
  rcases Nat.even_or_odd e with he | ho
  · obtain ⟨k, rfl⟩ := he
    rw [two_pow_even_mod_three] at h3
    exact ⟨by omega, ⟨fun _ => by omega, fun _ => ⟨k, rfl⟩⟩⟩
  · obtain ⟨k, rfl⟩ := ho
    rw [two_pow_odd_mod_three] at h3
    have h2 : ¬ Even (2 * k + 1) := by
      rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
    exact ⟨by omega, ⟨fun h' => absurd h' h2, fun h' => absurd h' (by omega)⟩⟩

theorem cycle_product_step (y e : ℕ → ℕ) (N m : ℕ)
    (h : ∀ j < N, 3 * y (j + 1) + 1 = 2 ^ e j * y j)
    (hm : ∀ j ≤ N, m ≤ y j) :
    ∀ j ≤ N, 2 ^ expSum e j * y 0 * m ^ j ≤ (3 * m + 1) ^ j * y j := by
  intro j
  induction j with
  | zero => intro _; simp [expSum]
  | succ j ih =>
    intro hj
    have h1 := h j (Nat.lt_of_succ_le hj)
    have h2 := ih (Nat.le_of_succ_le hj)
    have h3 := hm (j + 1) hj
    have h4 : m * (3 * y (j + 1) + 1) ≤ (3 * m + 1) * y (j + 1) := by nlinarith
    rw [expSum_succ]
    calc 2 ^ (expSum e j + e j) * y 0 * m ^ (j + 1)
        = (2 ^ expSum e j * y 0 * m ^ j) * (2 ^ e j * m) := by ring
      _ ≤ ((3 * m + 1) ^ j * y j) * (2 ^ e j * m) := Nat.mul_le_mul_right _ h2
      _ = (3 * m + 1) ^ j * (m * (2 ^ e j * y j)) := by ring
      _ = (3 * m + 1) ^ j * (m * (3 * y (j + 1) + 1)) := by rw [h1]
      _ ≤ (3 * m + 1) ^ j * ((3 * m + 1) * y (j + 1)) := Nat.mul_le_mul_left _ h4
      _ = (3 * m + 1) ^ (j + 1) * y (j + 1) := by ring

/-- A closed walk of `N` steps through values `≥ m`: `2 ^ S * m ^ N ≤ (3 m + 1) ^ N`. -/
theorem cycle_product_bound (y e : ℕ → ℕ) (N m : ℕ)
    (h : ∀ j < N, 3 * y (j + 1) + 1 = 2 ^ e j * y j)
    (hm : ∀ j ≤ N, m ≤ y j) (hcyc : y N = y 0) (hpos : 0 < y 0) :
    2 ^ expSum e N * m ^ N ≤ (3 * m + 1) ^ N := by
  have h1 := cycle_product_step y e N m h hm N le_rfl
  rw [hcyc] at h1
  have h2 : (2 ^ expSum e N * m ^ N) * y 0 ≤ (3 * m + 1) ^ N * y 0 := by
    calc (2 ^ expSum e N * m ^ N) * y 0 = 2 ^ expSum e N * y 0 * m ^ N := by ring
      _ ≤ (3 * m + 1) ^ N * y 0 := h1
  exact Nat.le_of_mul_le_mul_right h2 hpos

/-- Finite check: for `1 ≤ K ≤ 200` no power of two lies in `(3^K, 3^K (1 + 1/(3·2^71))^K]`. -/
theorem short_cycle_arith : ∀ K < 201, 0 < K → ∀ S < 401, 3 ^ K < 2 ^ S →
    (3 * 2 ^ 71 + 1) ^ K < 2 ^ S * (2 ^ 71) ^ K := by
  decide +kernel

/-- A closed walk all of whose values are at least `2 ^ 71` has more than 200 steps. -/
theorem short_cycle (y e : ℕ → ℕ) (N : ℕ) (hN : 0 < N)
    (h : ∀ j < N, 3 * y (j + 1) + 1 = 2 ^ e j * y j)
    (hm : ∀ j ≤ N, 2 ^ 71 ≤ y j) (hcyc : y N = y 0) : 200 < N := by
  by_contra hcon
  have hN' : N < 201 := by omega
  have hpos : 0 < y 0 := lt_of_lt_of_le (by positivity) (hm 0 (Nat.zero_le _))
  have hslope := backward_slope y e N hN h (le_of_eq hcyc.symm)
  have hprod := cycle_product_bound y e N (2 ^ 71) h hm hcyc hpos
  by_cases hS : expSum e N < 401
  · exact absurd hprod (not_le.mpr (short_cycle_arith N hN' hN (expSum e N) hS hslope))
  · have h4 : (3 * 2 ^ 71 + 1 : ℕ) ^ N ≤ (4 * 2 ^ 71) ^ N := Nat.pow_le_pow_left (by norm_num) N
    have h5 : (4 * 2 ^ 71 : ℕ) ^ N = 2 ^ (2 * N) * (2 ^ 71) ^ N := by
      rw [mul_pow, pow_mul]; norm_num
    have h6 : (2 : ℕ) ^ (2 * N) < 2 ^ expSum e N := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h7 : 0 < ((2 : ℕ) ^ 71) ^ N := by positivity
    have h8 : 2 ^ (2 * N) * (2 ^ 71) ^ N < 2 ^ expSum e N * (2 ^ 71) ^ N :=
      Nat.mul_lt_mul_of_pos_right h6 h7
    exact absurd hprod (not_le.mpr (lt_of_le_of_lt (h4.trans (le_of_eq h5)) h8))

/-- Two windows of a lap, the first `a` and the last `b` steps, are disjoint when `a + b ≤ K`. -/
theorem window_budget (g : ℕ → ℕ) (a b K : ℕ) (h : a + b ≤ K) :
    ∑ i ∈ Finset.range a, g i + ∑ i ∈ Finset.Ico (K - b) K, g i ≤ ∑ i ∈ Finset.range K, g i := by
  have h1 : Disjoint (Finset.range a) (Finset.Ico (K - b) K) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Ico] at hi'
    omega
  rw [← Finset.sum_union h1]
  apply Finset.sum_le_sum_of_subset
  intro i hi
  simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hi ⊢
  omega

end BudgetSieve
end CollatzConjecture
