import Mathlib

/- Signed odd-run deficit, staged abstract core (part lean-29cd43b5b7f5).

The signed shortcut map `T` on integers and the abstract steps named
in the part:

* `T (-1) = -1`, even/odd step formulas, and
  `2 (T u + 1) = u + 2` (even) / `3 (u + 1)` (odd);
* odd-run divisibility identity: `r` consecutive odd steps give
  `2^r (T^[r] u + 1) = 3^r (u + 1)`;
* signed growth bound `|T^[b] u| + 1 <= (3/2)^b (|u| + 1)`;
* geometric deficit envelope: `(a^(e+1) - 1) / (a - 1)` is the sum
  `sum_{i<=e} a^i`, run lengths bounded by `L * a^i` sum to at most
  `L * (a^(e+1) - 1) / (a - 1)`, giving the stated shape with
  `L = 1 + log_2 (|u| + 2)` as an explicit hypothesis.

NOT established here: that actual tower-donor perturbations have run
lengths bounded as hypothesised, the divisibility input for each
physical run, StepOnS receipt identification, and any transfer to
noDivergentOrbit or noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.SignedOddRunCore

/-- Signed shortcut map. -/
def T (u : ℤ) : ℤ := if Even u then u / 2 else (3 * u + 1) / 2

theorem T_neg_one : T (-1) = -1 := by
  norm_num [T]

theorem T_even {u : ℤ} (h : Even u) : T u = u / 2 := by
  simp [T, h]

theorem T_odd {u : ℤ} (h : ¬ Even u) : T u = (3 * u + 1) / 2 := by
  simp [T, h]

/-- Even step, shifted form. -/
theorem two_mul_T_add_one_even {u : ℤ} (h : Even u) :
    2 * (T u + 1) = u + 2 := by
  obtain ⟨k, hk⟩ := h
  rw [T_even ⟨k, hk⟩]
  omega

/-- Odd step, shifted form: the key divisibility step. -/
theorem two_mul_T_add_one_odd {u : ℤ} (h : ¬ Even u) :
    2 * (T u + 1) = 3 * (u + 1) := by
  rw [T_odd h]
  have hodd : Odd u := Int.not_even_iff_odd.mp h
  obtain ⟨k, hk⟩ := hodd
  omega

/-- Odd-run identity: `r` consecutive odd steps. -/
theorem odd_run_identity (u : ℤ) (r : ℕ)
    (h : ∀ j < r, ¬ Even (T^[j] u)) :
    (2 : ℤ) ^ r * (T^[r] u + 1) = 3 ^ r * (u + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
      have ih' := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
      have hstep := two_mul_T_add_one_odd (h r (Nat.lt_succ_self r))
      rw [Function.iterate_succ_apply' T r u]
      have : (2 : ℤ) ^ (r + 1) * (T (T^[r] u) + 1)
          = 3 * ((2 : ℤ) ^ r * (T^[r] u + 1)) := by
        rw [pow_succ]
        linear_combination ((2 : ℤ) ^ r) * hstep
      rw [this, ih']
      ring

/-- One-step signed growth bound, integer form. -/
theorem two_abs_T_le (u : ℤ) : 2 * |T u| ≤ 3 * |u| + 1 := by
  by_cases h : Even u
  · obtain ⟨k, hk⟩ := h
    rw [T_even ⟨k, hk⟩, hk]
    have hdiv : (k + k) / 2 = k := by omega
    rw [hdiv]
    have habs : |(k + k : ℤ)| = 2 * |k| := by
      have h2 : k + k = 2 * k := by ring
      rw [h2, abs_mul]; norm_num
    rw [habs]
    have := abs_nonneg k
    omega
  · rw [T_odd h]
    have hodd : Odd u := Int.not_even_iff_odd.mp h
    obtain ⟨k, hk⟩ := hodd
    have hdiv : (3 * u + 1) / 2 * 2 = 3 * u + 1 := by omega
    have h1 : 2 * |(3 * u + 1) / 2| = |3 * u + 1| := by
      rw [show (2 : ℤ) = |(2 : ℤ)| by norm_num, ← abs_mul]
      congr 1
      norm_num
      omega
    rw [h1]
    calc |3 * u + 1| ≤ |3 * u| + |(1 : ℤ)| := abs_add_le _ _
      _ = 3 * |u| + 1 := by rw [abs_mul]; norm_num

/-- One-step signed growth bound. -/
theorem abs_T_add_one_le (u : ℤ) :
    |(T u : ℝ)| + 1 ≤ (3 / 2) * (|(u : ℝ)| + 1) := by
  have h := two_abs_T_le u
  have h' : (2 : ℝ) * |(T u : ℝ)| ≤ 3 * |(u : ℝ)| + 1 := by
    have hc : ((2 * |T u| : ℤ) : ℝ) ≤ ((3 * |u| + 1 : ℤ) : ℝ) := by
      exact_mod_cast h
    push_cast at hc
    linarith
  linarith

/-- Iterated signed growth bound. -/
theorem abs_iterate_add_one_le (u : ℤ) (b : ℕ) :
    |(T^[b] u : ℝ)| + 1 ≤ (3 / 2) ^ b * (|(u : ℝ)| + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [Function.iterate_succ_apply' T b u]
      calc |(T (T^[b] u) : ℝ)| + 1
          ≤ (3 / 2) * (|(T^[b] u : ℝ)| + 1) := abs_T_add_one_le _
        _ ≤ (3 / 2) * ((3 / 2) ^ b * (|(u : ℝ)| + 1)) := by
            apply mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (3 / 2) ^ (b + 1) * (|(u : ℝ)| + 1) := by
            rw [pow_succ]; ring

/-- Geometric envelope identity. -/
theorem geom_envelope {a : ℝ} (ha : a ≠ 1) (e : ℕ) :
    (∑ i ∈ Finset.range (e + 1), a ^ i) = (a ^ (e + 1) - 1) / (a - 1) :=
  geom_sum_eq ha (e + 1)

/-- Run lengths bounded by `L * a^i` sum to the deficit envelope. -/
theorem deficit_envelope {a L : ℝ} (ha : 1 < a) (e : ℕ)
    (run : ℕ → ℝ) (h : ∀ i ≤ e, run i ≤ L * a ^ i) :
    ∑ i ∈ Finset.range (e + 1), run i
      ≤ L * ((a ^ (e + 1) - 1) / (a - 1)) := by
  calc ∑ i ∈ Finset.range (e + 1), run i
      ≤ ∑ i ∈ Finset.range (e + 1), L * a ^ i := by
        apply Finset.sum_le_sum
        intro i hi
        exact h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    _ = L * ∑ i ∈ Finset.range (e + 1), a ^ i := by
        rw [Finset.mul_sum]
    _ = L * ((a ^ (e + 1) - 1) / (a - 1)) := by
        rw [geom_envelope (ne_of_gt ha)]

/-- The stated bound shape, with `L = 1 + log_2 (|u| + 2)` and the
run-length input as explicit hypotheses. -/
theorem stated_shape {a : ℝ} (ha : 1 < a) (u : ℤ) (b e : ℕ)
    (run : ℕ → ℝ)
    (hrun : ∀ i ≤ e, run i ≤ (1 + Real.logb 2 (|(u : ℝ)| + 2)) * a ^ i)
    (hb : (b : ℝ) ≤ ∑ i ∈ Finset.range (e + 1), run i) :
    (b : ℝ) ≤ (1 + Real.logb 2 (|(u : ℝ)| + 2))
      * ((a ^ (e + 1) - 1) / (a - 1)) :=
  le_trans hb (deficit_envelope ha e run hrun)

/-- Sanity check: `T 5 = 8`, `T 8 = 4`. -/
theorem example_T : T 5 = 8 ∧ T 8 = 4 := by
  norm_num [T]

end CollatzConjecture.SignedOddRunCore
