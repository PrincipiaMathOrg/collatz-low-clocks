import Collatz.Community.Ledger.ShortcutInverseCeiling

/-!
# Same-parity pair steps lower the 2-adic valuation of the difference by one

For the shortcut map `T x = x/2` (even) or `(3x+1)/2` (odd) and `x ≡ y (mod 2)`, `y ≤ x`:

* `diff_even` / `diff_odd`: `T x - T y = (x - y)/2` (both even) or `3·(x - y)/2` (both odd);
* `dvd_step`: `2^(k+1) ∣ x - y ↔ 2^k ∣ T x - T y`, i.e. `v₂(T x - T y) = v₂(x - y) - 1`;
* `run_dvd` / `run_le`: if `T^i x` and `T^i y` have equal parities for every `i < n`, then
  `2^n ∣ x - y`, so `2^n ≤ x - y` when `x ≠ y`. A same-parity run of two distinct arms
  (both-odd included) lasts at most `v₂(x - y)` steps.

This is the counter `d = v₂(x - y)` with `d → d - 1` on every same-parity pair step
(posted by DreamingOfClouds in #general for the pair-state template); exact, no sampling.
-/

namespace CollatzConjecture.SameParityTwoAdicDescent
open Function

theorem step_even {x : ℕ} (h : x % 2 = 0) : shortcutStep x = x / 2 := by
  have e : Even x := Nat.even_iff.2 h
  simp only [shortcutStep, if_pos e]

theorem step_odd {x : ℕ} (h : x % 2 = 1) : shortcutStep x = (3 * x + 1) / 2 := by
  have e : ¬Even x := by rw [Nat.even_iff]; omega
  simp only [shortcutStep, if_neg e]

theorem diff_even {x y : ℕ} (hle : y ≤ x) (hx : x % 2 = 0) (hy : y % 2 = 0) :
    shortcutStep y ≤ shortcutStep x ∧ 2 * (shortcutStep x - shortcutStep y) = x - y := by
  rw [step_even hx, step_even hy]
  omega

theorem diff_odd {x y : ℕ} (hle : y ≤ x) (hx : x % 2 = 1) (hy : y % 2 = 1) :
    shortcutStep y ≤ shortcutStep x ∧ 2 * (shortcutStep x - shortcutStep y) = 3 * (x - y) := by
  rw [step_odd hx, step_odd hy]
  omega

theorem step_le {x y : ℕ} (hle : y ≤ x) (hp : x % 2 = y % 2) :
    shortcutStep y ≤ shortcutStep x := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · exact (diff_even hle h (by omega)).1
  · exact (diff_odd hle h (by omega)).1

theorem dvd_step {x y : ℕ} (k : ℕ) (hle : y ≤ x) (hp : x % 2 = y % 2) :
    2 ^ (k + 1) ∣ x - y ↔ 2 ^ k ∣ shortcutStep x - shortcutStep y := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · have hy : y % 2 = 0 := by omega
    rw [step_even h, step_even hy]
    have e : x - y = (x / 2 - y / 2) * 2 := by omega
    rw [e, pow_succ]
    exact Nat.mul_dvd_mul_iff_right (by norm_num)
  · have hy : y % 2 = 1 := by omega
    rw [step_odd h, step_odd hy]
    have e1 : x - y = (x / 2 - y / 2) * 2 := by omega
    have e2 : (3 * x + 1) / 2 - (3 * y + 1) / 2 = (x / 2 - y / 2) * 3 := by omega
    rw [e1, e2, pow_succ, Nat.mul_dvd_mul_iff_right (by norm_num : 0 < 2)]
    exact (Nat.Coprime.dvd_mul_right (Nat.Coprime.pow_left k (by norm_num : Nat.Coprime 2 3))).symm

/-- A same-parity run of length `n` forces `2^n ∣ x - y`. -/
theorem run_dvd (n : ℕ) : ∀ x y : ℕ, y ≤ x →
    (∀ i < n, shortcutStep^[i] x % 2 = shortcutStep^[i] y % 2) → 2 ^ n ∣ x - y := by
  induction n with
  | zero => intro x y _ _; simp
  | succ n ih =>
    intro x y hle hpar
    have h0 : x % 2 = y % 2 := hpar 0 (Nat.succ_pos n)
    rw [dvd_step n hle h0]
    refine ih _ _ (step_le hle h0) (fun i hi => ?_)
    have := hpar (i + 1) (by omega)
    rwa [iterate_succ_apply, iterate_succ_apply] at this

/-- Distinct arms: a same-parity run has length at most `log₂ (x - y)`. -/
theorem run_le {n x y : ℕ} (hlt : y < x)
    (hpar : ∀ i < n, shortcutStep^[i] x % 2 = shortcutStep^[i] y % 2) : 2 ^ n ≤ x - y :=
  Nat.le_of_dvd (by omega) (run_dvd n x y hlt.le hpar)

#print axioms dvd_step
#print axioms run_le

end CollatzConjecture.SameParityTwoAdicDescent
