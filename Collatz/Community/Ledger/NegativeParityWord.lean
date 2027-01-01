import Mathlib

/-!
# Parity words of the negative shortcut fix residues mod `2^t` (n-44e78e9066, shell count)

`F(v) = v/2` (even), `(3v-1)/2` (odd), so that `T(-v) = -F(v)`. If `x, y` share their first `t`
parities under `F`, then `2^t (F^t x - F^t y) = 3^h (x - y)` with `h` the number of odd steps;
hence `x ≡ y (mod 2^t)`: each parity word fixes one residue class mod `2^t`.
-/

namespace CollatzConjecture.NegativeParityWord


open Finset

/-- The negative shortcut on magnitudes. -/
def F (v : ℤ) : ℤ := if v % 2 = 0 then v / 2 else (3 * v - 1) / 2

/-- Number of odd steps among the first `t` iterates. -/
def oddCount (t : ℕ) (x : ℤ) : ℕ := ∑ i ∈ range t, if F^[i] x % 2 = 1 then 1 else 0

theorem one_step {x y : ℤ} (h : x % 2 = y % 2) :
    2 * (F x - F y) = 3 ^ (if x % 2 = 1 then 1 else 0) * (x - y) := by
  rcases Int.emod_two_eq x with hx | hx
  · have hy : y % 2 = 0 := by omega
    simp only [F, hx, hy, if_true, show ¬ ((0 : ℤ) = 1) by norm_num, if_false, pow_zero]
    omega
  · have hy : y % 2 = 1 := by omega
    simp only [F, hx, hy, show ¬ ((1 : ℤ) = 0) by norm_num, if_true, if_false, pow_one]
    omega

theorem oddCount_succ (t : ℕ) (x : ℤ) :
    oddCount (t + 1) x = oddCount t (F x) + (if x % 2 = 1 then 1 else 0) := by
  unfold oddCount
  rw [sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
  rfl

/-- Equal parity words: `2^t (F^t x - F^t y) = 3^h (x - y)`. -/
theorem iterate_diff : ∀ (t : ℕ) (x y : ℤ), (∀ i < t, F^[i] x % 2 = F^[i] y % 2) →
    2 ^ t * (F^[t] x - F^[t] y) = 3 ^ oddCount t x * (x - y)
  | 0, x, y, _ => by simp [oddCount]
  | t + 1, x, y, h => by
    have h0 := h 0 (Nat.succ_pos t)
    simp only [Function.iterate_zero, id] at h0
    have ih := iterate_diff t (F x) (F y) (fun i hi => by
      have := h (i + 1) (by omega)
      simpa only [Function.iterate_succ_apply] using this)
    have h1 := one_step h0
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, oddCount_succ, pow_succ,
      pow_add]
    linear_combination 2 * ih + 3 ^ oddCount t (F x) * h1

/-- Each parity word fixes the residue mod `2^t`. -/
theorem modEq_of_parity {t : ℕ} {x y : ℤ} (h : ∀ i < t, F^[i] x % 2 = F^[i] y % 2) :
    x ≡ y [ZMOD 2 ^ t] := by
  have hd := iterate_diff t x y h
  have h2 : (2 : ℤ) ^ t ∣ 3 ^ oddCount t x * (x - y) := ⟨_, hd.symm⟩
  have hc : IsCoprime ((2 : ℤ) ^ t) (3 ^ oddCount t x) :=
    IsCoprime.pow (by norm_num [Int.isCoprime_iff_gcd_eq_one])
  exact (Int.modEq_iff_dvd.2 (hc.dvd_of_dvd_mul_left h2)).symm

end CollatzConjecture.NegativeParityWord
