import Mathlib
import Collatz.Community.Ledger.SignedOddRunCore

/- Signed odd-run bound, second staged slice (part lean-29cd43b5b7f5).

Deepens SignedOddRunCore: an odd run of length `r` starting at `u`
forces `2^r` to divide `u + 1` (from
`2^r (T^[r] u + 1) = 3^r (u + 1)` and coprimality of `2^r, 3^r`),
hence `2^r <= |u + 1|` whenever `u != -1`.  So a single odd run has
length at most `log_2 |u + 1|`: long odd runs need exponentially
large starting displacement from `-1`.  Also: an even step at most
halves the displacement scale, `2 |T u + 1| <= |u| + 2`.

NOT established here: the multi-run bookkeeping for actual
tower-donor perturbations, StepOnS identification, and any transfer
to noDivergentOrbit or noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.SignedOddRunBoundCore

open CollatzConjecture.SignedOddRunCore

/-- Odd run forces `2^r ∣ u + 1`. -/
theorem odd_run_dvd (u : ℤ) (r : ℕ)
    (h : ∀ j < r, ¬ Even (T^[j] u)) :
    (2 : ℤ) ^ r ∣ u + 1 := by
  have hid := odd_run_identity u r h
  have hdvd : (2 : ℤ) ^ r ∣ 3 ^ r * (u + 1) := by
    rw [← hid]
    exact Dvd.intro _ rfl
  have hcop : IsCoprime ((2 : ℤ) ^ r) ((3 : ℤ) ^ r) := by
    have h23 : IsCoprime (2 : ℤ) 3 := by norm_num [IsCoprime]
    exact (h23.pow_left).pow_right
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- Odd-run length bound: `2^r <= |u + 1|` for `u != -1`. -/
theorem odd_run_pow_le (u : ℤ) (r : ℕ) (hu : u ≠ -1)
    (h : ∀ j < r, ¬ Even (T^[j] u)) :
    (2 : ℤ) ^ r ≤ |u + 1| := by
  obtain ⟨k, hk⟩ := odd_run_dvd u r h
  have hk0 : k ≠ 0 := by
    intro hk0
    apply hu
    rw [hk0, mul_zero] at hk
    linarith
  have habs : |u + 1| = (2 : ℤ) ^ r * |k| := by
    rw [hk, abs_mul, abs_pow]
    norm_num
  rw [habs]
  have hpow : (0 : ℤ) < 2 ^ r := by positivity
  have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
  nlinarith [hpow, hk1]

/-- Contrapositive form: displacement below `2^r` excludes an
odd run of length `r`. -/
theorem no_long_odd_run (u : ℤ) (r : ℕ) (hu : u ≠ -1)
    (hsmall : |u + 1| < (2 : ℤ) ^ r) :
    ¬ ∀ j < r, ¬ Even (T^[j] u) := by
  intro h
  exact absurd (odd_run_pow_le u r hu h) (not_le.mpr hsmall)

/-- Even step at most halves the displacement scale. -/
theorem even_step_displacement {u : ℤ} (h : Even u) :
    2 * |T u + 1| ≤ |u| + 2 := by
  have hid := two_mul_T_add_one_even h
  have h1 : 2 * |T u + 1| = |u + 2| := by
    rw [← hid, abs_mul]
    norm_num
  rw [h1]
  calc |u + 2| ≤ |u| + |(2 : ℤ)| := abs_add_le _ _
    _ = |u| + 2 := by norm_num

/-- Sanity check: `u = 7` has odd run `7, 11, 17` then `26` even;
`2^3 = 8 = |7 + 1|`, the bound is tight. -/
theorem example_tight : (2 : ℤ) ^ 3 ≤ |(7 : ℤ) + 1| ∧ T 7 = 11
    ∧ T 11 = 17 ∧ T 17 = 26 := by
  norm_num [T]

end CollatzConjecture.SignedOddRunBoundCore
