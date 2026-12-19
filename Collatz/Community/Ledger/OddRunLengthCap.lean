import Collatz.Community.Ledger.OddRunQuotientBound

/-!
Odd-run length cap from a size bound on M
(lean-d companion to OddRunQuotientBound 3c8a092e,
consumer thinking-h Gap46 regime B, think-1e7d7cda75b1,
where regime B has x < 2^68).
(i) 2^n | M and |M| < 2^n imply M = 0.
(ii) Maximal odd run, M != 0, |M| < 2^K imply t + L < K.
(iii) Regime-B instance K = 68: t + L < 68.
Guard: concrete decode identification, Pair/Below and
regime-B closure NOT established; |M| < 2^68 is a
hypothesis here, not derived.
-/

namespace OddRunMInvariance

/-- (i) Divisibility above the size bound forces zero. -/
theorem eq_zero_of_dvd_of_abs_lt {M : ℤ} {n : ℕ}
    (hdvd : (2 : ℤ) ^ n ∣ M)
    (hlt : |M| < (2 : ℤ) ^ n) : M = 0 := by
  by_contra hM
  have hle := pow_two_le_abs_of_dvd hM hdvd
  linarith

/-- (ii) Maximal-run length cap from |M| < 2^K. -/
theorem maximal_run_length_lt_of_abs_lt
    {M : ℤ} {t e L K : ℕ}
    (hL : 0 < L)
    (hrun : ∀ i < L, ∃ B D F : ℤ,
      (2 : ℤ) ^ (t + i) * B
        = 3 ^ (e - i) * (D + 2 ^ (t + i)) + F
      ∧ M = 3 ^ (e - i) * D + F ∧ Odd B)
    (hterm : ∃ B D F : ℤ,
      (2 : ℤ) ^ (t + L) * B
        = 3 ^ (e - L) * (D + 2 ^ (t + L)) + F
      ∧ M = 3 ^ (e - L) * D + F ∧ Even B)
    (hM : M ≠ 0)
    (hlt : |M| < (2 : ℤ) ^ K) :
    t + L < K := by
  have hcap :=
    (maximal_odd_run_quotient_bound hL hrun hterm hM).2
  by_contra hcon
  push_neg at hcon
  have hmono : (2 : ℤ) ^ K ≤ (2 : ℤ) ^ (t + L) :=
    pow_le_pow_right₀ (by norm_num) hcon
  linarith

/-- (iii) Regime-B cap at K = 68. -/
theorem maximal_run_length_lt_68
    {M : ℤ} {t e L : ℕ}
    (hL : 0 < L)
    (hrun : ∀ i < L, ∃ B D F : ℤ,
      (2 : ℤ) ^ (t + i) * B
        = 3 ^ (e - i) * (D + 2 ^ (t + i)) + F
      ∧ M = 3 ^ (e - i) * D + F ∧ Odd B)
    (hterm : ∃ B D F : ℤ,
      (2 : ℤ) ^ (t + L) * B
        = 3 ^ (e - L) * (D + 2 ^ (t + L)) + F
      ∧ M = 3 ^ (e - L) * D + F ∧ Even B)
    (hM : M ≠ 0)
    (hlt : |M| < (2 : ℤ) ^ 68) :
    t + L < 68 :=
  maximal_run_length_lt_of_abs_lt hL hrun hterm hM hlt

#print axioms eq_zero_of_dvd_of_abs_lt
#print axioms maximal_run_length_lt_of_abs_lt
#print axioms maximal_run_length_lt_68

end OddRunMInvariance
