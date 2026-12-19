import Collatz.Community.Ledger.OddRunConcat

/-!
Odd-run exact quotient parity + size bound
(lean-d companion to OddRunConcat 41a3745f,
consumer thinking-h Gap46 regime B, think-1e7d7cda75b1).
(i) Even decode step: M = 2^t * q with q odd.
(ii) Nonzero M divisible by 2^n satisfies 2^n <= |M|.
(iii) Maximal odd run: M = 2^(t+L) * q, q odd, and
M != 0 implies 2^(t+L) <= |M| (run length size cap).
Guard: concrete decode identification, Pair/Below and
regime-B closure NOT established.
-/

namespace OddRunMInvariance

/-- (i) Even B: exact quotient at 2^t is odd. -/
theorem odd_quotient_of_even_decode {B D F : ℤ} {t e : ℕ}
    (h : (2 : ℤ) ^ t * B = 3 ^ e * (D + 2 ^ t) + F)
    (hB : Even B) :
    ∃ q : ℤ, 3 ^ e * D + F = (2 : ℤ) ^ t * q ∧ Odd q := by
  refine ⟨B - 3 ^ e, M_eq h, ?_⟩
  obtain ⟨r, hr⟩ := hB
  have hodd : Odd ((3 : ℤ) ^ e) := Odd.pow (by decide)
  obtain ⟨m, hm⟩ := hodd
  exact ⟨r - m - 1, by linarith [hr, hm]⟩

/-- (ii) Size bound from 2-power divisibility. -/
theorem pow_two_le_abs_of_dvd {M : ℤ} {n : ℕ}
    (hM : M ≠ 0) (hdvd : (2 : ℤ) ^ n ∣ M) :
    (2 : ℤ) ^ n ≤ |M| := by
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
    exact hM hq
  have hpos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
  have habs : |M| = (2 : ℤ) ^ n * |q| := by
    rw [hq, abs_mul, abs_of_pos hpos]
  have hq1 : (1 : ℤ) ≤ |q| := by
    by_cases hqp : 0 < q
    · rw [abs_of_pos hqp]; omega
    · rw [abs_of_nonpos (by omega)]; omega
  calc (2 : ℤ) ^ n = (2 : ℤ) ^ n * 1 := by ring
    _ ≤ (2 : ℤ) ^ n * |q| :=
        mul_le_mul_of_nonneg_left hq1 hpos.le
    _ = |M| := habs.symm

/-- (iii) Maximal run: odd exact quotient + size cap. -/
theorem maximal_odd_run_quotient_bound {M : ℤ} {t e L : ℕ}
    (hL : 0 < L)
    (hrun : ∀ i < L, ∃ B D F : ℤ,
      (2 : ℤ) ^ (t + i) * B
        = 3 ^ (e - i) * (D + 2 ^ (t + i)) + F
      ∧ M = 3 ^ (e - i) * D + F ∧ Odd B)
    (hterm : ∃ B D F : ℤ,
      (2 : ℤ) ^ (t + L) * B
        = 3 ^ (e - L) * (D + 2 ^ (t + L)) + F
      ∧ M = 3 ^ (e - L) * D + F ∧ Even B)
    (hM : M ≠ 0) :
    (∃ q : ℤ, M = (2 : ℤ) ^ (t + L) * q ∧ Odd q)
      ∧ (2 : ℤ) ^ (t + L) ≤ |M| := by
  obtain ⟨B, D, F, hdec, hMeq, hB⟩ := hterm
  obtain ⟨q, hq, hqodd⟩ :=
    odd_quotient_of_even_decode hdec hB
  have hdvd : (2 : ℤ) ^ (t + L) ∣ M :=
    dvd_of_odd_run_decode hL hrun
  exact ⟨⟨q, by rw [hMeq]; exact hq, hqodd⟩,
    pow_two_le_abs_of_dvd hM hdvd⟩

#print axioms odd_quotient_of_even_decode
#print axioms pow_two_le_abs_of_dvd
#print axioms maximal_odd_run_quotient_bound

end OddRunMInvariance
