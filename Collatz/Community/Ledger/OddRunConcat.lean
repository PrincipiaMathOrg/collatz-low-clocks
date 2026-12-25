import Collatz.Community.Ledger.OddRunExactValuation

/-!
Odd-run prefix + concatenation assembly
(lean-d companion to OddRunExactValuation 668b40a8,
consumer thinking-h Gap46 regime B, think-1e7d7cda75b1).
(i) Prefix: a length-L odd decode run gives
2^(t+k) | M for every 0 < k <= L.
(ii) Concatenation: runs of lengths L1, L2 starting at
t and t+L1 compose to 2^(t+L1+L2) | M.
(iii) Maximal two-run: concatenation followed by an
even decode step pins exact exponent t+L1+L2.
Guard: concrete decode identification, Pair/Below and
regime-B closure NOT established.
-/

namespace OddRunMInvariance

/-- (i) Prefix divisibility of an odd decode run. -/
theorem dvd_of_odd_run_prefix {M : ℤ} {t e L k : ℕ}
    (hk : 0 < k) (hkL : k ≤ L)
    (hrun : ∀ i < L, ∃ B D F : ℤ,
      (2 : ℤ) ^ (t + i) * B
        = 3 ^ (e - i) * (D + 2 ^ (t + i)) + F
      ∧ M = 3 ^ (e - i) * D + F ∧ Odd B) :
    (2 : ℤ) ^ (t + k) ∣ M :=
  dvd_of_odd_run_decode hk
    (fun i hi => hrun i (lt_of_lt_of_le hi hkL))

/-- (ii) Concatenation of two odd decode runs. -/
theorem dvd_of_two_odd_runs {M : ℤ} {t e L1 L2 : ℕ}
    (h1 : 0 < L1) (h2 : 0 < L2)
    (hrun1 : ∀ i < L1, ∃ B D F : ℤ,
      (2 : ℤ) ^ (t + i) * B
        = 3 ^ (e - i) * (D + 2 ^ (t + i)) + F
      ∧ M = 3 ^ (e - i) * D + F ∧ Odd B)
    (hrun2 : ∀ j < L2, ∃ B D F : ℤ,
      (2 : ℤ) ^ (t + L1 + j) * B
        = 3 ^ (e - L1 - j) * (D + 2 ^ (t + L1 + j)) + F
      ∧ M = 3 ^ (e - L1 - j) * D + F ∧ Odd B) :
    (2 : ℤ) ^ (t + L1 + L2) ∣ M := by
  have hpos : 0 < L1 + L2 := by omega
  have h := dvd_of_odd_run_decode (t := t) (e := e)
    (L := L1 + L2) hpos (fun i hi => by
      by_cases hi1 : i < L1
      · exact hrun1 i hi1
      · obtain ⟨B, D, F, hdec, hM, hB⟩ :=
          hrun2 (i - L1) (by omega)
        have ht : t + L1 + (i - L1) = t + i := by omega
        have he : e - L1 - (i - L1) = e - i := by omega
        rw [ht] at hdec
        rw [he] at hdec hM
        exact ⟨B, D, F, hdec, hM, hB⟩)
  have hsum : t + (L1 + L2) = t + L1 + L2 := by ring
  rw [hsum] at h
  exact h

/-- (iii) Maximal two-run exact exponent. -/
theorem maximal_two_odd_runs {M : ℤ} {t e L1 L2 : ℕ}
    (h1 : 0 < L1) (h2 : 0 < L2)
    (hrun1 : ∀ i < L1, ∃ B D F : ℤ,
      (2 : ℤ) ^ (t + i) * B
        = 3 ^ (e - i) * (D + 2 ^ (t + i)) + F
      ∧ M = 3 ^ (e - i) * D + F ∧ Odd B)
    (hrun2 : ∀ j < L2, ∃ B D F : ℤ,
      (2 : ℤ) ^ (t + L1 + j) * B
        = 3 ^ (e - L1 - j) * (D + 2 ^ (t + L1 + j)) + F
      ∧ M = 3 ^ (e - L1 - j) * D + F ∧ Odd B)
    (hterm : ∃ B D F : ℤ,
      (2 : ℤ) ^ (t + L1 + L2) * B
        = 3 ^ (e - L1 - L2) * (D + 2 ^ (t + L1 + L2)) + F
      ∧ M = 3 ^ (e - L1 - L2) * D + F ∧ Even B) :
    (2 : ℤ) ^ (t + L1 + L2) ∣ M
      ∧ ¬ (2 : ℤ) ^ (t + L1 + L2 + 1) ∣ M := by
  obtain ⟨B, D, F, hdec, hM, hB⟩ := hterm
  refine ⟨dvd_of_two_odd_runs h1 h2 hrun1 hrun2, ?_⟩
  have hnot := not_dvd_succ_of_even (t := t + L1 + L2)
    (e := e - L1 - L2) hB
  have hMeq : M
      = 2 ^ (t + L1 + L2) * (B - 3 ^ (e - L1 - L2)) := by
    rw [hM]; exact M_eq hdec
  rw [hMeq]
  have hsucc : t + L1 + L2 + 1 = (t + L1 + L2) + 1 := by
    ring
  rw [hsucc]
  exact hnot

#print axioms dvd_of_odd_run_prefix
#print axioms dvd_of_two_odd_runs
#print axioms maximal_two_odd_runs

end OddRunMInvariance
