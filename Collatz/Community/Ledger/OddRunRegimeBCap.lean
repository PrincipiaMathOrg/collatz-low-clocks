import Collatz.Community.Ledger.OddRunLengthCap

/-!
Odd-run regime-B cap assembly
(lean-d companion to OddRunLengthCap 92b7f8e5,
consumer thinking-h Gap46 regime B, think-1e7d7cda75b1,
where the long-run route needs L >= x/45, here in the
integer form x <= 45 * L, and regime B has |M| < 2^68).
(i) Maximal run + |M| < 2^68: t < 68 and L < 68.
(ii) With x <= 45 * L: x <= 3015 (= 45 * 67).
(iii) Contrapositive: x >= 3016 excludes x <= 45 * L
for such a maximal run.
Guard: concrete decode identification, Pair/Below,
x <= 45 * L derivation and regime-B closure NOT
established; |M| < 2^68 and x <= 45 * L are hypotheses.
-/

namespace OddRunMInvariance

/-- (i) Separate t and L caps at 68. -/
theorem maximal_run_t_lt_68_and_L_lt_68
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
    t < 68 ∧ L < 68 := by
  have h := maximal_run_length_lt_68 hL hrun hterm hM hlt
  omega

/-- (ii) Long-run length demand caps x at 3015. -/
theorem regimeB_x_le_3015_of_maximal_run
    {M : ℤ} {t e L x : ℕ}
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
    (hlt : |M| < (2 : ℤ) ^ 68)
    (hx : x ≤ 45 * L) :
    x ≤ 3015 := by
  have h := maximal_run_length_lt_68 hL hrun hterm hM hlt
  omega

/-- (iii) Contrapositive form for x >= 3016. -/
theorem regimeB_not_x_le_of_maximal_run
    {M : ℤ} {t e L x : ℕ}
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
    (hlt : |M| < (2 : ℤ) ^ 68)
    (hx : 3016 ≤ x) :
    ¬ x ≤ 45 * L := by
  have h := maximal_run_length_lt_68 hL hrun hterm hM hlt
  omega

#print axioms maximal_run_t_lt_68_and_L_lt_68
#print axioms regimeB_x_le_3015_of_maximal_run
#print axioms regimeB_not_x_le_of_maximal_run

end OddRunMInvariance
