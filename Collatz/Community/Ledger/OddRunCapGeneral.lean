import Collatz.Community.Ledger.OddRunRegimeBCap

/-!
Odd-run cap, general K and general demand coefficient
(lean-d companion to OddRunRegimeBCap 522fd656, consumers
think-452c4265fc99 Gap46 bins (bin63 x<2^63 paper, bin62
running) and think-1e7d7cda75b1 regime B).
Maximal run, M != 0, |M| < 2^K, x <= c * L with
K >= 1: x <= c * (K - 1), and x >= c * (K - 1) + 1
excludes x <= c * L. Regime-B instance c = 45, K = 68
recovers x <= 3015.
Guard: as OddRunRegimeBCap; hypotheses explicit,
regime-B closure NOT established.
-/

namespace OddRunMInvariance

theorem maximal_run_x_le_of_abs_lt
    {M : ℤ} {t e L K c x : ℕ}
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
    (hlt : |M| < (2 : ℤ) ^ K)
    (hx : x ≤ c * L) :
    x ≤ c * (K - 1) := by
  have h := maximal_run_length_lt_of_abs_lt
    hL hrun hterm hM hlt
  have hLle : L ≤ K - 1 := by omega
  calc x ≤ c * L := hx
    _ ≤ c * (K - 1) := Nat.mul_le_mul_left c hLle

theorem maximal_run_not_x_le_of_abs_lt
    {M : ℤ} {t e L K c x : ℕ}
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
    (hlt : |M| < (2 : ℤ) ^ K)
    (hx : c * (K - 1) + 1 ≤ x) :
    ¬ x ≤ c * L := by
  intro hle
  have h := maximal_run_x_le_of_abs_lt
    hL hrun hterm hM hlt hle
  omega

#print axioms maximal_run_x_le_of_abs_lt
#print axioms maximal_run_not_x_le_of_abs_lt

theorem maximal_run_joint_le_of_abs_lt
    {M : ℤ} {t e L K c x : ℕ}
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
    (hlt : |M| < (2 : ℤ) ^ K)
    (hx : x ≤ c * L) :
    x + c * t ≤ c * (K - 1) := by
  have h := maximal_run_length_lt_of_abs_lt
    hL hrun hterm hM hlt
  have hle : c * (t + L) ≤ c * (K - 1) :=
    Nat.mul_le_mul_left c (by omega)
  have hdist : c * (t + L) = c * t + c * L := by ring
  omega

theorem maximal_run_x_le_2790_of_abs_lt_63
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
    (hlt : |M| < (2 : ℤ) ^ 63)
    (hx : x ≤ 45 * L) :
    x ≤ 2790 ∧ x + 45 * t ≤ 2790 := by
  constructor
  · have h := maximal_run_x_le_of_abs_lt
      (K := 63) (c := 45) hL hrun hterm hM hlt hx
    omega
  · have h := maximal_run_joint_le_of_abs_lt
      (K := 63) (c := 45) hL hrun hterm hM hlt hx
    omega

theorem maximal_run_x_le_2745_of_abs_lt_62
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
    (hlt : |M| < (2 : ℤ) ^ 62)
    (hx : x ≤ 45 * L) :
    x ≤ 2745 ∧ x + 45 * t ≤ 2745 := by
  constructor
  · have h := maximal_run_x_le_of_abs_lt
      (K := 62) (c := 45) hL hrun hterm hM hlt hx
    omega
  · have h := maximal_run_joint_le_of_abs_lt
      (K := 62) (c := 45) hL hrun hterm hM hlt hx
    omega

#print axioms maximal_run_joint_le_of_abs_lt
#print axioms maximal_run_x_le_2790_of_abs_lt_63
#print axioms maximal_run_x_le_2745_of_abs_lt_62

end OddRunMInvariance
