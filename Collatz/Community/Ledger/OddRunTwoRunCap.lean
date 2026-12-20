import Collatz.Community.Ledger.OddRunCapGeneral
import Collatz.Community.Ledger.OddRunConcat

/-!
Two-run odd-run cap assembly
(lean-d companion to OddRunConcat 41a3745f and
OddRunCapGeneral 98056c3c, consumers
think-1e7d7cda75b1 Gap46 regime B and
think-452c4265fc99 Gap46 bins).
Maximal two consecutive odd runs, M != 0,
|M| < 2^K: (i) t + L1 + L2 < K;
(ii) x <= c * (L1 + L2) gives x + c * t <= c * (K - 1)
and x <= c * (K - 1); (iii) K = 63, c = 45:
x <= 2790 and x + 45 * t <= 2790.
Guard: concrete decode identification, Pair/Below,
x <= 45 * (L1 + L2) derivation, |M| < 2^K derivation
from bin bounds, and regime-B closure NOT established;
explicit hypotheses only.
-/

namespace OddRunMInvariance

theorem two_run_length_lt_of_abs_lt
    {M : ℤ} {t e L1 L2 K : ℕ}
    (h1 : 0 < L1) (h2 : 0 < L2)
    (hrun1 : ∀ i < L1, ∃ B D F : ℤ,
      (2 : ℤ) ^ (t + i) * B
        = 3 ^ (e - i) * (D + 2 ^ (t + i)) + F
      ∧ M = 3 ^ (e - i) * D + F ∧ Odd B)
    (hrun2 : ∀ j < L2, ∃ B D F : ℤ,
      (2 : ℤ) ^ (t + L1 + j) * B
        = 3 ^ (e - L1 - j) * (D + 2 ^ (t + L1 + j)) + F
      ∧ M = 3 ^ (e - L1 - j) * D + F ∧ Odd B)
    (hM : M ≠ 0)
    (hlt : |M| < (2 : ℤ) ^ K) :
    t + L1 + L2 < K := by
  have hdvd := dvd_of_two_odd_runs h1 h2 hrun1 hrun2
  have hle := pow_two_le_abs_of_dvd hM hdvd
  by_contra hcon
  push_neg at hcon
  have hmono : (2 : ℤ) ^ K ≤ (2 : ℤ) ^ (t + L1 + L2) :=
    pow_le_pow_right₀ (by norm_num) hcon
  linarith

theorem two_run_joint_le_of_abs_lt
    {M : ℤ} {t e L1 L2 K c x : ℕ}
    (h1 : 0 < L1) (h2 : 0 < L2)
    (hrun1 : ∀ i < L1, ∃ B D F : ℤ,
      (2 : ℤ) ^ (t + i) * B
        = 3 ^ (e - i) * (D + 2 ^ (t + i)) + F
      ∧ M = 3 ^ (e - i) * D + F ∧ Odd B)
    (hrun2 : ∀ j < L2, ∃ B D F : ℤ,
      (2 : ℤ) ^ (t + L1 + j) * B
        = 3 ^ (e - L1 - j) * (D + 2 ^ (t + L1 + j)) + F
      ∧ M = 3 ^ (e - L1 - j) * D + F ∧ Odd B)
    (hM : M ≠ 0)
    (hlt : |M| < (2 : ℤ) ^ K)
    (hx : x ≤ c * (L1 + L2)) :
    x ≤ c * (K - 1) ∧ x + c * t ≤ c * (K - 1) := by
  have h := two_run_length_lt_of_abs_lt
    h1 h2 hrun1 hrun2 hM hlt
  have hle : c * (t + L1 + L2) ≤ c * (K - 1) :=
    Nat.mul_le_mul_left c (by omega)
  have hdist : c * (t + L1 + L2)
      = c * t + c * (L1 + L2) := by ring
  constructor <;> omega

theorem two_run_x_le_2790_of_abs_lt_63
    {M : ℤ} {t e L1 L2 x : ℕ}
    (h1 : 0 < L1) (h2 : 0 < L2)
    (hrun1 : ∀ i < L1, ∃ B D F : ℤ,
      (2 : ℤ) ^ (t + i) * B
        = 3 ^ (e - i) * (D + 2 ^ (t + i)) + F
      ∧ M = 3 ^ (e - i) * D + F ∧ Odd B)
    (hrun2 : ∀ j < L2, ∃ B D F : ℤ,
      (2 : ℤ) ^ (t + L1 + j) * B
        = 3 ^ (e - L1 - j) * (D + 2 ^ (t + L1 + j)) + F
      ∧ M = 3 ^ (e - L1 - j) * D + F ∧ Odd B)
    (hM : M ≠ 0)
    (hlt : |M| < (2 : ℤ) ^ 63)
    (hx : x ≤ 45 * (L1 + L2)) :
    x ≤ 2790 ∧ x + 45 * t ≤ 2790 := by
  have h := two_run_joint_le_of_abs_lt
    (K := 63) (c := 45) h1 h2 hrun1 hrun2 hM hlt hx
  omega

#print axioms two_run_length_lt_of_abs_lt
#print axioms two_run_joint_le_of_abs_lt
#print axioms two_run_x_le_2790_of_abs_lt_63

end OddRunMInvariance
