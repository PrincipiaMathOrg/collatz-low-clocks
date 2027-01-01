import Mathlib
import Collatz.Community.Ledger.AlignedBlockCoeffInj

/-! [lean-c] Stage4 backup for lean-74fca00539ef: second scale test
|3^p - 2^q| * Q >= max(3^p, 2^q) for all q follows from the two
bracketing powers q = log2(3^p) and q = log2(3^p)+1 (Q >= 1).
Finite p-range verification and full aligned theorem NOT established. -/
namespace CollatzConjecture.AlignedBlock

theorem scale2_of_brackets {p Q L : ℕ} (hQ : 1 ≤ Q)
    (hle : 2 ^ L ≤ 3 ^ p) (hlt : 3 ^ p < 2 ^ (L + 1))
    (hlo : 3 ^ p ≤ Q * Nat.dist (3 ^ p) (2 ^ L))
    (hhi : 2 ^ (L + 1) ≤ Q * Nat.dist (3 ^ p) (2 ^ (L + 1)))
    (q : ℕ) :
    max (3 ^ p) (2 ^ q) ≤ Q * Nat.dist (3 ^ p) (2 ^ q) := by
  by_cases hq : q ≤ L
  · have h2q : 2 ^ q ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hq
    have hd : Nat.dist (3 ^ p) (2 ^ L) ≤ Nat.dist (3 ^ p) (2 ^ q) := by unfold Nat.dist; omega
    have hm := Nat.mul_le_mul_left Q hd
    rw [max_eq_left (le_trans h2q hle)]
    exact le_trans hlo hm
  · have hq' : L + 1 ≤ q := by omega
    have h2q : 2 ^ (L + 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq'
    rw [max_eq_right (le_trans (le_of_lt hlt) h2q)]
    have hdhi : Nat.dist (3 ^ p) (2 ^ (L + 1)) = 2 ^ (L + 1) - (3 ^ p) := by unfold Nat.dist; omega
    have hdq : Nat.dist (3 ^ p) (2 ^ q) = 2 ^ q - (3 ^ p) := by unfold Nat.dist; omega
    rw [hdhi] at hhi
    rw [hdq]
    have hAle : (3 ^ p) ≤ 2 ^ q := le_trans (le_of_lt hlt) h2q
    have hB : (3 ^ p) ≤ 2 ^ (L + 1) := le_of_lt hlt
    zify [hAle, hB] at hhi ⊢
    push_cast at hhi ⊢
    have hQ' : (1 : ℤ) ≤ Q := by exact_mod_cast hQ
    have h2q' : (2 : ℤ) ^ (L + 1) ≤ (2 : ℤ) ^ q := by exact_mod_cast h2q
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (Q : ℤ) - 1 by linarith)
      (show (0 : ℤ) ≤ (2 : ℤ) ^ q - (2 : ℤ) ^ (L + 1) by linarith)]

end CollatzConjecture.AlignedBlock
