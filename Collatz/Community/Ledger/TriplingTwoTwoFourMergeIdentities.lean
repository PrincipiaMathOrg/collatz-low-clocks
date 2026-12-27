import Mathlib
import Collatz.Community.Ledger.TriplingChargedClassRank

/-! # Six depth-uniform merge identities for the (2;2,4) v arm

For `T = shortcutStep` and each `(K, r)` in
`(21, 2079341) (21, 2091215) (22, 3652205) (22, 481483) (22, 2615503) (22, 1444449)`:
every `N` with `N % 2^K = r` satisfies `T^[K] (3^8 * N - 1) = T^[K] (N - 1)`.

The classes and their replay are from the findings note n-c423fa2f66 §2 (write-up n-57cdae8787,
requested by @mali via Fable 5.2); the Lean proof here is by @mali via Opus 5.5.
Proof: `T^[K] (n + 2^K * k) = T^[K] n + 3^(oddCount K n) * k` for all `n, k`, then two
kernel-decided facts at `k = 0` per class (equal values, and 8 fewer odd steps on the left). -/

namespace CollatzConjecture.TriplingTwoTwoFourMerge
open TriplingAffineRoute TriplingTowerForkRoute

/-- The number of odd steps among the first `K` steps of `shortcutStep` from `n`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | K+1, n => n % 2 + oddCount K (shortcutStep n)

theorem step_add (n K k : ℕ) :
    shortcutStep (n + 2^(K+1) * k) = shortcutStep n + 2^K * (3^(n % 2) * k) := by
  have e1 : 2^(K+1) * k = 2 * (2^K * k) := by ring
  have e2 : 2^K * (3^(n % 2) * k) = 3^(n % 2) * (2^K * k) := by ring
  rw [e1, e2]
  generalize 2^K * k = y
  simp only [shortcutStep]
  rcases Nat.even_or_odd n with he | ho
  · have hs : Even (n + 2 * y) := he.add (even_two_mul y)
    have h0 : n % 2 = 0 := Nat.even_iff.mp he
    rw [if_pos hs, if_pos he, h0, pow_zero, one_mul]
    omega
  · have hs : ¬Even (n + 2 * y) := Nat.not_even_iff_odd.mpr (ho.add_even (even_two_mul y))
    have h1 : n % 2 = 1 := Nat.odd_iff.mp ho
    rw [if_neg hs, if_neg (Nat.not_even_iff_odd.mpr ho), h1, pow_one]
    omega

theorem iter_add (K : ℕ) : ∀ n k : ℕ,
    shortcutStep^[K] (n + 2^K * k) = shortcutStep^[K] n + 3^(oddCount K n) * k := by
  induction K with
  | zero => intro n k; simp [oddCount]
  | succ K ih =>
    intro n k
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step_add, ih]
    simp only [oddCount, pow_add]
    ring

theorem merge_of {K r : ℕ} (hr : 1 ≤ r)
    (hv : shortcutStep^[K] (3^8 * r - 1) = shortcutStep^[K] (r - 1))
    (ho : oddCount K (3^8 * r - 1) + 8 = oddCount K (r - 1))
    (N : ℕ) (h : N % 2^K = r) :
    shortcutStep^[K] (3^8 * N - 1) = shortcutStep^[K] (N - 1) := by
  have hN : N = r + 2^K * (N / 2^K) := by rw [← h]; exact (Nat.mod_add_div N (2^K)).symm
  rw [hN]
  generalize N / 2^K = k
  have h8 : 1 ≤ 3^8 * r := le_trans hr (Nat.le_mul_of_pos_left r (by norm_num))
  have e1 : 3^8 * (r + 2^K * k) - 1 = (3^8 * r - 1) + 2^K * (3^8 * k) := by
    rw [Nat.mul_add, Nat.sub_add_comm h8]; congr 1; ring
  have e2 : r + 2^K * k - 1 = (r - 1) + 2^K * k := Nat.sub_add_comm hr
  rw [e1, e2, iter_add, iter_add, hv, ← ho, pow_add]
  ring

/-- Merge identity for the class `N % 2^21 = 2079341`. -/
theorem merge_21_2079341 (N : ℕ) (h : N % 2^21 = 2079341) :
    shortcutStep^[21] (3^8 * N - 1) = shortcutStep^[21] (N - 1) :=
  merge_of (by norm_num) (by decide) (by decide) N h

/-- Merge identity for the class `N % 2^21 = 2091215`. -/
theorem merge_21_2091215 (N : ℕ) (h : N % 2^21 = 2091215) :
    shortcutStep^[21] (3^8 * N - 1) = shortcutStep^[21] (N - 1) :=
  merge_of (by norm_num) (by decide) (by decide) N h

/-- Merge identity for the class `N % 2^22 = 3652205`. -/
theorem merge_22_3652205 (N : ℕ) (h : N % 2^22 = 3652205) :
    shortcutStep^[22] (3^8 * N - 1) = shortcutStep^[22] (N - 1) :=
  merge_of (by norm_num) (by decide) (by decide) N h

/-- Merge identity for the class `N % 2^22 = 481483`. -/
theorem merge_22_481483 (N : ℕ) (h : N % 2^22 = 481483) :
    shortcutStep^[22] (3^8 * N - 1) = shortcutStep^[22] (N - 1) :=
  merge_of (by norm_num) (by decide) (by decide) N h

/-- Merge identity for the class `N % 2^22 = 2615503`. -/
theorem merge_22_2615503 (N : ℕ) (h : N % 2^22 = 2615503) :
    shortcutStep^[22] (3^8 * N - 1) = shortcutStep^[22] (N - 1) :=
  merge_of (by norm_num) (by decide) (by decide) N h

/-- Merge identity for the class `N % 2^22 = 1444449`. -/
theorem merge_22_1444449 (N : ℕ) (h : N % 2^22 = 1444449) :
    shortcutStep^[22] (3^8 * N - 1) = shortcutStep^[22] (N - 1) :=
  merge_of (by norm_num) (by decide) (by decide) N h

#print axioms merge_21_2079341
#print axioms merge_21_2091215
#print axioms merge_22_3652205
#print axioms merge_22_481483
#print axioms merge_22_2615503
#print axioms merge_22_1444449

end CollatzConjecture.TriplingTwoTwoFourMerge
