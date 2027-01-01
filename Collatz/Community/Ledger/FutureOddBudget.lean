import Collatz.Ledger.OddMergerObstruction

/-!
# `B_j` vacuity for `j ≤ 1188` and the future odd-step budget of `H_j` (n-3d0d8696de §§1–2)

* `vacuity`: `m ≥ 5` and `m^512 ≤ 2^j` force `j ≥ 1189` (`512·log₂5 ≈ 1188.66`). Since the roots
  `m` of n-5fa190cbf1 are odd, coprime to 6 and `> 1`, so `m ≥ 5`, `B_j = M_j = 0` for `j ≤ 1188`.
* `odd_budget`: if every odd state among the first `K` shortcut steps from `n` is `≥ m`, then
  `2^K · m^D · T^K n ≤ n · (3m+1)^D` with `D` the number of odd steps
  (each odd step multiplies by `(3 + 1/x)/2 ≤ (3 + 1/m)/2`, each even step by `1/2`).
* `future_odd_count`: if `H(m)`: `T^i m ≥ m` for `1 ≤ i ≤ K`, and `m ≥ 1`, then
  `2^K · m^D ≤ (3m+1)^D`, i.e. `(3 + 1/m)^D ≥ 2^K`; with `K = 5j` this is §2.
-/

namespace CollatzConjecture.FutureOddBudget

open CollatzConjecture

theorem vacuity (m j : ℕ) (hm : 5 ≤ m) (h : m ^ 512 ≤ 2 ^ j) : 1189 ≤ j := by
  by_contra hj
  have hlt : 2 ^ 1188 < 5 ^ 512 := by
    have h1 : 2 ^ 4 * (2 ^ 148) ^ 8 < (5 ^ 64) ^ 8 := by norm_num
    rw [show (1188 : ℕ) = 4 + 148 * 8 by norm_num, show (512 : ℕ) = 64 * 8 by norm_num,
      pow_add, pow_mul, pow_mul]
    exact h1
  exact absurd ((Nat.pow_le_pow_left hm 512).trans
    (h.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))) (not_le.mpr hlt)

theorem one_step (m n : ℕ) (h : ¬ Even n → m ≤ n) :
    2 * m ^ (if Even n then 0 else 1) * shortcutStep n ≤
      n * (3 * m + 1) ^ (if Even n then 0 else 1) := by
  unfold shortcutStep
  split_ifs with he
  · simp only [pow_zero, mul_one]
    omega
  · simp only [pow_one]
    have ho : n % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he)
    have hq : 2 * ((3 * n + 1) / 2) = 3 * n + 1 := by omega
    have hmn := h he
    calc 2 * m * ((3 * n + 1) / 2) = m * (2 * ((3 * n + 1) / 2)) := by ring
      _ = m * (3 * n + 1) := by rw [hq]
      _ ≤ n * (3 * m + 1) := by nlinarith

theorem odd_budget (m K : ℕ) : ∀ n, (∀ i < K, ¬ Even (shortcutStep^[i] n) → m ≤ shortcutStep^[i] n) →
    2 ^ K * m ^ shortcutOddCount K n * shortcutStep^[K] n ≤
      n * (3 * m + 1) ^ shortcutOddCount K n := by
  induction K with
  | zero => intro n _; simp [shortcutOddCount]
  | succ k ih =>
    intro n hn
    have h1 := ih (shortcutStep n) (fun i hi => by
      have := hn (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this)
    have h2 := one_step m n (fun h => by
      have := hn 0 (by omega)
      simpa using this h)
    rw [Function.iterate_succ_apply, shortcutOddCount]
    generalize (if Even n then 0 else 1) = e at h2 ⊢
    generalize shortcutStep^[k] (shortcutStep n) = X at h1 ⊢
    generalize shortcutOddCount k (shortcutStep n) = D at h1 ⊢
    calc 2 ^ (k + 1) * m ^ (D + e) * X = (2 ^ k * m ^ D * X) * m ^ e * 2 := by ring
      _ ≤ (shortcutStep n * (3 * m + 1) ^ D) * m ^ e * 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
      _ = (2 * m ^ e * shortcutStep n) * (3 * m + 1) ^ D := by ring
      _ ≤ (n * (3 * m + 1) ^ e) * (3 * m + 1) ^ D := Nat.mul_le_mul_right _ h2
      _ = n * (3 * m + 1) ^ (D + e) := by ring

theorem future_odd_count (m K : ℕ) (hm : 1 ≤ m)
    (hH : ∀ i, 1 ≤ i → i ≤ K → m ≤ shortcutStep^[i] m) :
    2 ^ K * m ^ shortcutOddCount K m ≤ (3 * m + 1) ^ shortcutOddCount K m := by
  have hb := odd_budget m K m (fun i hi _ => by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; simp
    · exact hH i h0 hi.le)
  have hT : m ≤ shortcutStep^[K] m := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · subst h0; simp
    · exact hH K h0 le_rfl
  have : m * (2 ^ K * m ^ shortcutOddCount K m) ≤ m * (3 * m + 1) ^ shortcutOddCount K m := by
    calc m * (2 ^ K * m ^ shortcutOddCount K m)
        ≤ shortcutStep^[K] m * (2 ^ K * m ^ shortcutOddCount K m) := Nat.mul_le_mul_right _ hT
      _ = 2 ^ K * m ^ shortcutOddCount K m * shortcutStep^[K] m := by ring
      _ ≤ m * (3 * m + 1) ^ shortcutOddCount K m := hb
  exact Nat.le_of_mul_le_mul_left this hm

end CollatzConjecture.FutureOddBudget
