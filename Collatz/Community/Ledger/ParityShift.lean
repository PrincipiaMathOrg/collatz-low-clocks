import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Logic.Function.Iterate

/-!
# Dyadic shift of the shortcut Collatz map

Supporting lemmas for the flatness problem (think-e3f390af339e, note n-bf9fa0fc92).
`T n = n/2` for even `n`, `(3n+1)/2` for odd `n`.

* `iterate_shift`: for `j ≤ k`, `T^[j] (y + 2^k t) = T^[j] y + 2^(k-j) 3^(odds j y) t`.
* `parity_flip`: `T^[k] (y + 2^k)` and `T^[k] y` have different parity, so
  `F(y + 2^k) = -F(y)` for `F = (-1)^(T^k · mod 2)` on `ℤ/2^(k+1)`.
* `three_pow_two_pow`: `3^(2^m) = 1 + 2^(m+2) u` with `u` odd (`m ≥ 1`), so
  `3^(2^(k-2)) ≡ 1 + 2^k (mod 2^(k+1))`.
-/

namespace CollatzConjecture.ParityShift

/-- The shortcut Collatz map on ℕ. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Number of odd steps among the first `j` steps from `y`. -/
def odds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, y => odds j y + (T^[j] y) % 2

theorem T_shift (a s c : ℕ) (hs : s = 2 * c) :
    T (a + s) = T a + (if a % 2 = 0 then c else 3 * c) := by
  subst hs
  unfold T
  rcases Nat.mod_two_eq_zero_or_one a with h | h
  · have h' : (a + 2 * c) % 2 = 0 := by omega
    simp only [h, h', ite_true]
    omega
  · have h' : (a + 2 * c) % 2 = 1 := by omega
    simp only [h, h', ite_false, one_ne_zero]
    omega

theorem iterate_shift (k t y : ℕ) :
    ∀ j, j ≤ k → T^[j] (y + 2 ^ k * t) = T^[j] y + 2 ^ (k - j) * 3 ^ (odds j y) * t := by
  intro j
  induction j with
  | zero => intro _; simp [odds]
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1]
    have hk : k - j = (k - (j + 1)) + 1 := by omega
    rw [T_shift (T^[j] y) _ (2 ^ (k - (j + 1)) * 3 ^ odds j y * t)
      (by rw [hk, pow_succ]; ring)]
    simp only [odds]
    rcases Nat.mod_two_eq_zero_or_one (T^[j] y) with h | h
    · simp [h]
    · simp only [h, one_ne_zero, ite_false, pow_succ]
      ring

theorem parity_flip (k y : ℕ) : T^[k] (y + 2 ^ k) % 2 ≠ T^[k] y % 2 := by
  have h := iterate_shift k 1 y k le_rfl
  rw [mul_one] at h
  rw [h, Nat.sub_self, pow_zero, one_mul]
  have hodd : 3 ^ odds k y % 2 = 1 := Nat.pow_mod 3 _ 2 ▸ by simp
  omega

theorem three_pow_two_pow (m : ℕ) (hm : 1 ≤ m) :
    ∃ u, u % 2 = 1 ∧ 3 ^ (2 ^ m) = 1 + 2 ^ (m + 2) * u := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; exact ⟨1, rfl, by norm_num⟩
    · obtain ⟨u, hu, he⟩ := ih hpos
      refine ⟨u + 2 ^ (m + 1) * u ^ 2, ?_, ?_⟩
      · have : 2 ^ (m + 1) * u ^ 2 % 2 = 0 := by
          rw [pow_succ]; simp [Nat.mul_mod, Nat.mul_assoc]
        omega
      · rw [pow_succ 2 m, pow_mul, he]
        ring

/-- The residue form used in n-bf9fa0fc92: `3^(2^(k-2)) ≡ 1 + 2^k (mod 2^(k+1))` for `k ≥ 3`. -/
theorem three_pow_mod (k : ℕ) (hk : 3 ≤ k) :
    3 ^ (2 ^ (k - 2)) % 2 ^ (k + 1) = 1 + 2 ^ k := by
  obtain ⟨u, hu, he⟩ := three_pow_two_pow (k - 2) (by omega)
  have hk2 : k - 2 + 2 = k := by omega
  rw [hk2] at he
  rw [he]
  obtain ⟨v, rfl⟩ : ∃ v, u = 2 * v + 1 := ⟨u / 2, by omega⟩
  have : 1 + 2 ^ k * (2 * v + 1) = (1 + 2 ^ k) + 2 ^ (k + 1) * v := by rw [pow_succ]; ring
  rw [this, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
  have h1 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
  have h3 : 2 ^ k = 2 ^ (k - 2) * 4 := by
    rw [show k = (k - 2) + 2 by omega, pow_add]; simp
  omega

end CollatzConjecture.ParityShift
