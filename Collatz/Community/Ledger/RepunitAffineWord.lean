import Collatz.Ledger.MixedResiduesMore
import Collatz.Ledger.OddMergerObstruction

/-! Affine word of a shortcut prefix with an explicit correction (`lean-0f65fceda2d5`,
source `n-16bf817f88`, `n-41751d7ec0`).

`2^k T^k x = 3^o x + corr k x`, with `o = shortcutOddCount k x`. The correction obeys
`corr k x ≤ 6^k` and `3^o ≤ corr k x + 2^o`. A dyadic prefix `2^r y` scales it:
`corr (r + k) (2^r y) = 2^r corr k y`. -/

namespace CollatzConjecture.RepunitAffineWord
open Function

local notation "T" => shortcutStep

/-- The nonnegative affine correction of the first `k` shortcut steps. -/
def corr : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => 2 * corr k (T x) + if Even x then 0 else 3 ^ shortcutOddCount k (T x)

lemma corr_succ (k x : ℕ) :
    corr (k + 1) x = 2 * corr k (T x) + if Even x then 0 else 3 ^ shortcutOddCount k (T x) := rfl

lemma count_succ (k x : ℕ) :
    shortcutOddCount (k + 1) x = shortcutOddCount k (T x) + if Even x then 0 else 1 := rfl

lemma two_mul_step (x : ℕ) : 2 * T x = if Even x then x else 3 * x + 1 := by
  show 2 * (if Even x then x / 2 else (3 * x + 1) / 2) = _
  by_cases hx : Even x
  · rw [if_pos hx, if_pos hx]; obtain ⟨r, hr⟩ := hx; omega
  · rw [if_neg hx, if_neg hx]
    have : x % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hx)
    omega

theorem formula (k x : ℕ) :
    2 ^ k * T^[k] x = 3 ^ shortcutOddCount k x * x + corr k x := by
  induction k generalizing x with
  | zero => change 2 ^ 0 * x = 3 ^ 0 * x + 0; simp
  | succ k ih =>
    rw [iterate_succ_apply, pow_succ, mul_comm (2 ^ k) 2, mul_assoc, ih, corr_succ, count_succ]
    have h2 := two_mul_step x
    by_cases hx : Even x
    · rw [if_pos hx] at h2
      rw [if_pos hx, if_pos hx, add_zero, mul_add, ← mul_assoc, mul_comm 2, mul_assoc, h2, add_zero]
    · rw [if_neg hx] at h2
      rw [if_neg hx, if_neg hx, mul_add, ← mul_assoc, mul_comm 2, mul_assoc, h2, pow_succ]
      ring

theorem count_le (k x : ℕ) : shortcutOddCount k x ≤ k := shortcutOddCount_le k x

theorem corr_le (k x : ℕ) : corr k x ≤ 6 ^ k := by
  induction k generalizing x with
  | zero => change 0 ≤ 6 ^ 0; simp
  | succ k ih =>
    rw [corr_succ]
    have h1 := ih (T x)
    have h2 : 3 ^ shortcutOddCount k (T x) ≤ 3 ^ k :=
      Nat.pow_le_pow_right (by norm_num) (count_le k (T x))
    have h3 : 3 ^ k ≤ 6 ^ k := Nat.pow_le_pow_left (by norm_num) k
    have h4 : (if Even x then 0 else 3 ^ shortcutOddCount k (T x)) ≤ 3 ^ k := by
      split_ifs
      · exact Nat.zero_le _
      · exact h2
    rw [pow_succ]; omega

/-- `corr ≥ 3^o - 2^o`, in additive form. -/
theorem corr_lower (k x : ℕ) : 3 ^ shortcutOddCount k x ≤ corr k x + 2 ^ shortcutOddCount k x := by
  induction k generalizing x with
  | zero => change 3 ^ 0 ≤ 0 + 2 ^ 0; simp
  | succ k ih =>
    rw [corr_succ, count_succ]
    have h1 := ih (T x)
    by_cases hx : Even x
    · rw [if_pos hx, if_pos hx, add_zero, add_zero]
      omega
    · rw [if_neg hx, if_neg hx, pow_succ, pow_succ]
      omega

lemma step_double (y : ℕ) : T (2 * y) = y := by
  show (if Even (2 * y) then 2 * y / 2 else (3 * (2 * y) + 1) / 2) = y
  rw [if_pos (even_two_mul y)]; omega

theorem shift (r k y : ℕ) :
    corr (r + k) (2 ^ r * y) = 2 ^ r * corr k y ∧
      shortcutOddCount (r + k) (2 ^ r * y) = shortcutOddCount k y := by
  induction r with
  | zero => simp
  | succ r ih =>
    have he : Even (2 ^ (r + 1) * y) := by
      rw [pow_succ, mul_comm (2 ^ r) 2, mul_assoc]; exact even_two_mul _
    have hT : T (2 ^ (r + 1) * y) = 2 ^ r * y := by
      rw [pow_succ, mul_comm (2 ^ r) 2, mul_assoc, step_double]
    rw [show r + 1 + k = (r + k) + 1 by omega, corr_succ, count_succ, if_pos he, if_pos he, hT,
      ih.1, ih.2, pow_succ]
    constructor <;> ring

/-- A dyadic prefix of length `r ≤ k` multiplies the lower bound by `2^r`. -/
theorem corr_lower_pow {r k x : ℕ} (hr : r ≤ k) (hx : 2 ^ r ∣ x) :
    2 ^ r * 3 ^ shortcutOddCount k x ≤ corr k x + 2 ^ r * 2 ^ shortcutOddCount k x := by
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨h1, h2⟩ := shift r l y
  rw [h1, h2, ← mul_add]
  exact Nat.mul_le_mul_left _ (corr_lower l y)

end CollatzConjecture.RepunitAffineWord
