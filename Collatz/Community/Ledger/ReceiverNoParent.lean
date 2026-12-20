import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Receivers `(4^(1+9t)-1)/3` never meet a `(2;1,4)` parent (n-3dc698e4ce, Theorem N)

`T n = n/2` (n even), `(3n+1)/2` (n odd). For every `t`, `r = (4^(1+9t)-1)/3` satisfies
`r % 18 = 1` (an HJ receiver `1+18k`), `T r = 2^(1+18t)`, and no iterate of `r` is `10 mod 144`
(a `(2;1,4)` parent). So the forward smaller-parent merge fails on an unbounded receiver family.
-/

namespace CollatzConjecture.ReceiverNoParent

/-- The shortcut map. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

lemma four_pow_mod (t : ℕ) : 4 ^ (1 + 9 * t) % 54 = 4 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    have e : 1 + 9 * (t + 1) = (1 + 9 * t) + 9 := by ring
    rw [e, pow_add, Nat.mul_mod, ih]
    norm_num

/-- The receiver. -/
def r (t : ℕ) : ℕ := (4 ^ (1 + 9 * t) - 1) / 3

lemma three_r (t : ℕ) : 3 * r t + 1 = 4 ^ (1 + 9 * t) := by
  have h := four_pow_mod t
  have hpos : 1 ≤ 4 ^ (1 + 9 * t) := Nat.one_le_pow _ _ (by norm_num)
  unfold r; omega

theorem r_mod (t : ℕ) : r t % 18 = 1 := by
  have h := four_pow_mod t
  have h3 := three_r t
  omega

theorem T_r (t : ℕ) : T (r t) = 2 ^ (1 + 18 * t) := by
  have h3 := three_r t
  have h4 : (4 : ℕ) ^ (1 + 9 * t) = 2 * 2 ^ (1 + 18 * t) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [show 2 * (1 + 9 * t) = 1 + (1 + 18 * t) by ring, pow_add]; norm_num
  have hodd : r t % 2 = 1 := by have := r_mod t; omega
  unfold T; split <;> omega

lemma T_pow_two (e : ℕ) : ∃ f, T (2 ^ e) = 2 ^ f := by
  cases e with
  | zero => exact ⟨1, by simp [T]⟩
  | succ e =>
    refine ⟨e, ?_⟩
    have h2 : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ]; ring
    unfold T; rw [h2]; split <;> omega

lemma iter_pow_two (j e : ℕ) : ∃ f, T^[j] (2 ^ e) = 2 ^ f := by
  induction j generalizing e with
  | zero => exact ⟨e, rfl⟩
  | succ j ih =>
    obtain ⟨f, hf⟩ := T_pow_two e
    rw [Function.iterate_succ_apply, hf]; exact ih f

lemma pow_two_mod (f : ℕ) : 2 ^ f % 144 ≠ 10 := by
  intro h
  have h16 : 2 ^ f % 16 = 10 := by omega
  rcases Nat.lt_or_ge f 4 with hf | hf
  · have : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> norm_num at h16
  · have : 16 ∣ 2 ^ f := by
      rw [show f = 4 + (f - 4) by omega, pow_add]; exact Dvd.dvd.mul_right (by norm_num) _
    omega

/-- No iterate of the receiver `r t` is a `(2;1,4)` parent (`≡ 10 mod 144`). -/
theorem no_parent (t j : ℕ) : T^[j] (r t) % 144 ≠ 10 := by
  cases j with
  | zero =>
    have := r_mod t
    simp only [Function.iterate_zero, id]; omega
  | succ j =>
    rw [Function.iterate_succ_apply, T_r]
    obtain ⟨f, hf⟩ := iter_pow_two j (1 + 18 * t)
    rw [hf]; exact pow_two_mod f

end CollatzConjecture.ReceiverNoParent
