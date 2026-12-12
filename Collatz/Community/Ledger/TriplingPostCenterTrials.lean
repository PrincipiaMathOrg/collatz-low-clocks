import Collatz.Community.Ledger.TriplingPostCenterReflection

/-!
# Post-center tail: the finite retries at exponent zero

Item 4 of findings n-421b5da6fb for the fair-bit chain `TriplingPostCenterMismatch.child`:
every state `(0, z)` with `0 ≤ z < 2^128` has a bit path to the equality state `(0, 0)` of length
at most `621` (the note uses the weaker `1027`), so at least one of the `2^621` bit strings is
absorbed.

* `absorbs n s`: some bit string of length at most `n` leads from `s` to `(0, 0)`.
* `absorbs_zero`: `0 ≤ z`, `(z - 1) 3^m < 4^m` imply `absorbs (2m + 3) (0, z)`.
  An even offset is halved in one bit; an odd `z ≥ 3` returns in two bits to an offset `z'`
  with `4 z' ≤ 3 z + 1`; `z = 1` takes the path `(0,1) → (1,2) → (1,1) → (0,0)`.
* `absorbs_K`: `0 ≤ z < 2^128` implies `absorbs 621 (0, z)`.
* `surv_add_one_le`: `absorbs n s` implies `surv n s + 1 ≤ 2^n`.
-/
namespace CollatzConjecture.TriplingPostCenterTrials

open CollatzConjecture.TriplingPostCenterMismatch CollatzConjecture.TriplingPostCenterReflection

/-- Some bit string of length at most `n` leads from `s` to the equality state `(0, 0)`. -/
def absorbs : ℕ → ℕ × ℤ → Prop
  | 0, s => s = (0, 0)
  | n + 1, s => s = (0, 0) ∨ ∃ e : Bool, absorbs n (child s e)

theorem absorbs_origin (n : ℕ) : absorbs n (0, 0) := by
  cases n with
  | zero => exact rfl
  | succ n => exact Or.inl rfl

theorem absorbs_succ {n : ℕ} {s : ℕ × ℤ} (h : absorbs n s) : absorbs (n + 1) s := by
  induction n generalizing s with
  | zero => exact Or.inl h
  | succ n ih =>
    rcases h with h | ⟨e, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨e, ih h⟩

theorem absorbs_le {n m : ℕ} {s : ℕ × ℤ} (hnm : n ≤ m) (h : absorbs n s) : absorbs m s := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact absorbs_succ ih

theorem absorbs_step {n : ℕ} {s : ℕ × ℤ} (e : Bool) (h : absorbs n (child s e)) :
    absorbs (n + 1) s :=
  Or.inr ⟨e, h⟩

theorem step_zero_even (z : ℤ) (h : z % 2 = 0) : child (0, z) false = (0, |z / 2|) := by
  simp [child, h]

theorem step_zero_odd_true (z : ℤ) (h : z % 2 = 1) :
    child (0, z) true = (1, (1 - 3 * z) / 2) := by
  simp [child, h]

theorem step_zero_odd_false (z : ℤ) (h : z % 2 = 1) :
    child (0, z) false = (1, (3 * z + 1) / 2) := by
  simp [child, h]

theorem step_one_odd_true (w : ℤ) (h : w % 2 = 1) : child (1, w) true = (0, |(w - 1) / 2|) := by
  simp [child, h]

theorem step_one_even (w : ℤ) (h : w % 2 = 0) : child (1, w) false = (1, w / 2) := by
  simp [child, h]

theorem absorbs_one : absorbs 3 (0, 1) := by
  apply absorbs_step false
  rw [step_zero_odd_false 1 (by norm_num), show ((3 : ℤ) * 1 + 1) / 2 = 2 by norm_num]
  apply absorbs_step false
  rw [step_one_even 2 (by norm_num), show (2 : ℤ) / 2 = 1 by norm_num]
  apply absorbs_step true
  rw [step_one_odd_true 1 (by norm_num), show |((1 : ℤ) - 1) / 2| = 0 by norm_num]
  exact absorbs_origin 0

/-- Two bits from an odd offset `4k+1` at exponent zero. -/
theorem two_step_one (k : ℤ) (hk : 0 ≤ k) :
    child (child (0, 4 * k + 1) true) true = (0, 3 * k + 1) := by
  rw [step_zero_odd_true (4 * k + 1) (by omega),
    show (1 - 3 * (4 * k + 1)) / 2 = -6 * k - 1 by omega,
    step_one_odd_true (-6 * k - 1) (by omega), show (-6 * k - 1 - 1) / 2 = -(3 * k + 1) by omega, abs_neg,
    abs_of_nonneg (by omega)]

/-- Two bits from an odd offset `4k+3` at exponent zero. -/
theorem two_step_three (k : ℤ) (hk : 0 ≤ k) :
    child (child (0, 4 * k + 3) false) true = (0, 3 * k + 2) := by
  rw [step_zero_odd_false (4 * k + 3) (by omega),
    show (3 * (4 * k + 3) + 1) / 2 = 6 * k + 5 by omega,
    step_one_odd_true (6 * k + 5) (by omega), show (6 * k + 5 - 1) / 2 = 3 * k + 2 by omega,
    abs_of_nonneg (by omega)]

/-- Geometric descent of the offset at exponent zero. -/
theorem absorbs_zero (m : ℕ) :
    ∀ z : ℤ, 0 ≤ z → (z - 1) * 3 ^ m < 4 ^ m → absorbs (2 * m + 3) (0, z) := by
  induction m with
  | zero =>
    intro z hz hlt
    have hz1 : z ≤ 1 := by
      norm_num at hlt
      omega
    rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl
    · exact absorbs_origin _
    · exact absorbs_le (show 3 ≤ 2 * 0 + 3 by omega) absorbs_one
  | succ m ih =>
    intro z hz hlt
    rw [pow_succ, pow_succ] at hlt
    have hP : (0 : ℤ) < 3 ^ m := by positivity
    by_cases hsmall : z ≤ 1
    · rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl
      · exact absorbs_origin _
      · exact absorbs_le (show 3 ≤ 2 * (m + 1) + 3 by omega) absorbs_one
    · rcases (by omega : z % 4 = 0 ∨ z % 4 = 2 ∨ z % 4 = 1 ∨ z % 4 = 3) with h | h | h | h
      · obtain ⟨k, rfl⟩ : ∃ k, z = 2 * k := ⟨z / 2, by omega⟩
        have hk : (k - 1) * 3 ^ m < 4 ^ m := by
          nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ 2 * k + 1) hP.le]
        have a := ih k (by omega) hk
        have c : child (0, 2 * k) false = (0, k) := by
          rw [step_zero_even (2 * k) (by omega), show 2 * k / 2 = k by omega, abs_of_nonneg (by omega)]
        exact absorbs_le (show 2 * m + 3 + 1 ≤ 2 * (m + 1) + 3 by omega)
          (absorbs_step false (by rw [c]; exact a))
      · obtain ⟨k, rfl⟩ : ∃ k, z = 2 * k := ⟨z / 2, by omega⟩
        have hk : (k - 1) * 3 ^ m < 4 ^ m := by
          nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ 2 * k + 1) hP.le]
        have a := ih k (by omega) hk
        have c : child (0, 2 * k) false = (0, k) := by
          rw [step_zero_even (2 * k) (by omega), show 2 * k / 2 = k by omega, abs_of_nonneg (by omega)]
        exact absorbs_le (show 2 * m + 3 + 1 ≤ 2 * (m + 1) + 3 by omega)
          (absorbs_step false (by rw [c]; exact a))
      · obtain ⟨k, rfl⟩ : ∃ k, z = 4 * k + 1 := ⟨z / 4, by omega⟩
        have hk : (3 * k + 1 - 1) * 3 ^ m < 4 ^ m := by nlinarith
        have a := ih (3 * k + 1) (by omega) hk
        have c := two_step_one k (by omega)
        exact absorbs_le (show 2 * m + 3 + 1 + 1 ≤ 2 * (m + 1) + 3 by omega)
          (absorbs_step true (absorbs_step true (by rw [c]; exact a)))
      · obtain ⟨k, rfl⟩ : ∃ k, z = 4 * k + 3 := ⟨z / 4, by omega⟩
        have hk : (3 * k + 2 - 1) * 3 ^ m < 4 ^ m := by nlinarith
        have a := ih (3 * k + 2) (by omega) hk
        have c := two_step_three k (by omega)
        exact absorbs_le (show 2 * m + 3 + 1 + 1 ≤ 2 * (m + 1) + 3 by omega)
          (absorbs_step false (absorbs_step true (by rw [c]; exact a)))

set_option exponentiation.threshold 1000 in
/-- Every state of the finite set `K = {(0, z) : 0 ≤ z < 2^128}` is absorbed within `621` bits
along some bit string. -/
theorem absorbs_K (z : ℤ) (h0 : 0 ≤ z) (h1 : z < 2 ^ 128) : absorbs 621 (0, z) := by
  have key : (2 : ℤ) ^ 128 * 3 ^ 309 ≤ 4 ^ 309 := by norm_num
  have hlt : (z - 1) * 3 ^ 309 < 4 ^ 309 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) (by positivity)) key
  exact absorbs_le (show 2 * 309 + 3 ≤ 621 by norm_num) (absorbs_zero 309 z h0 hlt)

/-- An absorbing bit string is not a surviving one. -/
theorem surv_add_one_le (n : ℕ) (s : ℕ × ℤ) (h : absorbs n s) : surv n s + 1 ≤ 2 ^ n := by
  induction n generalizing s with
  | zero =>
    have hs : s = (0, 0) := h
    subst hs
    simp [surv]
  | succ n ih =>
    by_cases hs : s = (0, 0)
    · subst hs
      have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
      rw [surv, if_pos rfl]
      exact this
    · rcases h with h | ⟨e, h⟩
      · exact absurd h hs
      · have es : surv (n + 1) s = surv n (child s false) + surv n (child s true) := by
          rw [surv, if_neg hs]
        have a := ih _ h
        have b0 := surv_le n (child s false)
        have b1 := surv_le n (child s true)
        rw [es, pow_succ]
        cases e <;> omega

/-- From every state of `K`, at most `2^621 - 1` of the `2^621` bit strings avoid equality. -/
theorem surv_K (z : ℤ) (h0 : 0 ≤ z) (h1 : z < 2 ^ 128) : surv 621 (0, z) + 1 ≤ 2 ^ 621 :=
  surv_add_one_le 621 (0, z) (absorbs_K z h0 h1)

#print axioms absorbs_zero
#print axioms absorbs_K
#print axioms surv_K
end CollatzConjecture.TriplingPostCenterTrials
