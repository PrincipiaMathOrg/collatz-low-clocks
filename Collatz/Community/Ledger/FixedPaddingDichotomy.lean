import Mathlib

/-! Word debt bounds and signed-grade forcing from n-91459903a4 (secs 1, 3).

A parity word is a `List Bool` read left to right, `true` = odd letter `O`,
`false` = even letter `E`. The debt satisfies `d [] = 0`, `d (w ++ [E]) = d w`,
`d (w ++ [O]) = 3 d w + 2^|w|`; `o` counts odd letters and `e = 3^o - d`. -/

namespace CollatzConjecture.FixedPaddingDichotomy

/-- Debt computed on the reversed word (newest letter first). -/
def dR : List Bool → ℕ
  | [] => 0
  | false :: w => dR w
  | true :: w => 3 * dR w + 2 ^ w.length

/-- The word debt. -/
def d (w : List Bool) : ℕ := dR w.reverse

/-- Number of odd letters. -/
def o (w : List Bool) : ℕ := w.count true

/-- `e = 3^o - d`, over `ℤ`. -/
def e (w : List Bool) : ℤ := 3 ^ o w - d w

theorem d_nil : d [] = 0 := rfl

theorem d_even (w : List Bool) : d (w ++ [false]) = d w := by
  simp [d, dR]

theorem d_odd (w : List Bool) : d (w ++ [true]) = 3 * d w + 2 ^ w.length := by
  simp [d, dR]

lemma len_split (u : List Bool) : u.length = u.count true + u.count false := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp <;> omega

lemma dR_lower (u : List Bool) : (3 : ℤ) ^ u.count true - 2 ^ u.count true ≤ dR u := by
  induction u with
  | nil => simp [dR]
  | cons b u ih =>
    cases b
    · simpa [dR, List.count_cons] using ih
    · have hc : (2 : ℤ) ^ u.count true ≤ 2 ^ u.length :=
        pow_le_pow_right₀ (by norm_num) (List.count_le_length)
      simp only [dR, List.count_cons_self, pow_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      linarith

lemma dR_upper (u : List Bool) :
    (dR u : ℤ) ≤ 2 ^ u.count false * (3 ^ u.count true - 2 ^ u.count true) := by
  induction u with
  | nil => simp [dR]
  | cons b u ih =>
    have hX : (0 : ℤ) ≤ 3 ^ u.count true - 2 ^ u.count true :=
      sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    have h2 : (0 : ℤ) ≤ 2 ^ u.count false := by positivity
    cases b
    · have c1 : (false :: u).count true = u.count true := by simp
      have c2 : (false :: u).count false = u.count false + 1 := by simp
      rw [c1, c2, pow_succ]
      simp only [dR]
      nlinarith
    · have c1 : (true :: u).count true = u.count true + 1 := by simp
      have c2 : (true :: u).count false = u.count false := by simp
      rw [c1, c2]
      simp only [dR]
      rw [len_split u, pow_add]
      push_cast
      rw [pow_succ, pow_succ]
      nlinarith

/-- `e(w) ≤ 2^o(w)`. -/
theorem e_le (w : List Bool) : e w ≤ 2 ^ o w := by
  have := dR_lower w.reverse
  simp only [List.count_reverse] at this
  unfold e d o; linarith

/-- `e(w) ≥ 3^o - 2^(|w|-o) (3^o - 2^o)`. -/
theorem e_ge (w : List Bool) :
    (3 : ℤ) ^ o w - 2 ^ (w.length - o w) * (3 ^ o w - 2 ^ o w) ≤ e w := by
  have := dR_upper w.reverse
  simp only [List.count_reverse] at this
  have hl : w.length - o w = w.count false := by rw [len_split w]; unfold o; omega
  rw [hl]; unfold e d o; linarith

/-- `xi = -1` in grade form: `d(A) - 3^o(A) - d(B) = -3^o(B)` iff `e(A) = e(B)`. -/
theorem grade_iff (A B : List Bool) (_h : A.length = B.length) :
    ((d A : ℤ) - 3 ^ o A - d B = -3 ^ o B) ↔ e A = e B := by
  unfold e; constructor <;> intro h <;> linarith

/-- Abstract forcing: a long enough ternary clock rules out the `xi ≠ -1` trajectory bound. -/
theorem forcing (K s g : ℤ) (p C : ℕ) (ξ : ℤ)
    (hK : (3 / 2 : ℚ) ^ (K - 1 - s) > 3 ^ p * (2 ^ (C + 1) * 3 ^ C + 2 ^ C + 1))
    (hg : -s ≤ g) (hξ : |ξ| ≤ 2 ^ (C + 1) * 3 ^ C + 2 ^ C) (_h1 : ξ ≠ -1) :
    ¬ (3 / 2 : ℚ) ^ (K - 1 + g) ≤ 3 ^ p * |(ξ + 1 : ℚ)| := by
  intro h
  have hmono : (3 / 2 : ℚ) ^ (K - 1 - s) ≤ (3 / 2 : ℚ) ^ (K - 1 + g) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hξq : |(ξ : ℚ)| ≤ 2 ^ (C + 1) * 3 ^ C + 2 ^ C := by exact_mod_cast hξ
  have habs : |(ξ + 1 : ℚ)| ≤ 2 ^ (C + 1) * 3 ^ C + 2 ^ C + 1 :=
    (abs_add_le _ _).trans (by simpa using hξq)
  have h3 : (0 : ℚ) < 3 ^ p := by positivity
  have := mul_le_mul_of_nonneg_left habs h3.le
  linarith

end CollatzConjecture.FixedPaddingDichotomy
