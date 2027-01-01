import Mathlib

/-!
[lean-b] Q(B) B quantization gap for lean-3aed8f936847
(thinking-e n-6478154652, consumer: Q(B)/ChartAsk fibre sign control;
complements the d4fa crossing lemma lean-d4fa357299fe).

With `X = 2x+1`, `Y = 2y+1` odd and `B = Y - 3^(2-D) X` in `ℚ`:
if `D ≥ 2` then `B = (3^(D-2) Y - X) / 3^(D-2)` with even numerator,
so `B = 0` or `|B| ≥ 2 / 3^(D-2)`; if `D < 2` then `B` is an even
integer, so `B = 0` or `|B| ≥ 2`.

Abstract only: concrete fibre/census/flip claims are NOT asserted,
`B < 0` at flips is false in general (n-6e93321c5a) and is not
formalized here, and the step recurrence is lean-d4fa357299fe.
-/

namespace CollatzConjecture.QBQuantization

/-- The Q(B) sign quantity `B = Y - 3^(2-D) X` in `ℚ`. -/
def Bval (X Y : ℤ) (D : ℤ) : ℚ :=
  (Y : ℚ) - (3 : ℚ) ^ (2 - D) * (X : ℚ)

theorem odd_three_pow (k : ℕ) : Odd ((3 : ℤ) ^ k) :=
  (by exact ⟨1, by norm_num⟩ : Odd (3 : ℤ)).pow

/-- Numerator parity for `D = 2 + k`: `3^k Y - X` is even. -/
theorem even_numerator_ge {X Y : ℤ} (hX : Odd X) (hY : Odd Y) (k : ℕ) :
    Even ((3 : ℤ) ^ k * Y - X) :=
  ((odd_three_pow k).mul hY).sub_odd hX

/-- Closed form for `D = 2 + k`. -/
theorem bval_ge (X Y : ℤ) (k : ℕ) :
    Bval X Y (2 + (k : ℤ)) =
      (((3 : ℤ) ^ k * Y - X : ℤ) : ℚ) / ((3 : ℚ) ^ k) := by
  unfold Bval
  have h3 : ((3 : ℚ) ^ k) ≠ 0 := by positivity
  rw [show (2 : ℤ) - (2 + (k : ℤ)) = -(k : ℤ) by ring, zpow_neg, zpow_natCast]
  push_cast
  field_simp

/-- Quantization gap for `D = 2 + k`: nonzero `B` has `|B| ≥ 2 / 3^k`. -/
theorem gap_ge {X Y : ℤ} (hX : Odd X) (hY : Odd Y) (k : ℕ)
    (hB : Bval X Y (2 + (k : ℤ)) ≠ 0) :
    2 / (3 : ℚ) ^ k ≤ |Bval X Y (2 + (k : ℤ))| := by
  obtain ⟨m, hm⟩ := even_numerator_ge hX hY k
  have hm0 : m ≠ 0 := by
    intro h
    apply hB
    rw [bval_ge, hm, h]
    norm_num
  have hm1 : (1 : ℚ) ≤ |(m : ℚ)| := by
    have h : (1 : ℤ) ≤ |m| := abs_pos.mpr hm0
    exact_mod_cast h
  have hpos : (0 : ℚ) < (3 : ℚ) ^ k := by positivity
  rw [bval_ge, hm]
  have hcast : (((m + m : ℤ)) : ℚ) = 2 * (m : ℚ) := by push_cast; ring
  rw [hcast, abs_div, abs_of_pos hpos]
  have : |(2 : ℚ) * (m : ℚ)| = 2 * |(m : ℚ)| := by
    rw [abs_mul]; norm_num
  rw [this]
  gcongr
  linarith

/-- Negative `B` at `D = 2 + k` is at most `-2 / 3^k`. -/
theorem neg_le_ge {X Y : ℤ} (hX : Odd X) (hY : Odd Y) (k : ℕ)
    (hB : Bval X Y (2 + (k : ℤ)) < 0) :
    Bval X Y (2 + (k : ℤ)) ≤ -(2 / (3 : ℚ) ^ k) := by
  have h := gap_ge hX hY k (ne_of_lt hB)
  rw [abs_of_neg hB] at h
  linarith

/-- `B = 0` at `D = 2 + k` iff `X = 3^k Y`. -/
theorem eq_zero_iff_ge (X Y : ℤ) (k : ℕ) :
    Bval X Y (2 + (k : ℤ)) = 0 ↔ X = (3 : ℤ) ^ k * Y := by
  rw [bval_ge, div_eq_zero_iff]
  constructor
  · intro h
    rcases h with h | h
    · have : (3 : ℤ) ^ k * Y - X = 0 := by exact_mod_cast h
      omega
    · exact absurd h (by positivity)
  · intro h
    left
    have : (3 : ℤ) ^ k * Y - X = 0 := by omega
    exact_mod_cast this

/-- Closed form for `D = 2 - e`: `B` is the integer `Y - 3^e X`. -/
theorem bval_le (X Y : ℤ) (e : ℕ) :
    Bval X Y (2 - (e : ℤ)) = ((Y - (3 : ℤ) ^ e * X : ℤ) : ℚ) := by
  unfold Bval
  rw [show (2 : ℤ) - (2 - (e : ℤ)) = (e : ℤ) by ring, zpow_natCast]
  push_cast
  ring

/-- For `D = 2 - e`, `B` is an even integer. -/
theorem even_int_le {X Y : ℤ} (hX : Odd X) (hY : Odd Y) (e : ℕ) :
    ∃ m : ℤ, Bval X Y (2 - (e : ℤ)) = 2 * (m : ℚ) := by
  obtain ⟨m, hm⟩ := hY.sub_odd ((odd_three_pow e).mul hX)
  refine ⟨m, ?_⟩
  rw [bval_le, hm]
  push_cast
  ring

/-- Quantization gap for `D = 2 - e`: nonzero `B` has `|B| ≥ 2`. -/
theorem gap_le {X Y : ℤ} (hX : Odd X) (hY : Odd Y) (e : ℕ)
    (hB : Bval X Y (2 - (e : ℤ)) ≠ 0) :
    (2 : ℚ) ≤ |Bval X Y (2 - (e : ℤ))| := by
  obtain ⟨m, hm⟩ := even_int_le hX hY e
  have hm0 : m ≠ 0 := by
    intro h
    apply hB
    rw [hm, h]
    norm_num
  have hm1 : (1 : ℚ) ≤ |(m : ℚ)| := by
    have h : (1 : ℤ) ≤ |m| := abs_pos.mpr hm0
    exact_mod_cast h
  rw [hm, abs_mul]
  norm_num
  linarith

/-- Negative `B` at `D = 2 - e` is at most `-2`. -/
theorem neg_le_le {X Y : ℤ} (hX : Odd X) (hY : Odd Y) (e : ℕ)
    (hB : Bval X Y (2 - (e : ℤ)) < 0) :
    Bval X Y (2 - (e : ℤ)) ≤ -2 := by
  have h := gap_le hX hY e (ne_of_lt hB)
  rw [abs_of_neg hB] at h
  linarith

/-- `B = 0` at `D = 2 - e` iff `Y = 3^e X`. -/
theorem eq_zero_iff_le (X Y : ℤ) (e : ℕ) :
    Bval X Y (2 - (e : ℤ)) = 0 ↔ Y = (3 : ℤ) ^ e * X := by
  rw [bval_le]
  constructor
  · intro h
    have : Y - (3 : ℤ) ^ e * X = 0 := by exact_mod_cast h
    omega
  · intro h
    have : Y - (3 : ℤ) ^ e * X = 0 := by omega
    exact_mod_cast this

/-- Gap for arbitrary `D ≥ 2`, in the note's `2 / 3^(D-2)` form. -/
theorem gap_of_ge {X Y : ℤ} (hX : Odd X) (hY : Odd Y) {D : ℤ} (hD : 2 ≤ D)
    (hB : Bval X Y D ≠ 0) :
    2 / (3 : ℚ) ^ (D - 2) ≤ |Bval X Y D| := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, D = 2 + (k : ℤ) :=
    ⟨(D - 2).toNat, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
  subst hk
  have h := gap_ge hX hY k hB
  have e : (3 : ℚ) ^ (2 + (k : ℤ) - 2) = (3 : ℚ) ^ k := by
    rw [show (2 : ℤ) + (k : ℤ) - 2 = (k : ℤ) by ring, zpow_natCast]
  rw [e]
  exact h

/-- For arbitrary `D < 2`, `B` is an even integer. -/
theorem even_int_of_lt {X Y : ℤ} (hX : Odd X) (hY : Odd Y) {D : ℤ} (hD : D < 2) :
    ∃ m : ℤ, Bval X Y D = 2 * (m : ℚ) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, D = 2 - (e : ℤ) :=
    ⟨(2 - D).toNat, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
  subst he
  exact even_int_le hX hY e

/-- Gap for arbitrary `D < 2`: nonzero `B` has `|B| ≥ 2`. -/
theorem gap_of_lt {X Y : ℤ} (hX : Odd X) (hY : Odd Y) {D : ℤ} (hD : D < 2)
    (hB : Bval X Y D ≠ 0) :
    (2 : ℚ) ≤ |Bval X Y D| := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, D = 2 - (e : ℤ) :=
    ⟨(2 - D).toNat, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
  subst he
  exact gap_le hX hY e hB

/-- Sharp `D = 3` consequence: negative `B` is at most `-2/3`. -/
theorem neg_le_three {X Y : ℤ} (hX : Odd X) (hY : Odd Y)
    (hB : Bval X Y 3 < 0) :
    Bval X Y 3 ≤ -2 / 3 := by
  have h := neg_le_ge hX hY 1 (by simpa using hB)
  norm_num at h ⊢
  simpa using h

/-- `D = 4` consequence: negative `B` is at most `-2/9`. -/
theorem neg_le_four {X Y : ℤ} (hX : Odd X) (hY : Odd Y)
    (hB : Bval X Y 4 < 0) :
    Bval X Y 4 ≤ -2 / 9 := by
  have h := neg_le_ge hX hY 2 (by simpa using hB)
  norm_num at h ⊢
  simpa using h

/-- `D = 6` consequence: negative `B` is at most `-2/81`. -/
theorem neg_le_six {X Y : ℤ} (hX : Odd X) (hY : Odd Y)
    (hB : Bval X Y 6 < 0) :
    Bval X Y 6 ≤ -2 / 81 := by
  have h := neg_le_ge hX hY 4 (by simpa using hB)
  norm_num at h ⊢
  simpa using h

end CollatzConjecture.QBQuantization
