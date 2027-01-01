import Mathlib

namespace LagariasIntegerTail

/-- Ratio step: for `a ≥ 126`, `(a+1)^14 < 2 * a^14`, cleared of denominators.
Uses `126 * (a+1) ≤ 127 * a` and the exact check `127^14 < 2 * 126^14`. -/
theorem ratio_step {a : ℕ} (ha : 126 ≤ a) : (a + 1) ^ 14 < 2 * a ^ 14 := by
  have hlin : 126 * (a + 1) ≤ 127 * a := by omega
  have hpow : (126 * (a + 1)) ^ 14 ≤ (127 * a) ^ 14 :=
    Nat.pow_le_pow_left hlin 14
  rw [mul_pow, mul_pow] at hpow
  have hexact : 127 ^ 14 < 2 * 126 ^ 14 := by norm_num
  have ha_pos : 0 < a ^ 14 := pow_pos (by omega) 14
  have hlt : 126 ^ 14 * (a + 1) ^ 14 < 126 ^ 14 * (2 * a ^ 14) := by
    calc 126 ^ 14 * (a + 1) ^ 14 ≤ 127 ^ 14 * a ^ 14 := hpow
      _ < (2 * 126 ^ 14) * a ^ 14 :=
          Nat.mul_lt_mul_of_pos_right hexact ha_pos
      _ = 126 ^ 14 * (2 * a ^ 14) := by ring
  exact lt_of_mul_lt_mul_left hlt (Nat.zero_le _)

/-- (1) Tail bound: `13 * 19660800 * a^14 < 2^a` for all `a ≥ 126`. -/
theorem tail_bound {a : ℕ} (ha : 126 ≤ a) :
    13 * 19660800 * a ^ 14 < 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
      have hratio := ratio_step ha
      calc 13 * 19660800 * (a + 1) ^ 14
          < 13 * 19660800 * (2 * a ^ 14) :=
            Nat.mul_lt_mul_of_pos_left hratio (by norm_num)
        _ = 2 * (13 * 19660800 * a ^ 14) := by ring
        _ < 2 * 2 ^ a := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
        _ = 2 ^ (a + 1) := by rw [pow_succ]; ring

/-- (2) Positive-side measure hypothesis, in integer form, gives the gap. -/
theorem gap_pos {a E : ℕ} (ha : 126 ≤ a) (hE : 0 < E)
    (h : 3 ^ a < 19660800 * a ^ 14 * E) :
    13 * 3 ^ a < 2 ^ a * E := by
  calc 13 * 3 ^ a < 13 * (19660800 * a ^ 14 * E) :=
        Nat.mul_lt_mul_of_pos_left h (by norm_num)
    _ = (13 * 19660800 * a ^ 14) * E := by ring
    _ < 2 ^ a * E := Nat.mul_lt_mul_of_pos_right (tail_bound ha) hE

/-- (3) Negative-side measure hypothesis, in integer form, gives the gap. -/
theorem gap_neg {a D : ℕ} (ha : 126 ≤ a) (hD : 0 < D)
    (h : 3 ^ a < 2 * 19660800 * a ^ 14 * D) :
    13 * 3 ^ a < 2 * 2 ^ a * D := by
  calc 13 * 3 ^ a < 13 * (2 * 19660800 * a ^ 14 * D) :=
        Nat.mul_lt_mul_of_pos_left h (by norm_num)
    _ = 2 * ((13 * 19660800 * a ^ 14) * D) := by ring
    _ < 2 * (2 ^ a * D) :=
        Nat.mul_lt_mul_of_pos_left
          (Nat.mul_lt_mul_of_pos_right (tail_bound ha) hD) (by norm_num)
    _ = 2 * 2 ^ a * D := by ring

/-- (4a) Hpos implication from the tail gap `2^a * E > 13 * 3^a`. -/
theorem hpos_of_tail {a E : ℕ} (_ha : 126 ≤ a)
    (h : 13 * 3 ^ a < 2 ^ a * E) :
    416 * 3 ^ a < 171 * E * 2 ^ a := by
  have h171 := Nat.mul_lt_mul_of_pos_left h (show 0 < 171 by norm_num)
  nlinarith [h171, pow_pos (show (0:ℕ) < 3 by norm_num) a]

/-- (4b) Hpos implication from the finite-range hypothesis
`2 * 2^a * E > 5 * 3^a` (the finite check itself is an explicit hypothesis,
not proved here). -/
theorem hpos_of_finite {a E : ℕ} (_h2 : 2 ≤ a) (_h126 : a < 126)
    (_h3 : a ≠ 3) (_h5 : a ≠ 5)
    (h : 5 * 3 ^ a < 2 * 2 ^ a * E) :
    416 * 3 ^ a < 171 * E * 2 ^ a := by
  have h171 := Nat.mul_lt_mul_of_pos_left h (show 0 < 171 by norm_num)
  nlinarith [h171, pow_pos (show (0:ℕ) < 3 by norm_num) a]

/-- (4c) Hneg implication from `2 * 2^a * D > 13 * 3^a`. -/
theorem hneg_of_gap {a D : ℕ}
    (h : 13 * 3 ^ a < 2 * 2 ^ a * D) :
    272 * 3 ^ a < 45 * D * 2 ^ a := by
  have h45 := Nat.mul_lt_mul_of_pos_left h (show 0 < 45 by norm_num)
  nlinarith [h45, pow_pos (show (0:ℕ) < 3 by norm_num) a]

end LagariasIntegerTail
