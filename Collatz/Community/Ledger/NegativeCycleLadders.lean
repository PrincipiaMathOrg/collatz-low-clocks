import Collatz.Ledger.TriplingJointReturnClosure

/-! # Ladders on the negative-cycle lines `-5` and `-10`

The shortcut map has the 2-adic cycle `-5 → -7 → -10 → -5`. On its lines the
three-step blocks are `8m-5 ↦ 9m-5` and `8m-10 ↦ 9m-10`, so for every cofactor
`8^j k - 5 ↦ 9^j k - 5` and `8^j k - 10 ↦ 9^j k - 10` in `3j` shortcuts.

Two residual labels of the tripling route sit on these lines:
* lower-first, `32 ∣ k` (`TriplingLowerFirstCommonGap`): `Z = 3^11·2^28·v`, and
  `T^28 (Z-5) = 3^30 v - 7`;
* tied widths five and seven (`TriplingTiedFiveSevenLink`): the upper label
  `9X-10` with `X = 2^(3j+r) v` moves to `9^(j+1)·2^r v - 10`. -/

namespace CollatzConjecture.NegativeCycleLadders
open Function

private theorem step_eval (n : ℕ) :
    shortcutStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  unfold shortcutStep
  split_ifs <;> simp_all [Nat.even_iff]

theorem label_iterate {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) :
    ∀ (n x : ℕ), P x ↔ P (shortcutStep^[n] x) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; rw [iterate_succ_apply]; exact (hp x).trans (ih _)

/-- One turn of the cycle through `-5`: `8m - 5 ↦ 9m - 5`. -/
theorem five_three (m : ℕ) (hm : 1 ≤ m) : shortcutStep^[3] (8 * m - 5) = 9 * m - 5 := by
  have s1 : shortcutStep (8 * m - 5) = 12 * m - 7 := by
    rw [step_eval, if_neg (by omega)]; omega
  have s2 : shortcutStep (12 * m - 7) = 18 * m - 10 := by
    rw [step_eval, if_neg (by omega)]; omega
  have s3 : shortcutStep (18 * m - 10) = 9 * m - 5 := by
    rw [step_eval, if_pos (by omega)]; omega
  simp only [iterate_succ, iterate_zero, comp_apply, id]
  rw [s1, s2, s3]

/-- One turn of the cycle through `-10`: `8m - 10 ↦ 9m - 10`. -/
theorem ten_three (m : ℕ) (hm : 2 ≤ m) : shortcutStep^[3] (8 * m - 10) = 9 * m - 10 := by
  have s1 : shortcutStep (8 * m - 10) = 4 * m - 5 := by
    rw [step_eval, if_pos (by omega)]; omega
  have s2 : shortcutStep (4 * m - 5) = 6 * m - 7 := by
    rw [step_eval, if_neg (by omega)]; omega
  have s3 : shortcutStep (6 * m - 7) = 9 * m - 10 := by
    rw [step_eval, if_neg (by omega)]; omega
  simp only [iterate_succ, iterate_zero, comp_apply, id]
  rw [s1, s2, s3]

/-- The ladder on the `-5` line. -/
theorem five_ladder (j : ℕ) : ∀ k : ℕ, 1 ≤ k →
    shortcutStep^[3 * j] (8 ^ j * k - 5) = 9 ^ j * k - 5 := by
  induction j with
  | zero => intro k _; simp
  | succ j ih =>
    intro k hk
    have pos : 1 ≤ 8 ^ j * k := Nat.mul_pos (by positivity) hk
    rw [show 3 * (j + 1) = 3 * j + 3 by ring, iterate_add_apply,
      show 8 ^ (j + 1) * k = 8 * (8 ^ j * k) by ring, five_three _ pos,
      show 9 * (8 ^ j * k) = 8 ^ j * (9 * k) by ring, ih (9 * k) (by omega)]
    congr 1
    ring

/-- The ladder on the `-10` line. -/
theorem ten_ladder (j : ℕ) : ∀ k : ℕ, 2 ≤ k →
    shortcutStep^[3 * j] (8 ^ j * k - 10) = 9 ^ j * k - 10 := by
  induction j with
  | zero => intro k _; simp
  | succ j ih =>
    intro k hk
    have pos : 2 ≤ 8 ^ j * k :=
      le_trans hk (Nat.le_mul_of_pos_left k (by positivity))
    rw [show 3 * (j + 1) = 3 * j + 3 by ring, iterate_add_apply,
      show 8 ^ (j + 1) * k = 8 * (8 ^ j * k) by ring, ten_three _ pos,
      show 9 * (8 ^ j * k) = 8 ^ j * (9 * k) by ring, ih (9 * k) (by omega)]
    congr 1
    ring

/-- Lower-first gap-four label: `T^28 (3^11·2^28·v - 5) = 3^30 v - 7`. -/
theorem gapFour_shift (v : ℕ) (hv : 0 < v) :
    shortcutStep^[28] (3 ^ 11 * 2 ^ 28 * v - 5) = 3 ^ 30 * v - 7 := by
  have e : 3 ^ 11 * 2 ^ 28 * v = 8 ^ 9 * (2 * 3 ^ 11 * v) := by
    rw [show (2 : ℕ) ^ 28 = 8 ^ 9 * 2 by norm_num]; ring
  have pos : 1 ≤ 2 * 3 ^ 11 * v := by
    have : 0 < 2 * 3 ^ 11 * v := by positivity
    omega
  show shortcutStep^[3 * 9 + 1] (3 ^ 11 * 2 ^ 28 * v - 5) = 3 ^ 30 * v - 7
  rw [iterate_succ_apply', e, five_ladder 9 _ pos]
  have e2 : 9 ^ 9 * (2 * 3 ^ 11 * v) = 2 * (3 ^ 29 * v) := by
    rw [show (9 : ℕ) ^ 9 = 3 ^ 18 by norm_num]; ring
  have e3 : 3 ^ 30 * v = 3 * (3 ^ 29 * v) := by ring
  have hw : 3 ≤ 3 ^ 29 * v :=
    le_trans (by norm_num) (Nat.le_mul_of_pos_right (3 ^ 29) hv)
  rw [e2, e3]
  generalize 3 ^ 29 * v = w at hw ⊢
  rw [step_eval, if_neg (by omega)]
  omega

theorem gapFour_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (v : ℕ) (hv : 0 < v) :
    P (3 ^ 11 * 2 ^ 28 * v - 5) ↔ P (3 ^ 30 * v - 7) := by
  rw [label_iterate hp 28, gapFour_shift v hv]

/-- Widths five and seven: the upper label `9X - 10` with `X = 2^(3j+r) v`. -/
theorem fiveSeven_upper {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (j r v : ℕ) (hv : 0 < v) :
    P (9 * (2 ^ (3 * j + r) * v) - 10) ↔ P (9 ^ j * (9 * (2 ^ r * v)) - 10) := by
  have pos : 2 ≤ 9 * (2 ^ r * v) := by
    have : 0 < 2 ^ r * v := Nat.mul_pos (by positivity) hv
    omega
  have e8 : (2 : ℕ) ^ (3 * j + r) = 8 ^ j * 2 ^ r := by
    rw [pow_add, pow_mul]; norm_num
  have e : 9 * (2 ^ (3 * j + r) * v) = 8 ^ j * (9 * (2 ^ r * v)) := by
    rw [e8]; ring
  rw [e, label_iterate hp (3 * j), ten_ladder j _ pos]

end CollatzConjecture.NegativeCycleLadders

#print axioms CollatzConjecture.NegativeCycleLadders.five_ladder
#print axioms CollatzConjecture.NegativeCycleLadders.ten_ladder
#print axioms CollatzConjecture.NegativeCycleLadders.gapFour_shift
#print axioms CollatzConjecture.NegativeCycleLadders.fiveSeven_upper
