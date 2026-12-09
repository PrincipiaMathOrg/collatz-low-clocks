import Collatz.Ledger.TriplingJointReturnClosure

/-! # The `{-5,-7,-10}` ladder and the width-six upper label

The shortcut map fixes the 2-adic cycle `-7 → -10 → -5 → -7`; on its line the three-step
block is `8m - 7 ↦ 9m - 7`, so `8^j k - 7 ↦ 9^j k - 7` in `3j` steps for every `k ≥ 1`.
In the tied depth-zero width-six family (`TriplingLongEvenReset.width_six_center`),
`z = 2^a (27v) - 1` and the open upper label is `9z+2 = 243·2^a v - 7`, which this ladder
carries to `9^j (243·2^r v) - 7` for `a = 3j + r`. -/

namespace CollatzConjecture.MinusSevenLadder
open Function

private theorem step_eval (n : ℕ) :
    shortcutStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  unfold shortcutStep
  split_ifs <;> simp_all [Nat.even_iff]

/-- One turn of the cycle `-7 → -10 → -5 → -7`: `8m - 7 ↦ 9m - 7`. -/
theorem three_steps (m : ℕ) (hm : 1 ≤ m) : shortcutStep^[3] (8 * m - 7) = 9 * m - 7 := by
  have s1 : shortcutStep (8 * m - 7) = 12 * m - 10 := by
    rw [step_eval, if_neg (by omega)]; omega
  have s2 : shortcutStep (12 * m - 10) = 6 * m - 5 := by
    rw [step_eval, if_pos (by omega)]; omega
  have s3 : shortcutStep (6 * m - 5) = 9 * m - 7 := by
    rw [step_eval, if_neg (by omega)]; omega
  simp only [iterate_succ, iterate_zero, comp_apply, id]
  rw [s1, s2, s3]

/-- The ladder on the `-7` line: `8^j k - 7 ↦ 9^j k - 7` in `3j` steps. -/
theorem ladder (j : ℕ) : ∀ k : ℕ, 1 ≤ k → shortcutStep^[3 * j] (8 ^ j * k - 7) = 9 ^ j * k - 7 := by
  induction j with
  | zero => intro k _; simp
  | succ j ih =>
    intro k hk
    have pos : 1 ≤ 8 ^ j * k := Nat.mul_pos (by positivity) hk
    rw [show 3 * (j + 1) = 3 * j + 3 by ring, iterate_add_apply,
      show 8 ^ (j + 1) * k = 8 * (8 ^ j * k) by ring, three_steps _ pos,
      show 9 * (8 ^ j * k) = 8 ^ j * (9 * k) by ring, ih (9 * k) (by omega)]
    congr 1
    ring

theorem label_iterate {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) :
    ∀ (n x : ℕ), P x ↔ P (shortcutStep^[n] x) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; rw [iterate_succ_apply]; exact (hp x).trans (ih _)

/-- Width-six upper label on the ladder: for `z = 2^(3j+r) (27v) - 1`,
`P(9z+2) ↔ P(9^j (243·2^r v) - 7)`. -/
theorem width_six_upper {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (j r v : ℕ) (hv : 0 < v) :
    P (9 * (2 ^ (3 * j + r) * (27 * v) - 1) + 2) ↔ P (9 ^ j * (243 * (2 ^ r * v)) - 7) := by
  have pos : 1 ≤ 243 * (2 ^ r * v) := by
    have : 0 < 2 ^ r * v := Nat.mul_pos (by positivity) hv
    omega
  have e8 : (2 : ℕ) ^ (3 * j + r) = 8 ^ j * 2 ^ r := by
    rw [pow_add, pow_mul]; norm_num
  have eq : 9 * (2 ^ (3 * j + r) * (27 * v) - 1) + 2 = 8 ^ j * (243 * (2 ^ r * v)) - 7 := by
    rw [e8]
    have q : 1 ≤ 8 ^ j * 2 ^ r * (27 * v) :=
      Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) (by omega)
    have r1 : 8 ^ j * (243 * (2 ^ r * v)) = 9 * (8 ^ j * 2 ^ r * (27 * v)) := by ring
    rw [r1]; omega
  rw [eq, label_iterate hp (3 * j), ladder j _ pos]

end CollatzConjecture.MinusSevenLadder

#print axioms CollatzConjecture.MinusSevenLadder.ladder
#print axioms CollatzConjecture.MinusSevenLadder.width_six_upper
