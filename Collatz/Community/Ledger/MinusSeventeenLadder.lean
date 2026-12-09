import Collatz.Ledger.TriplingJointReturnClosure

/-! # The ladder on the negative-cycle line `-17`

`-17` is a 2-adic cycle point of the shortcut map of period eleven with seven odd
steps: `-17 → -25 → -37 → -55 → -82 → -41 → -61 → -91 → -136 → -68 → -34 → -17`.
On its line the block is `2048 m - 17 ↦ 2187 m - 17`, so
`T^(11j) (2048^j k - 17) = 2187^j k - 17`. Since `-17 ≡ 1 (mod 9)`, this line meets the
tripling pairs `c ↦ 9c - 1`; `extendedTriplingWeight` charges `n ≡ -17 (mod 2^40)`. -/

namespace CollatzConjecture.MinusSeventeenLadder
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

/-- One turn of the cycle through `-17`: `2048 m - 17 ↦ 2187 m - 17` in eleven shortcuts. -/
theorem block (m : ℕ) (hm : 1 ≤ m) :
    shortcutStep^[11] (2048 * m - 17) = 2187 * m - 17 := by
  have s1 : shortcutStep (2048 * m - 17) = 3072 * m - 25 := by
    rw [step_eval, if_neg (by omega)]; omega
  have s2 : shortcutStep (3072 * m - 25) = 4608 * m - 37 := by
    rw [step_eval, if_neg (by omega)]; omega
  have s3 : shortcutStep (4608 * m - 37) = 6912 * m - 55 := by
    rw [step_eval, if_neg (by omega)]; omega
  have s4 : shortcutStep (6912 * m - 55) = 10368 * m - 82 := by
    rw [step_eval, if_neg (by omega)]; omega
  have s5 : shortcutStep (10368 * m - 82) = 5184 * m - 41 := by
    rw [step_eval, if_pos (by omega)]; omega
  have s6 : shortcutStep (5184 * m - 41) = 7776 * m - 61 := by
    rw [step_eval, if_neg (by omega)]; omega
  have s7 : shortcutStep (7776 * m - 61) = 11664 * m - 91 := by
    rw [step_eval, if_neg (by omega)]; omega
  have s8 : shortcutStep (11664 * m - 91) = 17496 * m - 136 := by
    rw [step_eval, if_neg (by omega)]; omega
  have s9 : shortcutStep (17496 * m - 136) = 8748 * m - 68 := by
    rw [step_eval, if_pos (by omega)]; omega
  have s10 : shortcutStep (8748 * m - 68) = 4374 * m - 34 := by
    rw [step_eval, if_pos (by omega)]; omega
  have s11 : shortcutStep (4374 * m - 34) = 2187 * m - 17 := by
    rw [step_eval, if_pos (by omega)]; omega
  simp only [iterate_succ, iterate_zero, comp_apply, id]
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]

/-- The ladder on the `-17` line. -/
theorem ladder (j : ℕ) : ∀ k : ℕ, 1 ≤ k →
    shortcutStep^[11 * j] (2048 ^ j * k - 17) = 2187 ^ j * k - 17 := by
  induction j with
  | zero => intro k _; simp
  | succ j ih =>
    intro k hk
    have pos : 1 ≤ 2048 ^ j * k := Nat.mul_pos (by positivity) hk
    rw [show 11 * (j + 1) = 11 * j + 11 by ring, iterate_add_apply,
      show 2048 ^ (j + 1) * k = 2048 * (2048 ^ j * k) by ring, block _ pos,
      show 2187 * (2048 ^ j * k) = 2048 ^ j * (2187 * k) by ring, ih (2187 * k) (by omega)]
    congr 1
    ring

/-- Labels on the `-17` line: `P (2^(11j)·k - 17) ↔ P (3^(7j)·k - 17)`. -/
theorem label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (j k : ℕ) (hk : 1 ≤ k) :
    P (2048 ^ j * k - 17) ↔ P (2187 ^ j * k - 17) := by
  rw [label_iterate hp (11 * j), ladder j k hk]

end CollatzConjecture.MinusSeventeenLadder

#print axioms CollatzConjecture.MinusSeventeenLadder.block
#print axioms CollatzConjecture.MinusSeventeenLadder.ladder
#print axioms CollatzConjecture.MinusSeventeenLadder.label
