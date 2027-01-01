import Collatz.Community.Ledger.HeightOneAffineBallot

/-!
# A square bound for the passing parameters of an affine family

For the gate `g C i k := decide (2 ^ i * 256 ^ k < C * 769 ^ k)`, let `K` be the number of
`t < 2 ^ n` whose endpoint `a + 2 ^ e * u * t` passes all `n` prefix tests, with `e ≤ n` and `u`
odd.  Then `450 ^ n * K ^ 2 ≤ C * (2 ^ e) ^ 2 * 1681 ^ n` (`affine_square`).

Take the least odd count `j ≤ n` that the last gate accepts.  Survivors of the shell are at most
the binomial tail from `j`, and the `(26, 15)` weighted tail bound gives
`26 ^ j * 15 ^ (n - j) * tail ≤ 41 ^ n`.  The gate at `j` says `2 ^ n * 256 ^ j < C * 769 ^ j`,
and `769 * 225 ≤ 256 * 676` turns this into `2 ^ n * 225 ^ j ≤ C * 676 ^ j`, that is
`450 ^ n ≤ C * (26 ^ j * 15 ^ (n - j)) ^ 2`.  If the last gate accepts no odd count the shell has
no survivor.  `HeightOneAffineBallot.periodic_affine_count` transfers the shell bound to the
affine family with the factor `2 ^ e`.
-/

namespace CollatzConjecture.HeightOneAffineSquare

open Finset CollatzConjecture.FullHorizonOccupancy
open CollatzConjecture.HeightOnePrefixCount (g prefix_card_le_of_last_gate)
open CollatzConjecture.HeightOneBinomialMoment (upperTail upperTail_weighted)

/-- The gate at odd count `j` pays for the `(26, 15)` weight at `j`. -/
theorem weight_of_gate {C n j : ℕ} (le : j ≤ n) (pass : 2 ^ n * 256 ^ j < C * 769 ^ j) :
    450 ^ n ≤ C * (26 ^ j * 15 ^ (n - j)) ^ 2 := by
  have slope : (769 : ℕ) ^ j * 225 ^ j ≤ 256 ^ j * 676 ^ j := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) j
  have scaled : 2 ^ n * 225 ^ j * 769 ^ j ≤ C * 676 ^ j * 769 ^ j := by
    calc 2 ^ n * 225 ^ j * 769 ^ j = 2 ^ n * (769 ^ j * 225 ^ j) := by ring
      _ ≤ 2 ^ n * (256 ^ j * 676 ^ j) := Nat.mul_le_mul_left _ slope
      _ = 2 ^ n * 256 ^ j * 676 ^ j := by ring
      _ ≤ C * 769 ^ j * 676 ^ j := Nat.mul_le_mul_right _ pass.le
      _ = C * 676 ^ j * 769 ^ j := by ring
  have core : 2 ^ n * 225 ^ j ≤ C * 676 ^ j :=
    Nat.le_of_mul_le_mul_right scaled (Nat.pow_pos (by norm_num))
  have split : n = j + (n - j) := by omega
  calc 450 ^ n = 2 ^ n * 225 ^ j * 225 ^ (n - j) := by
        conv_lhs => rw [show (450 : ℕ) = 2 * 225 by norm_num, mul_pow]
        conv_lhs => rw [split, pow_add, pow_add]
        rw [← pow_add 2, ← split]
        ring
    _ ≤ C * 676 ^ j * 225 ^ (n - j) := Nat.mul_le_mul_right _ core
    _ = C * (26 ^ j * 15 ^ (n - j)) ^ 2 := by
        have left : (676 : ℕ) ^ j = (26 ^ j) ^ 2 := by
          rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
        have right : (225 : ℕ) ^ (n - j) = (15 ^ (n - j)) ^ 2 := by
          rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
        rw [left, right, mul_pow, mul_assoc]

/-- The square bound on the survivors of the dyadic shell. -/
theorem shell_square (C M : ℕ) :
    450 ^ (M + 1) * ((Ico (2 ^ (M + 1)) (2 ^ (M + 1 + 1))).filter
      (fun y => prefixPass (g C) (M + 1) y = true)).card ^ 2 ≤ C * 1681 ^ (M + 1) := by
  by_cases some : ∃ k, k ≤ M + 1 ∧ g C (M + 1) k = true
  · have least := Nat.find_spec some
    have closed : ∀ k, k < Nat.find some → g C (M + 1) k = false := by
      intro k below
      have not := Nat.find_min some below
      have inside : k ≤ M + 1 := by omega
      cases value : g C (M + 1) k with
      | false => rfl
      | true => exact absurd ⟨inside, value⟩ not
    have tail : ((Ico (2 ^ (M + 1)) (2 ^ (M + 1 + 1))).filter
        (fun y => prefixPass (g C) (M + 1) y = true)).card ≤ upperTail (M + 1) (Nat.find some) :=
      prefix_card_le_of_last_gate (g C) closed
    have weighted := upperTail_weighted (a := 26) (b := 15) (by norm_num) (M + 1) (Nat.find some)
    have weight := weight_of_gate least.1 (of_decide_eq_true least.2)
    calc 450 ^ (M + 1) * _ ^ 2
        ≤ 450 ^ (M + 1) * upperTail (M + 1) (Nat.find some) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left tail 2)
      _ ≤ C * (26 ^ Nat.find some * 15 ^ (M + 1 - Nat.find some)) ^ 2 *
            upperTail (M + 1) (Nat.find some) ^ 2 := Nat.mul_le_mul_right _ weight
      _ = C * (26 ^ Nat.find some * 15 ^ (M + 1 - Nat.find some) *
            upperTail (M + 1) (Nat.find some)) ^ 2 := by ring
      _ ≤ C * ((26 + 15) ^ (M + 1)) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left weighted 2)
      _ = C * 1681 ^ (M + 1) := by
          rw [← pow_mul, Nat.mul_comm (M + 1) 2, pow_mul]; norm_num
  · have closed : ∀ k, k < M + 1 + 1 → g C (M + 1) k = false := by
      intro k below
      cases value : g C (M + 1) k with
      | false => rfl
      | true => exact absurd ⟨k, by omega, value⟩ some
    have tail := prefix_card_le_of_last_gate (g C) closed
    have empty : ∑ k ∈ (range (M + 1 + 1)).filter (fun k => M + 1 + 1 ≤ k), (M + 1).choose k = 0 := by
      apply sum_eq_zero
      intro k member
      have parts := mem_filter.mp member
      have below := mem_range.mp parts.1
      omega
    rw [empty] at tail
    rw [Nat.le_zero.mp tail]
    simp

/-- The square bound for an affine family, for every length including `n = 0`. -/
theorem affine_square_all {n C e a u : ℕ} (C_pos : 0 < C) (e_le : e ≤ n) (odd : Odd u) :
    450 ^ n * ((range (2 ^ n)).filter
      (fun t => prefixPass (g C) n (a + 2 ^ e * u * t) = true)).card ^ 2 ≤
        C * (2 ^ e) ^ 2 * 1681 ^ n := by
  cases n with
  | zero =>
    have e_zero : e = 0 := by omega
    subst e_zero
    have few : ((range (2 ^ 0)).filter
        (fun t => prefixPass (g C) 0 (a + 2 ^ 0 * u * t) = true)).card ≤ 1 := by
      calc _ ≤ (range (2 ^ 0)).card := card_filter_le _ _
        _ = 1 := by simp
    have square := Nat.pow_le_pow_left few 2
    calc 450 ^ 0 * _ ^ 2 ≤ 450 ^ 0 * 1 ^ 2 := Nat.mul_le_mul_left _ square
      _ = 1 := by norm_num
      _ ≤ C * (2 ^ 0) ^ 2 * 1681 ^ 0 := by simp; omega
  | succ M =>
    rw [HeightOneAffineBallot.periodic_affine_count _ e_le odd]
    have fewer : ((Ico (2 ^ (M + 1)) (2 ^ (M + 1 + 1))).filter
        (fun y => y % 2 ^ e = a % 2 ^ e ∧ prefixPass (g C) (M + 1) y = true)).card ≤
        ((Ico (2 ^ (M + 1)) (2 ^ (M + 1 + 1))).filter
          (fun y => prefixPass (g C) (M + 1) y = true)).card := by
      apply card_le_card
      intro y member
      simp only [mem_filter] at member ⊢
      exact ⟨member.1, member.2.2⟩
    calc 450 ^ (M + 1) * (2 ^ e * _) ^ 2
        = (2 ^ e) ^ 2 * (450 ^ (M + 1) * _ ^ 2) := by ring
      _ ≤ (2 ^ e) ^ 2 * (450 ^ (M + 1) * _ ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fewer 2))
      _ ≤ (2 ^ e) ^ 2 * (C * 1681 ^ (M + 1)) := Nat.mul_le_mul_left _ (shell_square C M)
      _ = C * (2 ^ e) ^ 2 * 1681 ^ (M + 1) := by ring

/-- The ticket's statement: `n > 0`, `C > 0`, `e ≤ n`, `u` odd. -/
theorem affine_square {n C e a u : ℕ} (_n_pos : 0 < n) (C_pos : 0 < C) (e_le : e ≤ n)
    (odd : Odd u) :
    450 ^ n * ((range (2 ^ n)).filter
      (fun t => prefixPass (g C) n (a + 2 ^ e * u * t) = true)).card ^ 2 ≤
        C * (2 ^ e) ^ 2 * 1681 ^ n :=
  affine_square_all C_pos e_le odd

/-! ## Control at `n = C = u = 1`, `e = a = 0` -/

/-- Exactly one of the two parameters passes. -/
theorem control_count :
    ((range (2 ^ 1)).filter
      (fun t => prefixPass (g 1) 1 (0 + 2 ^ 0 * 1 * t) = true)).card = 1 := by
  decide

/-- The bound holds there with `1681`. -/
theorem control_holds :
    450 ^ 1 * ((range (2 ^ 1)).filter
      (fun t => prefixPass (g 1) 1 (0 + 2 ^ 0 * 1 * t) = true)).card ^ 2 ≤
        1 * (2 ^ 0) ^ 2 * 1681 ^ 1 :=
  affine_square (by norm_num) (by norm_num) (by norm_num) (by decide)

/-- With `225` in place of `1681` it fails. -/
theorem control_225_fails :
    ¬ 450 ^ 1 * ((range (2 ^ 1)).filter
      (fun t => prefixPass (g 1) 1 (0 + 2 ^ 0 * 1 * t) = true)).card ^ 2 ≤
        1 * (2 ^ 0) ^ 2 * 225 ^ 1 := by
  rw [control_count]
  norm_num

#print axioms affine_square
#print axioms affine_square_all
#print axioms shell_square
#print axioms weight_of_gate
#print axioms control_count
#print axioms control_225_fails

end CollatzConjecture.HeightOneAffineSquare
