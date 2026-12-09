import Mathlib

/-!
Uniform adjacent-degree size bounds for the three positive binomial sums
in rStation Collatz paper 277, section 1.  These are supporting estimates
for the existing Cycle Arithmetic growth argument, not a growth theorem.
The shifted sum is defined directly; its identity with P(1-w) is a separate
Padé identity, not an assumption hidden in these bounds.
-/

namespace CollatzConjecture.PadeAdjacentSwitch

open Finset

/-- The positive numerator sum, equal to P(-r) for the usual signed P. -/
def numeratorSize (N p q r : ℕ) : ℕ :=
  ∑ j ∈ range (p + 1),
    (p + q - j).choose q * (N + q).choose j * r ^ j

/-- The positive sum in the shifted numerator formula. -/
def shiftedNumeratorSize (N p q r : ℕ) : ℕ :=
  ∑ j ∈ range (p + 1),
    (N + q).choose j * (N - 1 - j).choose (p - j) * r ^ j

/-- The denominator majorant at an argument of absolute value r. -/
def denominatorSize (N p q r : ℕ) : ℕ :=
  ∑ j ∈ range (q + 1),
    (p + q - j).choose p * (N - p - 1 + j).choose j * r ^ j

private theorem choose_bottom_succ_le (n k : ℕ) :
    n.choose (k + 1) ≤ n * n.choose k := by
  calc
    n.choose (k + 1) ≤ n.choose (k + 1) * (k + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    _ = n.choose k * (n - k) := Nat.choose_succ_right_eq n k
    _ ≤ n.choose k * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = n * n.choose k := Nat.mul_comm _ _

private theorem choose_top_succ_le {n k : ℕ} (hk : k ≤ n) :
    (n + 1).choose k ≤ (n + 1) * n.choose k := by
  calc
    (n + 1).choose k ≤ (n + 1).choose k * (n + 1 - k) :=
      Nat.le_mul_of_pos_right _ (by omega)
    _ = n.choose k * (n + 1) := (Nat.choose_mul_succ_eq n k).symm
    _ = (n + 1) * n.choose k := Nat.mul_comm _ _

private theorem choose_both_succ_le (n k : ℕ) :
    (n + 1).choose (k + 1) ≤ (n + 1) * n.choose k := by
  calc
    (n + 1).choose (k + 1) ≤ (k + 1) * (n + 1).choose (k + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    _ = (n + 1) * n.choose k := by
      simpa only [Nat.mul_comm] using (Nat.add_one_mul_choose_eq n k).symm

private theorem constant_le_sum (f : ℕ → ℕ) (p : ℕ) :
    f 0 ≤ ∑ j ∈ range (p + 1), f j :=
  single_le_sum (fun _ _ => Nat.zero_le _) (by simp)

/-- Increasing the numerator degree by one costs at most (r+1)(N+q).
The estimate holds without a lower bound on q or on r. -/
theorem numerator_switch {N p : ℕ} (hp : p < N) (q r : ℕ) :
    numeratorSize N (p + 1) q r ≤
      (r + 1) * (N + q) * numeratorSize N p q r := by
  let f := fun j => (p + q - j).choose q * (N + q).choose j * r ^ j
  have hc : (p + 1 + q).choose q ≤ (N + q) * (∑ j ∈ range (p + 1), f j) := by
    have ht := choose_top_succ_le (n := p + q) (k := q) (by omega)
    have hf : (p + q).choose q ≤ ∑ j ∈ range (p + 1), f j := by
      simpa [f] using constant_le_sum f p
    calc
      _ = (p + q + 1).choose q := by congr 1; omega
      _ ≤ (p + q + 1) * (p + q).choose q := ht
      _ ≤ (N + q) * (p + q).choose q :=
        Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.mul_le_mul_left _ hf
  have hs :
      (∑ j ∈ range (p + 1),
        (p + 1 + q - (j + 1)).choose q *
          (N + q).choose (j + 1) * r ^ (j + 1)) ≤
      r * (N + q) * (∑ j ∈ range (p + 1), f j) := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j _
    rw [show p + 1 + q - (j + 1) = p + q - j by omega, pow_succ]
    have h := Nat.mul_le_mul_right (r ^ j * r)
      (Nat.mul_le_mul_left ((p + q - j).choose q)
        (choose_bottom_succ_le (N + q) j))
    simpa only [f, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  unfold numeratorSize
  rw [sum_range_succ']
  simp only [Nat.sub_zero, Nat.choose_zero_right, pow_zero, Nat.mul_one]
  change (∑ j ∈ range (p + 1), _) + (p + 1 + q).choose q ≤ _
  calc
    _ ≤ r * (N + q) * (∑ j ∈ range (p + 1), f j) +
        (N + q) * (∑ j ∈ range (p + 1), f j) := Nat.add_le_add hs hc
    _ = _ := by dsimp [f]; ring

/-- The same uniform factor controls the positive shifted numerator sum. -/
theorem shifted_numerator_switch (N p q r : ℕ) :
    shiftedNumeratorSize N (p + 1) q r ≤
      (r + 1) * (N + q) * shiftedNumeratorSize N p q r := by
  let f := fun j => (N + q).choose j * (N - 1 - j).choose (p - j) * r ^ j
  have hc : (N - 1).choose (p + 1) ≤ (N + q) * (∑ j ∈ range (p + 1), f j) := by
    have hf : (N - 1).choose p ≤ ∑ j ∈ range (p + 1), f j := by
      simpa [f] using constant_le_sum f p
    calc
      _ ≤ (N - 1) * (N - 1).choose p := choose_bottom_succ_le _ _
      _ ≤ (N + q) * (N - 1).choose p := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.mul_le_mul_left _ hf
  have hs :
      (∑ j ∈ range (p + 1),
        (N + q).choose (j + 1) *
          (N - 1 - (j + 1)).choose (p + 1 - (j + 1)) * r ^ (j + 1)) ≤
      r * (N + q) * (∑ j ∈ range (p + 1), f j) := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j _
    rw [show p + 1 - (j + 1) = p - j by omega, pow_succ]
    have htop := Nat.choose_mono (p - j)
      (show N - 1 - (j + 1) ≤ N - 1 - j by omega)
    have h := Nat.mul_le_mul_right (r ^ j * r)
      (Nat.mul_le_mul (choose_bottom_succ_le (N + q) j) htop)
    simpa only [f, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  unfold shiftedNumeratorSize
  rw [sum_range_succ']
  simp only [Nat.sub_zero, Nat.choose_zero_right, pow_zero, Nat.one_mul, Nat.mul_one]
  change (∑ j ∈ range (p + 1), _) + (N - 1).choose (p + 1) ≤ _
  calc
    _ ≤ r * (N + q) * (∑ j ∈ range (p + 1), f j) +
        (N + q) * (∑ j ∈ range (p + 1), f j) := Nat.add_le_add hs hc
    _ = _ := by dsimp [f]; ring

/-- The denominator has no argument-dependent switch penalty. -/
theorem denominator_switch {N p : ℕ} (hp : p < N) (q r : ℕ) :
    denominatorSize N (p + 1) q r ≤
      (N + q) * denominatorSize N p q r := by
  unfold denominatorSize
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j hj
  have hjq : j ≤ q := by have := mem_range.mp hj; omega
  rw [show p + 1 + q - j = (p + q - j) + 1 by omega]
  have hf : (p + q - j + 1).choose (p + 1) ≤
      (N + q) * (p + q - j).choose p := by
    exact (choose_both_succ_le _ _).trans (Nat.mul_le_mul_right _ (by omega))
  have hs : (N - (p + 1) - 1 + j).choose j ≤
      (N - p - 1 + j).choose j :=
    Nat.choose_mono j (by omega)
  have h := Nat.mul_le_mul_right (r ^ j) (Nat.mul_le_mul hf hs)
  simpa only [Nat.mul_assoc] using h

theorem numerator_switch_eight {N p : ℕ} (hp : p < N) (q : ℕ) :
    numeratorSize N (p + 1) q 8 ≤ 9 * (N + q) * numeratorSize N p q 8 :=
  numerator_switch hp q 8

theorem shifted_numerator_switch_eight (N p q : ℕ) :
    shiftedNumeratorSize N (p + 1) q 8 ≤
      9 * (N + q) * shiftedNumeratorSize N p q 8 :=
  shifted_numerator_switch N p q 8

/-- The signed numerator from the explicit binomial formula. -/
def numerator (N p q : ℕ) (z : ℤ) : ℤ :=
  ∑ j ∈ range (p + 1), (-1) ^ j *
    ((p + q - j).choose q : ℤ) * ((N + q).choose j : ℤ) * z ^ j

/-- The shifted formula, without asserting the separate Padé identity. -/
def shiftedNumeratorForm (N p q : ℕ) (w : ℤ) : ℤ :=
  ∑ j ∈ range (p + 1), (-1) ^ (p - j) *
    ((N + q).choose j : ℤ) * ((N - 1 - j).choose (p - j) : ℤ) * w ^ j

/-- The denominator from the explicit binomial formula. -/
def denominator (N p q : ℕ) (z : ℤ) : ℤ :=
  ∑ j ∈ range (q + 1), ((p + q - j).choose p : ℤ) *
    ((N - p - 1 + j).choose j : ℤ) * z ^ j

theorem numerator_at_neg (N p q r : ℕ) :
    numerator N p q (-(r : ℤ)) = (numeratorSize N p q r : ℤ) := by
  unfold numerator numeratorSize
  push_cast
  apply sum_congr rfl
  intro j _
  have hz : (-1 : ℤ) ^ j * (-(r : ℤ)) ^ j = (r : ℤ) ^ j := by
    rw [← mul_pow]
    congr 1
    ring
  calc
    _ = (((p + q - j).choose q : ℤ) * ((N + q).choose j : ℤ)) *
        ((-1 : ℤ) ^ j * (-(r : ℤ)) ^ j) := by ring
    _ = _ := by rw [hz]

theorem shifted_form_at_neg (N p q r : ℕ) :
    shiftedNumeratorForm N p q (-(r : ℤ)) =
      (-1 : ℤ) ^ p * (shiftedNumeratorSize N p q r : ℤ) := by
  unfold shiftedNumeratorForm shiftedNumeratorSize
  push_cast
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjp : j ≤ p := by have := mem_range.mp hj; omega
  have hz : (-1 : ℤ) ^ (p - j) * (-(r : ℤ)) ^ j =
      (-1 : ℤ) ^ p * (r : ℤ) ^ j := by
    rw [show -(r : ℤ) = (-1 : ℤ) * (r : ℤ) by ring, mul_pow,
      ← mul_assoc, ← pow_add, Nat.sub_add_cancel hjp]
  calc
    _ = (((N + q).choose j : ℤ) * ((N - 1 - j).choose (p - j) : ℤ)) *
        ((-1 : ℤ) ^ (p - j) * (-(r : ℤ)) ^ j) := by ring
    _ = _ := by rw [hz]; ring

theorem denominator_at_nat (N p q r : ℕ) :
    denominator N p q (r : ℤ) = (denominatorSize N p q r : ℤ) := by
  unfold denominator denominatorSize
  push_cast
  rfl

/-- At the negative argument the denominator may cancel, so its correct
majorant is the positive sum, not the absolute value of the old denominator. -/
theorem abs_denominator_at_neg_le (N p q r : ℕ) :
    |denominator N p q (-(r : ℤ))| ≤ (denominatorSize N p q r : ℤ) := by
  unfold denominator denominatorSize
  push_cast
  calc
    _ ≤ ∑ j ∈ range (q + 1),
        |((p + q - j).choose p : ℤ) *
          ((N - p - 1 + j).choose j : ℤ) * (-(r : ℤ)) ^ j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply sum_congr rfl
      intro j _
      simp only [abs_mul, abs_pow, abs_neg, Int.natCast_nonneg, abs_of_nonneg]

theorem abs_numerator_at_neg (N p q r : ℕ) :
    |numerator N p q (-(r : ℤ))| = (numeratorSize N p q r : ℤ) := by
  rw [numerator_at_neg, abs_of_nonneg (Int.natCast_nonneg _)]

theorem abs_shifted_form_at_neg (N p q r : ℕ) :
    |shiftedNumeratorForm N p q (-(r : ℤ))| =
      (shiftedNumeratorSize N p q r : ℤ) := by
  rw [shifted_form_at_neg, abs_mul, abs_pow]
  simp only [abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Int.natCast_nonneg _)]

/-- The numerator switch bound now refers to the actual signed P(-8). -/
theorem abs_numerator_switch_neg_eight {N p : ℕ} (hp : p < N) (q : ℕ) :
    |numerator N (p + 1) q (-8)| ≤
      9 * (N + q : ℕ) * |numerator N p q (-8)| := by
  change |numerator N (p + 1) q (-(8 : ℕ) : ℤ)| ≤ _
  rw [abs_numerator_at_neg, show (-8 : ℤ) = -(8 : ℕ) by norm_num,
    abs_numerator_at_neg]
  exact_mod_cast numerator_switch_eight hp q

/-- The denominator switch at -8 uses the old positive majorant. -/
theorem abs_denominator_switch_neg_eight {N p : ℕ} (hp : p < N) (q : ℕ) :
    |denominator N (p + 1) q (-8)| ≤
      (N + q : ℕ) * (denominatorSize N p q 8 : ℤ) := by
  calc
    _ ≤ (denominatorSize N (p + 1) q 8 : ℤ) := abs_denominator_at_neg_le N (p + 1) q 8
    _ ≤ _ := by exact_mod_cast denominator_switch hp q 8

theorem denominator_switch_nine {N p : ℕ} (hp : p < N) (q : ℕ) :
    denominator N (p + 1) q 9 ≤ (N + q : ℕ) * denominator N p q 9 := by
  rw [show (9 : ℤ) = (9 : ℕ) by norm_num, denominator_at_nat, denominator_at_nat]
  exact_mod_cast denominator_switch hp q 9

/-- The literal sum bounds above extend beyond the Padé degree domain.
This wrapper records the manuscript's valid adjacent-degree domain. -/
theorem admissible_switch_bounds {N p : ℕ} (hp : p + 1 < N) (q : ℕ) :
    numeratorSize N (p + 1) q 8 ≤ 9 * (N + q) * numeratorSize N p q 8 ∧
    shiftedNumeratorSize N (p + 1) q 8 ≤
      9 * (N + q) * shiftedNumeratorSize N p q 8 ∧
    denominatorSize N (p + 1) q 8 ≤ (N + q) * denominatorSize N p q 8 ∧
    denominatorSize N (p + 1) q 9 ≤ (N + q) * denominatorSize N p q 9 :=
  ⟨numerator_switch_eight (by omega) q,
    shifted_numerator_switch_eight N p q,
    denominator_switch (by omega) q 8, denominator_switch (by omega) q 9⟩

/-- Cancellation makes a ratio of actual negative-argument denominators
false, even in the valid adjacent Padé degree domain. -/
theorem negative_denominator_cancellation :
    denominator 17 15 1 (-8) = 0 ∧ denominator 17 16 1 (-8) = 9 := by
  decide

theorem negative_denominator_ratio_false :
    ¬ (|denominator 17 16 1 (-8)| ≤
      (17 + 1 : ℕ) * |denominator 17 15 1 (-8)|) := by
  rw [negative_denominator_cancellation.1, negative_denominator_cancellation.2]
  norm_num

end CollatzConjecture.PadeAdjacentSwitch
