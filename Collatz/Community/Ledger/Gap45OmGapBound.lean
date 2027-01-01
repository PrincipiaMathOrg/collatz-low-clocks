import Mathlib

/-! Gap45 O_m sum: integer numerator and elementary gap bound
(delegate lean-db539d02cb0e, source thinking-h n-ac5385ec27 /
n-7eae9df76c).  For a monotone odd-count sequence O (odds
before the m-th even is nondecreasing in m), 3 ^ (O 45) * S
is a natural number, where S = sum_{m=1}^{45} 2^(m-1)
(2/3)^(O_m).  Hence S != 8 implies |S - 8| >= 3 ^ (-(O 45))
in cleared form.  This is the elementary gap bound noted as
weaker than delta_l by a factor ~2^l; it does not close all
l.  The decode link (a gap45 pair gives monotone O and the
exact equation) is NOT proved here.  Nothing here proves
S-cover Below, persistence, or Collatz. -/

namespace CollatzConjecture.Gap45OmGapBound

/-- S = sum_{m=1}^{45} 2^(m-1) (2/3)^(O_m), indexed m+1.
Same definition as Gap45OmEquation.omSum, restated so this
file is self-contained. -/
def omSum (O : ℕ → ℕ) : ℚ :=
  ∑ m ∈ Finset.range 45, (2 : ℚ) ^ m * (2 / 3) ^ (O (m + 1))

/-- Cleared numerator: 3^(O 45) * S is a natural number when
O is monotone. -/
theorem exists_nat_pow_mul_omSum {O : ℕ → ℕ} (hO : Monotone O) :
    ∃ A : ℕ, (3 : ℚ) ^ (O 45) * omSum O = A := by
  refine ⟨∑ m ∈ Finset.range 45,
    2 ^ (m + O (m + 1)) * 3 ^ (O 45 - O (m + 1)), ?_⟩
  unfold omSum
  rw [Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro m hm
  have hm45 : m < 45 := Finset.mem_range.mp hm
  have hle : O (m + 1) ≤ O 45 := hO (by omega)
  have hsplit : (3 : ℚ) ^ (O 45)
      = 3 ^ (O (m + 1)) * 3 ^ (O 45 - O (m + 1)) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [hsplit, div_pow]
  field_simp
  rw [← pow_add]

/-- Elementary gap bound, cleared form: if S != 8 then
|3^(O 45) * (S - 8)| >= 1. -/
theorem gap_bound {O : ℕ → ℕ} (hO : Monotone O)
    (hne : omSum O ≠ 8) :
    1 ≤ |(3 : ℚ) ^ (O 45) * (omSum O - 8)| := by
  obtain ⟨A, hA⟩ := exists_nat_pow_mul_omSum hO
  have hpow : (0 : ℚ) < 3 ^ (O 45) := pow_pos (by norm_num) _
  have hne' : (3 : ℚ) ^ (O 45) * (omSum O - 8) ≠ 0 := by
    intro h
    apply hne
    have : omSum O - 8 = 0 := by
      rcases mul_eq_zero.mp h with h1 | h1
      · linarith
      · exact h1
    linarith
  have hint : ∃ n : ℤ, (3 : ℚ) ^ (O 45) * (omSum O - 8) = n := by
    refine ⟨(A : ℤ) - 8 * 3 ^ (O 45), ?_⟩
    push_cast
    rw [mul_sub, hA]
    ring
  obtain ⟨n, hn⟩ := hint
  rw [hn]
  have hn0 : n ≠ 0 := by
    intro h
    apply hne'
    rw [hn, h]
    simp
  have : (1 : ℚ) ≤ |(n : ℚ)| := by
    rw [← Int.cast_abs]
    have h1 : 1 ≤ |n| := by
      rcases lt_or_gt_of_ne hn0 with h | h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    exact_mod_cast h1
  exact this

/-- Monotone O gives the last-index bound used above and
termwise decay of the (2/3)^(O_m) factor. -/
theorem pow_two_thirds_antitone {O : ℕ → ℕ} (hO : Monotone O)
    {a b : ℕ} (hab : a ≤ b) :
    (2 / 3 : ℚ) ^ (O b) ≤ (2 / 3 : ℚ) ^ (O a) := by
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  exact hO hab

end CollatzConjecture.Gap45OmGapBound
