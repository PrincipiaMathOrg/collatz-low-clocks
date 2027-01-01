import Mathlib

/-! Phi recursion interface and P4 pair/class reduction assembly
(part lean-e20611497402, source note n-a2ae299392).

Explicit-hypothesis assembly only: the concrete identification
Phi_k(beta) = inc_k(-log_2 beta), the sample-class derivation, and the
bounds Q_k <= 23/20, a_2 <= 1/4, a_5 <= 11/20, a_0 <= 21/50 are NOT
proved here. What is proved: the exact rational reduction from those
bounds to P4 <= 129/100 in both sample classes, and the (CANCEL)
consumer bound P4 / (1 - (3/4)^12) < 4/3. -/

namespace PhiP4Reduction

/-- The exact Phi recursion of n-a2ae299392 as an explicit hypothesis
structure (indexing inc_k = V_{k+1} - V_k). -/
structure PhiRecursion (Phi : ℕ → ℤ → ℝ) : Prop where
  step_plain : ∀ (k : ℕ) (β : ℤ), β % 9 = 1 ∨ β % 9 = 4 ∨ β % 9 = 5 ∨ β % 9 = 7 →
    Phi k β = (3 / 4 : ℝ) * Phi k (2 * β)
  step_carry : ∀ (k : ℕ) (β : ℤ), β % 9 = 2 ∨ β % 9 = 8 →
    Phi (k + 1) β = (3 / 4 : ℝ) * Phi (k + 1) (2 * β)
      + (3 / 4 : ℝ) * Phi k ((2 * β - 1) / 3)

/-- Sample classes mod 6 for the two starts (n-a2ae299392). -/
def class4Samples : List ℕ := [4, 3, 2, 5]

def class2Samples : List ℕ := [3, 2, 5, 0]

/-- Class-4 reduction: P4(class4) <= Q + (3/4)^6 a2 + (3/4)^8 a5 with
Q <= 23/20, a2 <= 1/4, a5 <= 11/20 gives P4(class4) <= 129/100.
Exact sum: 1637819/1310720 < 129/100. -/
theorem p4_class4_le {p4 q a2 a5 : ℝ}
    (hred : p4 ≤ q + (3 / 4 : ℝ) ^ 6 * a2 + (3 / 4 : ℝ) ^ 8 * a5)
    (hq : q ≤ 23 / 20) (ha2 : a2 ≤ 1 / 4) (ha5 : a5 ≤ 11 / 20) :
    p4 ≤ 129 / 100 := by
  have h1 : (3 / 4 : ℝ) ^ 6 * a2 ≤ (3 / 4 : ℝ) ^ 6 * (1 / 4) := by
    apply mul_le_mul_of_nonneg_left ha2
    positivity
  have h2 : (3 / 4 : ℝ) ^ 8 * a5 ≤ (3 / 4 : ℝ) ^ 8 * (11 / 20) := by
    apply mul_le_mul_of_nonneg_left ha5
    positivity
  linarith [hred, hq, h1, h2]

/-- Class-2 reduction: P4(class2) <= 1 + (3/4)^4 a2 + (3/4)^6 a5
+ (3/4)^10 a0 with a2 <= 1/4, a5 <= 11/20, a0 <= 21/50 gives
P4(class2) <= 129/100. Exact sum: 62948189/52428800 < 129/100. -/
theorem p4_class2_le {p4 a2 a5 a0 : ℝ}
    (hred : p4 ≤ 1 + (3 / 4 : ℝ) ^ 4 * a2 + (3 / 4 : ℝ) ^ 6 * a5
      + (3 / 4 : ℝ) ^ 10 * a0)
    (ha2 : a2 ≤ 1 / 4) (ha5 : a5 ≤ 11 / 20) (ha0 : a0 ≤ 21 / 50) :
    p4 ≤ 129 / 100 := by
  have h1 : (3 / 4 : ℝ) ^ 4 * a2 ≤ (3 / 4 : ℝ) ^ 4 * (1 / 4) := by
    apply mul_le_mul_of_nonneg_left ha2
    positivity
  have h2 : (3 / 4 : ℝ) ^ 6 * a5 ≤ (3 / 4 : ℝ) ^ 6 * (11 / 20) := by
    apply mul_le_mul_of_nonneg_left ha5
    positivity
  have h3 : (3 / 4 : ℝ) ^ 10 * a0 ≤ (3 / 4 : ℝ) ^ 10 * (21 / 50) := by
    apply mul_le_mul_of_nonneg_left ha0
    positivity
  linarith [hred, h1, h2, h3]

/-- (CANCEL) consumer: P4 <= 129/100 implies
P4 / (1 - (3/4)^12) < 4/3, so C_k <= P4 / (1 - (3/4)^12) gives
C_k < 4/3 (n-a2ae299392). -/
theorem cancel_of_p4_le {p4 : ℝ} (h : p4 ≤ 129 / 100) :
    p4 / (1 - (3 / 4 : ℝ) ^ 12) < 4 / 3 := by
  have hden : (0 : ℝ) < 1 - (3 / 4 : ℝ) ^ 12 := by norm_num
  rw [div_lt_iff₀ hden]
  linarith [h]

/-- Combined assembly: both sample-class reductions plus the four
sufficient bounds give P4 <= 129/100 in each class and the (CANCEL)
bound for each. -/
theorem p4_reduction {p4c4 p4c2 q a2 a5 a0 : ℝ}
    (hred4 : p4c4 ≤ q + (3 / 4 : ℝ) ^ 6 * a2 + (3 / 4 : ℝ) ^ 8 * a5)
    (hred2 : p4c2 ≤ 1 + (3 / 4 : ℝ) ^ 4 * a2 + (3 / 4 : ℝ) ^ 6 * a5
      + (3 / 4 : ℝ) ^ 10 * a0)
    (hq : q ≤ 23 / 20) (ha2 : a2 ≤ 1 / 4) (ha5 : a5 ≤ 11 / 20)
    (ha0 : a0 ≤ 21 / 50) :
    p4c4 ≤ 129 / 100 ∧ p4c2 ≤ 129 / 100
      ∧ p4c4 / (1 - (3 / 4 : ℝ) ^ 12) < 4 / 3
      ∧ p4c2 / (1 - (3 / 4 : ℝ) ^ 12) < 4 / 3 :=
  ⟨p4_class4_le hred4 hq ha2 ha5, p4_class2_le hred2 ha2 ha5 ha0,
    cancel_of_p4_le (p4_class4_le hred4 hq ha2 ha5),
    cancel_of_p4_le (p4_class2_le hred2 ha2 ha5 ha0)⟩

end PhiP4Reduction
