import Mathlib
import Collatz.Community.Ledger.PhiP4Reduction
import Collatz.Community.Ledger.PhiP4Samples
import Collatz.Community.Ledger.PhiP4PairBridge
import Collatz.Community.Ledger.PhiP4AbsBridge
import Collatz.Community.Ledger.PhiP4SupBridge
import Collatz.Community.Ledger.PhiP4QBridge

/-! Sharp uniform-sample threshold and distinct-bound weighted sums
for the Phi P4 assemblies (part lean-e20611497402, source note
n-a2ae299392).

Explicit-hypothesis assembly only: concrete Phi_k identification,
sample-class derivation, and Q_k/a_c bounds are NOT proved here.
The class-4 coefficient sum 120625/65536 exceeds the class-2 sum
1626025/1048576 by exactly 303975/1048576, so class 4 binds: a
uniform sample bound M <= 2113536/3015625 (approx 0.70086, slightly
above the 7/10 used in PhiP4QBridge.cancel_of_sample_sup) already
forces both sample sums <= 129/100 and the (CANCEL) bound < 4/3.
Class 2 alone tolerates M <= 33816576/40650625 (approx 0.8319).
Also: contracting residues 5, 7 at two levels stay <= 7/10 whenever
M + N <= 224/135, and distinct per-sample bounds give the exact
weighted sums. Residues 0, 3, 6 mod 9 are NOT covered. -/

namespace PhiP4ThreshBridge

open PhiP4Reduction

/-- Distinct per-sample bounds give exact weighted sample sums. -/
theorem sample_sums_le_of_bounds
    {s0 s1 s2 s3 t0 t1 t2 t3 a0 a1 a2 a3 b0 b1 b2 b3 : ℝ}
    (hs0 : |s0| ≤ a0) (hs1 : |s1| ≤ a1) (hs2 : |s2| ≤ a2)
    (hs3 : |s3| ≤ a3) (ht0 : |t0| ≤ b0) (ht1 : |t1| ≤ b1)
    (ht2 : |t2| ≤ b2) (ht3 : |t3| ≤ b3) :
    (|s0| + (3 / 4 : ℝ) ^ 2 * |s1| + (3 / 4 : ℝ) ^ 6 * |s2|
        + (3 / 4 : ℝ) ^ 8 * |s3|
      ≤ a0 + (3 / 4 : ℝ) ^ 2 * a1 + (3 / 4 : ℝ) ^ 6 * a2
        + (3 / 4 : ℝ) ^ 8 * a3)
      ∧ (|t0| + (3 / 4 : ℝ) ^ 4 * |t1| + (3 / 4 : ℝ) ^ 6 * |t2|
        + (3 / 4 : ℝ) ^ 10 * |t3|
      ≤ b0 + (3 / 4 : ℝ) ^ 4 * b1 + (3 / 4 : ℝ) ^ 6 * b2
        + (3 / 4 : ℝ) ^ 10 * b3) := by
  have e1 : (3 / 4 : ℝ) ^ 2 * |s1| ≤ (3 / 4 : ℝ) ^ 2 * a1 :=
    mul_le_mul_of_nonneg_left hs1 (by positivity)
  have e2 : (3 / 4 : ℝ) ^ 6 * |s2| ≤ (3 / 4 : ℝ) ^ 6 * a2 :=
    mul_le_mul_of_nonneg_left hs2 (by positivity)
  have e3 : (3 / 4 : ℝ) ^ 8 * |s3| ≤ (3 / 4 : ℝ) ^ 8 * a3 :=
    mul_le_mul_of_nonneg_left hs3 (by positivity)
  have f1 : (3 / 4 : ℝ) ^ 4 * |t1| ≤ (3 / 4 : ℝ) ^ 4 * b1 :=
    mul_le_mul_of_nonneg_left ht1 (by positivity)
  have f2 : (3 / 4 : ℝ) ^ 6 * |t2| ≤ (3 / 4 : ℝ) ^ 6 * b2 :=
    mul_le_mul_of_nonneg_left ht2 (by positivity)
  have f3 : (3 / 4 : ℝ) ^ 10 * |t3| ≤ (3 / 4 : ℝ) ^ 10 * b3 :=
    mul_le_mul_of_nonneg_left ht3 (by positivity)
  constructor <;> linarith [hs0, ht0, e1, e2, e3, f1, f2, f3]

/-- Sharp uniform threshold: M <= 2113536/3015625 forces both
sample sums <= 129/100 and each (CANCEL) quotient < 4/3. -/
theorem cancel_of_sample_sup_sharp {s0 s1 s2 s3 t0 t1 t2 t3 M : ℝ}
    (hM : M ≤ 2113536 / 3015625)
    (hs0 : |s0| ≤ M) (hs1 : |s1| ≤ M) (hs2 : |s2| ≤ M)
    (hs3 : |s3| ≤ M) (ht0 : |t0| ≤ M) (ht1 : |t1| ≤ M)
    (ht2 : |t2| ≤ M) (ht3 : |t3| ≤ M) :
    ((|s0| + (3 / 4 : ℝ) ^ 2 * |s1| + (3 / 4 : ℝ) ^ 6 * |s2|
        + (3 / 4 : ℝ) ^ 8 * |s3| ≤ 129 / 100)
      ∧ (|t0| + (3 / 4 : ℝ) ^ 4 * |t1| + (3 / 4 : ℝ) ^ 6 * |t2|
        + (3 / 4 : ℝ) ^ 10 * |t3| ≤ 129 / 100))
    ∧ (((|s0| + (3 / 4 : ℝ) ^ 2 * |s1| + (3 / 4 : ℝ) ^ 6 * |s2|
        + (3 / 4 : ℝ) ^ 8 * |s3|) / (1 - (3 / 4 : ℝ) ^ 12) < 4 / 3)
      ∧ ((|t0| + (3 / 4 : ℝ) ^ 4 * |t1| + (3 / 4 : ℝ) ^ 6 * |t2|
        + (3 / 4 : ℝ) ^ 10 * |t3|) / (1 - (3 / 4 : ℝ) ^ 12)
        < 4 / 3)) := by
  have hsums := PhiP4QBridge.sample_sums_le_of_sup
    hs0 hs1 hs2 hs3 ht0 ht1 ht2 ht3
  have hM0 : (0 : ℝ) ≤ M := le_trans (abs_nonneg _) hs0
  have h4 : |s0| + (3 / 4 : ℝ) ^ 2 * |s1| + (3 / 4 : ℝ) ^ 6 * |s2|
      + (3 / 4 : ℝ) ^ 8 * |s3| ≤ 129 / 100 := by
    have hcoef : (120625 / 65536 : ℝ) * M
        ≤ (120625 / 65536 : ℝ) * (2113536 / 3015625) :=
      mul_le_mul_of_nonneg_left hM (by norm_num)
    linarith [hsums.1, hcoef]
  have h2 : |t0| + (3 / 4 : ℝ) ^ 4 * |t1| + (3 / 4 : ℝ) ^ 6 * |t2|
      + (3 / 4 : ℝ) ^ 10 * |t3| ≤ 129 / 100 := by
    have hcoef : (1626025 / 1048576 : ℝ) * M
        ≤ (1626025 / 1048576 : ℝ) * (2113536 / 3015625) :=
      mul_le_mul_of_nonneg_left hM (by norm_num)
    linarith [hsums.2, hcoef]
  exact ⟨⟨h4, h2⟩, cancel_of_p4_le h4, cancel_of_p4_le h2⟩

/-- Class-2-only uniform threshold M <= 33816576/40650625. -/
theorem class2_sum_le_of_sup_sharp {t0 t1 t2 t3 M : ℝ}
    (hM : M ≤ 33816576 / 40650625)
    (ht0 : |t0| ≤ M) (ht1 : |t1| ≤ M) (ht2 : |t2| ≤ M)
    (ht3 : |t3| ≤ M) :
    |t0| + (3 / 4 : ℝ) ^ 4 * |t1| + (3 / 4 : ℝ) ^ 6 * |t2|
      + (3 / 4 : ℝ) ^ 10 * |t3| ≤ 129 / 100 := by
  have hsums := PhiP4QBridge.sample_sums_le_of_sup
    ht0 ht1 ht2 ht3 ht0 ht1 ht2 ht3
  have hcoef : (1626025 / 1048576 : ℝ) * M
      ≤ (1626025 / 1048576 : ℝ) * (33816576 / 40650625) :=
    mul_le_mul_of_nonneg_left hM (by norm_num)
  linarith [hsums.2, hcoef]

/-- Contracting residues 5, 7 stay under the 7/10 sample threshold
at two levels whenever M + N <= 224/135. -/
theorem beta57_abs_le_seven_tenths {Phi : ℕ → ℤ → ℝ} {k : ℕ}
    {β : ℤ} {M N : ℝ} (hβ : β % 9 = 5 ∨ β % 9 = 7)
    (h : PhiRecursion Phi)
    (hM : ∀ γ : ℤ, |Phi (k + 1) γ| ≤ M)
    (hN : ∀ γ : ℤ, |Phi k γ| ≤ N)
    (hMN : M + N ≤ 224 / 135) :
    |Phi (k + 1) β| ≤ 7 / 10 := by
  have h57 := PhiP4QBridge.beta57_abs_le_two_level hβ h hM hN
  have hcoef : (27 / 64 : ℝ) * (M + N) ≤ (27 / 64 : ℝ) * (224 / 135) :=
    mul_le_mul_of_nonneg_left hMN (by norm_num)
  linarith [h57, hcoef]

end PhiP4ThreshBridge
