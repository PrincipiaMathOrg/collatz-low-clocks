import Mathlib
import Collatz.Community.Ledger.PhiP4Reduction
import Collatz.Community.Ledger.PhiP4Samples
import Collatz.Community.Ledger.PhiP4PairBridge
import Collatz.Community.Ledger.PhiP4AbsBridge
import Collatz.Community.Ledger.PhiP4SupBridge

/-! Two-level dispatch and uniform-sample-sup consumer assembly for
the Phi P4 pair expansions (part lean-e20611497402, source note
n-a2ae299392).

Explicit-hypothesis assembly only: the concrete identification
Phi_k(beta) = inc_k(-log_2 beta), the sample-class derivation, and the
bounds Q_k <= 23/20, a_2 <= 1/4, a_5 <= 11/20, a_0 <= 21/50 are NOT
proved here. What is proved: (i) the all-coprime-residue two-level
dispatch |Phi (k+1) beta| <= (9/16) M + (3/4) N from a level-(k+1)
sup bound M and a level-k sup bound N (the exact largest pair
coefficients, residues 2 and 8; no contraction is claimed), with the
contracting residues 5, 7 at <= (27/64) (M + N); (ii) a uniform
sample bound |s_i|, |t_i| <= 7/10 implies both P4 sample sums
<= 129/100, hence each divided by (1 - (3/4)^12) is < 4/3. The
class-4 coefficient sum is exactly
1 + (3/4)^2 + (3/4)^6 + (3/4)^8 = 120625/65536, and
(7/10) * 120625/65536 = 168875/131072 <= 129/100 with exact margin
5197/3276800; the class-2 coefficient sum 1626025/1048576 is smaller.
Residues 0, 3, 6 mod 9 are NOT covered: PhiRecursion has no field
for them. -/

namespace PhiP4QBridge

open PhiP4Reduction

/-- All-coprime-residue two-level dispatch: level-(k+1) sup M and
level-k sup N give |Phi (k+1) beta| <= (9/16) M + (3/4) N. -/
theorem coprime_residue_abs_le_two_level {Phi : ℕ → ℤ → ℝ} {k : ℕ}
    {β : ℤ} {M N : ℝ}
    (hβ : β % 9 = 1 ∨ β % 9 = 2 ∨ β % 9 = 4 ∨ β % 9 = 5
      ∨ β % 9 = 7 ∨ β % 9 = 8)
    (h : PhiRecursion Phi)
    (hM : ∀ γ : ℤ, |Phi (k + 1) γ| ≤ M)
    (hN : ∀ γ : ℤ, |Phi k γ| ≤ N) :
    |Phi (k + 1) β| ≤ (9 / 16 : ℝ) * M + (3 / 4 : ℝ) * N := by
  have hM0 : (0 : ℝ) ≤ M := le_trans (abs_nonneg _) (hM β)
  have hN0 : (0 : ℝ) ≤ N := le_trans (abs_nonneg _) (hN β)
  rcases hβ with h1 | h2 | h4 | h5 | h7 | h8
  · have := PhiP4SupBridge.beta14_abs_le_two_level (Or.inl h1) h
      (hM (4 * β)) (hN ((4 * β - 1) / 3))
    linarith [this, hN0]
  · exact PhiP4SupBridge.beta28_abs_le_two_level (Or.inl h2) h
      (hM (4 * β)) (hN ((2 * β - 1) / 3))
  · have := PhiP4SupBridge.beta14_abs_le_two_level (Or.inr h4) h
      (hM (4 * β)) (hN ((4 * β - 1) / 3))
    linarith [this, hN0]
  · have := PhiP4SupBridge.beta5_abs_le_two_level h5 h
      (hM (8 * β)) (hN ((8 * β - 1) / 3))
    linarith [this, hM0, hN0]
  · have := PhiP4SupBridge.beta7_abs_le_two_level h7 h
      (hM (16 * β)) (hN ((16 * β - 1) / 3))
    linarith [this, hM0, hN0]
  · exact PhiP4SupBridge.beta28_abs_le_two_level (Or.inr h8) h
      (hM (4 * β)) (hN ((2 * β - 1) / 3))

/-- Contracting two-level sub-dispatch, residues 5 and 7:
|Phi (k+1) beta| <= (27/64) (M + N). -/
theorem beta57_abs_le_two_level {Phi : ℕ → ℤ → ℝ} {k : ℕ} {β : ℤ}
    {M N : ℝ} (hβ : β % 9 = 5 ∨ β % 9 = 7) (h : PhiRecursion Phi)
    (hM : ∀ γ : ℤ, |Phi (k + 1) γ| ≤ M)
    (hN : ∀ γ : ℤ, |Phi k γ| ≤ N) :
    |Phi (k + 1) β| ≤ (27 / 64 : ℝ) * (M + N) := by
  have hM0 : (0 : ℝ) ≤ M := le_trans (abs_nonneg _) (hM β)
  have hN0 : (0 : ℝ) ≤ N := le_trans (abs_nonneg _) (hN β)
  rcases hβ with h5 | h7
  · have := PhiP4SupBridge.beta5_abs_le_two_level h5 h
      (hM (8 * β)) (hN ((8 * β - 1) / 3))
    linarith [this]
  · have := PhiP4SupBridge.beta7_abs_le_two_level h7 h
      (hM (16 * β)) (hN ((16 * β - 1) / 3))
    linarith [this, hM0, hN0]

/-- Uniform sample sup bound: if every normalized sample in both
classes is <= M in absolute value, each sample sum is at most its
exact coefficient sum times M. -/
theorem sample_sums_le_of_sup {s0 s1 s2 s3 t0 t1 t2 t3 M : ℝ}
    (hs0 : |s0| ≤ M) (hs1 : |s1| ≤ M) (hs2 : |s2| ≤ M)
    (hs3 : |s3| ≤ M) (ht0 : |t0| ≤ M) (ht1 : |t1| ≤ M)
    (ht2 : |t2| ≤ M) (ht3 : |t3| ≤ M) :
    (|s0| + (3 / 4 : ℝ) ^ 2 * |s1| + (3 / 4 : ℝ) ^ 6 * |s2|
        + (3 / 4 : ℝ) ^ 8 * |s3|
      ≤ (120625 / 65536 : ℝ) * M)
      ∧ (|t0| + (3 / 4 : ℝ) ^ 4 * |t1| + (3 / 4 : ℝ) ^ 6 * |t2|
        + (3 / 4 : ℝ) ^ 10 * |t3|
      ≤ (1626025 / 1048576 : ℝ) * M) := by
  have e1 : (3 / 4 : ℝ) ^ 2 * |s1| ≤ (3 / 4 : ℝ) ^ 2 * M :=
    mul_le_mul_of_nonneg_left hs1 (by positivity)
  have e2 : (3 / 4 : ℝ) ^ 6 * |s2| ≤ (3 / 4 : ℝ) ^ 6 * M :=
    mul_le_mul_of_nonneg_left hs2 (by positivity)
  have e3 : (3 / 4 : ℝ) ^ 8 * |s3| ≤ (3 / 4 : ℝ) ^ 8 * M :=
    mul_le_mul_of_nonneg_left hs3 (by positivity)
  have f1 : (3 / 4 : ℝ) ^ 4 * |t1| ≤ (3 / 4 : ℝ) ^ 4 * M :=
    mul_le_mul_of_nonneg_left ht1 (by positivity)
  have f2 : (3 / 4 : ℝ) ^ 6 * |t2| ≤ (3 / 4 : ℝ) ^ 6 * M :=
    mul_le_mul_of_nonneg_left ht2 (by positivity)
  have f3 : (3 / 4 : ℝ) ^ 10 * |t3| ≤ (3 / 4 : ℝ) ^ 10 * M :=
    mul_le_mul_of_nonneg_left ht3 (by positivity)
  constructor <;> linarith [hs0, ht0, e1, e2, e3, f1, f2, f3]

/-- Consumer form: a uniform sample bound of 7/10 in both classes
gives both sample sums <= 129/100 and hence the (CANCEL) bound
< 4/3 for each class. Exact margin on the binding class-4 sum:
129/100 - (7/10)(120625/65536) = 5197/3276800 > 0. -/
theorem cancel_of_sample_sup {s0 s1 s2 s3 t0 t1 t2 t3 : ℝ}
    (hs0 : |s0| ≤ 7 / 10) (hs1 : |s1| ≤ 7 / 10)
    (hs2 : |s2| ≤ 7 / 10) (hs3 : |s3| ≤ 7 / 10)
    (ht0 : |t0| ≤ 7 / 10) (ht1 : |t1| ≤ 7 / 10)
    (ht2 : |t2| ≤ 7 / 10) (ht3 : |t3| ≤ 7 / 10) :
    ((|s0| + (3 / 4 : ℝ) ^ 2 * |s1| + (3 / 4 : ℝ) ^ 6 * |s2|
        + (3 / 4 : ℝ) ^ 8 * |s3| ≤ 129 / 100)
      ∧ (|t0| + (3 / 4 : ℝ) ^ 4 * |t1| + (3 / 4 : ℝ) ^ 6 * |t2|
        + (3 / 4 : ℝ) ^ 10 * |t3| ≤ 129 / 100))
    ∧ (((|s0| + (3 / 4 : ℝ) ^ 2 * |s1| + (3 / 4 : ℝ) ^ 6 * |s2|
        + (3 / 4 : ℝ) ^ 8 * |s3|) / (1 - (3 / 4 : ℝ) ^ 12) < 4 / 3)
      ∧ ((|t0| + (3 / 4 : ℝ) ^ 4 * |t1| + (3 / 4 : ℝ) ^ 6 * |t2|
        + (3 / 4 : ℝ) ^ 10 * |t3|) / (1 - (3 / 4 : ℝ) ^ 12)
        < 4 / 3)) := by
  have hsums := sample_sums_le_of_sup hs0 hs1 hs2 hs3 ht0 ht1 ht2 ht3
  have h4 : |s0| + (3 / 4 : ℝ) ^ 2 * |s1| + (3 / 4 : ℝ) ^ 6 * |s2|
      + (3 / 4 : ℝ) ^ 8 * |s3| ≤ 129 / 100 := by
    linarith [hsums.1]
  have h2 : |t0| + (3 / 4 : ℝ) ^ 4 * |t1| + (3 / 4 : ℝ) ^ 6 * |t2|
      + (3 / 4 : ℝ) ^ 10 * |t3| ≤ 129 / 100 := by
    linarith [hsums.2]
  exact ⟨⟨h4, h2⟩, cancel_of_p4_le h4, cancel_of_p4_le h2⟩

end PhiP4QBridge
