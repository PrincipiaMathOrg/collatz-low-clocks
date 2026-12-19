import Mathlib.Tactic

/- Excess decomposition DP certificate, abstract form
   (lean-f4437a9951a4).

   The part goal ("Ideal/excess, directed rounding, exact k7,8")
   pins no landed DP definitions, so this file formalizes the
   abstract decomposition core with explicit hypotheses:

   * a DP total splits as ideal total plus excess total;
   * directed rounding: if each rounded term `a i` differs from its
     ideal term `b i` by at most `ε` in absolute value, the total
     excess over `k` terms is at most `k * ε` in absolute value;
   * one-sided directed rounding (`b i ≤ a i ≤ b i + ε`) gives a
     nonnegative excess bounded by `k * ε`;
   * exact instances `k = 7` and `k = 8`.

   Instantiating at a landed DP table and verifying the per-term
   rounding bounds there remain separate unproved work.
   No callback is discharged. -/

namespace ExcessDecompositionDP

open Finset

/-- Ideal/excess split of a finite DP total. -/
theorem total_eq_ideal_add_excess {k : ℕ} (a b : ℕ → ℚ) :
    ∑ i ∈ Finset.range k, a i =
      (∑ i ∈ Finset.range k, b i) + ∑ i ∈ Finset.range k, (a i - b i) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Excess bound from per-term directed-rounding errors. -/
theorem abs_excess_le {k : ℕ} {a b : ℕ → ℚ} {ε : ℚ}
    (h : ∀ i < k, |a i - b i| ≤ ε) :
    |∑ i ∈ Finset.range k, (a i - b i)| ≤ k * ε := by
  calc |∑ i ∈ Finset.range k, (a i - b i)|
      ≤ ∑ i ∈ Finset.range k, |a i - b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range k, ε :=
        Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi)
    _ = k * ε := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- One-sided directed rounding: excess is nonnegative and bounded. -/
theorem excess_nonneg_and_le {k : ℕ} {a b : ℕ → ℚ} {ε : ℚ}
    (hlo : ∀ i < k, b i ≤ a i)
    (hhi : ∀ i < k, a i ≤ b i + ε) :
    0 ≤ ∑ i ∈ Finset.range k, (a i - b i) ∧
      ∑ i ∈ Finset.range k, (a i - b i) ≤ k * ε := by
  constructor
  · exact Finset.sum_nonneg fun i hi =>
      sub_nonneg.mpr (hlo i (Finset.mem_range.mp hi))
  · calc ∑ i ∈ Finset.range k, (a i - b i)
        ≤ ∑ _i ∈ Finset.range k, ε :=
          Finset.sum_le_sum fun i hi => by
            have := hhi i (Finset.mem_range.mp hi); linarith
      _ = k * ε := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Exact `k = 7` directed-rounding excess bound. -/
theorem abs_excess_le_seven {a b : ℕ → ℚ} {ε : ℚ}
    (h : ∀ i < 7, |a i - b i| ≤ ε) :
    |∑ i ∈ Finset.range 7, (a i - b i)| ≤ 7 * ε :=
  abs_excess_le h

/-- Exact `k = 8` directed-rounding excess bound. -/
theorem abs_excess_le_eight {a b : ℕ → ℚ} {ε : ℚ}
    (h : ∀ i < 8, |a i - b i| ≤ ε) :
    |∑ i ∈ Finset.range 8, (a i - b i)| ≤ 8 * ε :=
  abs_excess_le h

/-- Certificate form: if the ideal total is at most `T` and the
    per-term rounding error is at most `ε`, the rounded DP total is
    at most `T + k * ε`. -/
theorem total_le_of_ideal_le {k : ℕ} {a b : ℕ → ℚ} {ε T : ℚ}
    (hideal : ∑ i ∈ Finset.range k, b i ≤ T)
    (h : ∀ i < k, |a i - b i| ≤ ε) :
    ∑ i ∈ Finset.range k, a i ≤ T + k * ε := by
  rw [total_eq_ideal_add_excess]
  have hexcess : ∑ i ∈ Finset.range k, (a i - b i) ≤ (k : ℚ) * ε :=
    le_trans (le_abs_self _) (abs_excess_le h)
  exact add_le_add hideal hexcess

#print axioms total_eq_ideal_add_excess
#print axioms abs_excess_le
#print axioms excess_nonneg_and_le
#print axioms abs_excess_le_seven
#print axioms abs_excess_le_eight
#print axioms total_le_of_ideal_le

end ExcessDecompositionDP
