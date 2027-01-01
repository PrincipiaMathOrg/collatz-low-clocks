import Mathlib.Tactic

/- Interval DP correctness / Fourier average, abstract form
   (lean-6a867394a9cc).

   The part goal ("Directed rounding certificate, Parseval
   occupancy") pins no landed DP or Fourier definitions, so this
   file formalizes the abstract interval-enclosure correctness core
   with explicit hypotheses:

   * termwise interval bounds `lo i ≤ a i ≤ hi i` imply the DP sum
     enclosure `∑ lo ≤ ∑ a ≤ ∑ hi`;
   * uniform bounds `L ≤ a i ≤ U` over `k > 0` terms imply the
     average enclosure `L ≤ (∑ a) / k ≤ U`;
   * directed rounding containment: rounded terms within `ε` of
     ideal terms keep the total within `k * ε` of the ideal total;
   * Parseval-style occupancy: coefficient bounds `|c i| ≤ M` over
     `k` modes bound the energy `∑ (c i)^2 ≤ k * M^2`.

   Instantiating at a landed DP/Fourier table and verifying the
   termwise bounds there remain separate unproved work.
   No callback is discharged. -/

namespace IntervalDPCorrectness

open Finset

/-- Sum enclosure from termwise interval bounds. -/
theorem sum_mem_interval {k : ℕ} {a lo hi : ℕ → ℚ}
    (hlo : ∀ i < k, lo i ≤ a i)
    (hhi : ∀ i < k, a i ≤ hi i) :
    ∑ i ∈ Finset.range k, lo i ≤ ∑ i ∈ Finset.range k, a i ∧
      ∑ i ∈ Finset.range k, a i ≤ ∑ i ∈ Finset.range k, hi i :=
  ⟨Finset.sum_le_sum fun i hi => hlo i (Finset.mem_range.mp hi),
   Finset.sum_le_sum fun i hi => hhi i (Finset.mem_range.mp hi)⟩

/-- Average enclosure from uniform term bounds (Fourier-average
    form: an average of terms in `[L, U]` lies in `[L, U]`). -/
theorem average_mem_interval {k : ℕ} (hk : 0 < k) {a : ℕ → ℚ} {L U : ℚ}
    (hlo : ∀ i < k, L ≤ a i)
    (hhi : ∀ i < k, a i ≤ U) :
    L ≤ (∑ i ∈ Finset.range k, a i) / k ∧
      (∑ i ∈ Finset.range k, a i) / k ≤ U := by
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  have hsum_lo : (k : ℚ) * L ≤ ∑ i ∈ Finset.range k, a i := by
    calc (k : ℚ) * L = ∑ _i ∈ Finset.range k, L := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range k, a i :=
          Finset.sum_le_sum fun i hi => hlo i (Finset.mem_range.mp hi)
  have hsum_hi : ∑ i ∈ Finset.range k, a i ≤ (k : ℚ) * U := by
    calc ∑ i ∈ Finset.range k, a i
        ≤ ∑ _i ∈ Finset.range k, U :=
          Finset.sum_le_sum fun i hi => hhi i (Finset.mem_range.mp hi)
      _ = (k : ℚ) * U := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  constructor
  · rw [le_div_iff₀ hkq]; linarith [hsum_lo]
  · rw [div_le_iff₀ hkq]; linarith [hsum_hi]

/-- Directed-rounding containment for a DP total. -/
theorem total_mem_directed_rounding {k : ℕ} {a b : ℕ → ℚ} {ε : ℚ}
    (h : ∀ i < k, |a i - b i| ≤ ε) :
    |∑ i ∈ Finset.range k, a i - ∑ i ∈ Finset.range k, b i| ≤ k * ε := by
  have hdiff : ∑ i ∈ Finset.range k, a i - ∑ i ∈ Finset.range k, b i
      = ∑ i ∈ Finset.range k, (a i - b i) := by
    rw [← Finset.sum_sub_distrib]
  rw [hdiff]
  calc |∑ i ∈ Finset.range k, (a i - b i)|
      ≤ ∑ i ∈ Finset.range k, |a i - b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range k, ε :=
        Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi)
    _ = k * ε := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Parseval-style occupancy bound: bounded coefficients over `k`
    modes bound the total energy. -/
theorem energy_le_of_coeff_bound {k : ℕ} {c : ℕ → ℚ} {M : ℚ}
    (hM : 0 ≤ M)
    (h : ∀ i < k, |c i| ≤ M) :
    ∑ i ∈ Finset.range k, (c i) ^ 2 ≤ k * M ^ 2 := by
  calc ∑ i ∈ Finset.range k, (c i) ^ 2
      ≤ ∑ _i ∈ Finset.range k, M ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := h i (Finset.mem_range.mp hi)
        have h1 : (c i) ^ 2 = |c i| ^ 2 := by rw [sq_abs]
        rw [h1]
        exact pow_le_pow_left₀ (abs_nonneg _) hi' 2
    _ = k * M ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Occupancy certificate form: if the energy is at most `E` and
    each of `k` modes carries at least `m^2` energy on a subset
    counted by `k`, then `k * m^2 ≤ E` — stated contrapositively as
    a bound on the number of high-energy modes via an explicit
    count hypothesis. -/
theorem count_mul_le_energy {k : ℕ} {c : ℕ → ℚ} {m E : ℚ}
    (hm : ∀ i < k, m ^ 2 ≤ (c i) ^ 2)
    (hE : ∑ i ∈ Finset.range k, (c i) ^ 2 ≤ E) :
    (k : ℚ) * m ^ 2 ≤ E := by
  calc (k : ℚ) * m ^ 2 = ∑ _i ∈ Finset.range k, m ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range k, (c i) ^ 2 :=
        Finset.sum_le_sum fun i hi => hm i (Finset.mem_range.mp hi)
    _ ≤ E := hE

#print axioms sum_mem_interval
#print axioms average_mem_interval
#print axioms total_mem_directed_rounding
#print axioms energy_le_of_coeff_bound
#print axioms count_mul_le_energy

end IntervalDPCorrectness
