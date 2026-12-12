import Collatz.Community.Ledger.FixedCoefficientStopping

/-! Finite weighted bounds on any set of distinct shortcut clocks. -/

namespace CollatzConjecture.WeakCoefficientOccupation

open Function Finset

/-- On an escaping positive orbit, a set of clocks with prescribed integer
cutoffs for the scaled coefficient height spends a bounded geometric budget.
The clock set can be sparse, and any admissible cutoff assignment is allowed. -/
theorem weighted_clock_sum_le_of_unbounded {n : ℕ} (hn : 0 < n)
    (hu : HasUnboundedOrbit n) (S : Finset ℕ) (b : ℕ → ℕ)
    (hb : ∀ i ∈ S, 2 ^ 62 * n * 3 ^ shortcutOddCount i n ≤ 2 ^ (i + b i))
    {w : ℝ} (hw : 0 ≤ w) (hwq : (2 : ℝ) ^ (21 / 22 : ℝ) * w < 1) :
    (∑ i ∈ S, w ^ b i) ≤ 4096 / (1 - (2 : ℝ) ^ (21 / 22 : ℝ) * w) := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun _ hi => Finset.mem_image_of_mem b hi : ∀ i ∈ S, b i ∈ S.image b)]
  calc
    _ ≤ ∑ j ∈ S.image b, (4096 : ℝ) * ((2 : ℝ) ^ (21 / 22 : ℝ) * w) ^ j :=
      Finset.sum_le_sum fun j _ =>
        have height_lt (i : ℕ) (hi : i ∈ S) : shortcutStep^[i] n < 2 ^ b i :=
          Nat.lt_of_mul_lt_mul_left
            ((FixedCoefficientStopping.height_mul_two_pow_lt_of_unbounded hn hu i).trans_le
              ((hb i hi).trans_eq (pow_add 2 i (b i))))
        calc
          (∑ i ∈ S with b i = j, w ^ b i) = ∑ i ∈ S with b i = j, w ^ j :=
            Finset.sum_congr rfl fun _ hi =>
              congrArg (fun e : ℕ => w ^ e) (mem_filter.mp hi).2
          _ = ((S.filter fun i => b i = j).card : ℝ) * w ^ j := by simp
          _ ≤ 4096 * (((2 ^ j : ℕ) : ℝ) ^ (21 / 22 : ℝ)) * w ^ j :=
            mul_le_mul_of_nonneg_right
              (QuantitativeOrbitSparsity.unbounded_time_set_card_le hn hu _ fun i hi =>
                ((height_lt i (mem_filter.mp hi).1).le.trans_eq
                  (congrArg (fun e : ℕ => 2 ^ e) (mem_filter.mp hi).2)))
              (pow_nonneg hw _)
          _ = _ := by rw [Nat.cast_pow, Nat.cast_ofNat,
            ← Real.rpow_pow_comm (by positivity : (0 : ℝ) ≤ 2), mul_pow, mul_assoc]
    _ ≤ ∑' j : ℕ, (4096 : ℝ) * ((2 : ℝ) ^ (21 / 22 : ℝ) * w) ^ j :=
      ((summable_geometric_of_lt_one (by positivity) hwq).mul_left 4096).sum_le_tsum _
        (fun _ _ => by positivity)
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hwq,
      ← div_eq_mul_inv]

/-- Any single finite set of distinct clocks that exceeds the weighted
budget certifies boundedness of the positive start. -/
theorem hasBoundedOrbit_of_weighted_clock_sum {n : ℕ} (hn : 0 < n)
    (S : Finset ℕ) (b : ℕ → ℕ)
    (hb : ∀ i ∈ S, 2 ^ 62 * n * 3 ^ shortcutOddCount i n ≤ 2 ^ (i + b i))
    {w : ℝ} (hw : 0 ≤ w) (hwq : (2 : ℝ) ^ (21 / 22 : ℝ) * w < 1)
    (hmass : 4096 / (1 - (2 : ℝ) ^ (21 / 22 : ℝ) * w) < ∑ i ∈ S, w ^ b i) :
    HasBoundedOrbit n :=
  Classical.byContradiction fun h =>
    (not_lt_of_ge (weighted_clock_sum_le_of_unbounded
      hn ((hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2 h) S b hb hw hwq)) hmass

#print axioms weighted_clock_sum_le_of_unbounded
#print axioms hasBoundedOrbit_of_weighted_clock_sum

end CollatzConjecture.WeakCoefficientOccupation
