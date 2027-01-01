import Collatz.Community.Ledger.WeightedSquareRoot
import Collatz.Community.Ledger.OrientAdjPowerTransfer

/-!
# hart-threshold: the weighted (summable) form of the √-saving route

Pure composition of landed results:
* `WeightedSquareRoot.tulip_oriented` (fabianfranz, landed 27 Dec);
* `reachesOneBool_both_pos_upper_density_of_not_collatz` (Mazur, landed);
* `reachesOneBool_finDefect`, `formX_norm_ne_form3x2_norm` (landed).

It replaces the pointwise hypothesis `V_k ≤ C 2^k / k^(1/2+δ)` of
`collatz_of_orient_x_3x2_sqrt_saving_uncond` by `∑_k V_k / (2^k √(k+1)) < ∞`.
-/

namespace CollatzConjecture.HartWeightedSummable

open Finset
open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.OrientAdjPower
open CollatzConjecture.Ceiling.CumulativeSquareRoot
open CollatzConjecture.Ceiling.OrientedHarmonicMass

/-- Weighted form, per integer: `∑_n [n reaches 1, 3n+2 does not] / (n √(⌊log₂ n⌋+1)) < ∞`. -/
theorem collatz_of_orient_x_3x2_weighted
    (h : Summable (chiveWeight reachesOneBool formX form3x2 (1/2))) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  by_contra hbad
  obtain ⟨p, q⟩ := reachesOneBool_both_pos_upper_density_of_not_collatz hbad
  exact CollatzConjecture.Ceiling.WeightedSquareRoot.tulip_oriented
    reachesOneBool_finDefect p q formX_norm_ne_form3x2_norm h

/-- The reverse orientation (`3n+2` reaches 1, `n` does not) suffices as well. -/
theorem collatz_of_orient_3x2_x_weighted
    (h : Summable (chiveWeight reachesOneBool form3x2 formX (1/2))) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  by_contra hbad
  obtain ⟨p, q⟩ := reachesOneBool_both_pos_upper_density_of_not_collatz hbad
  exact CollatzConjecture.Ceiling.WeightedSquareRoot.tulip_oriented
    reachesOneBool_finDefect p q (Ne.symm formX_norm_ne_form3x2_norm) h

/-- One octave of the weighted mass is at most `orientCount / (2^k √(k+1))`. -/
lemma block_le (g : ℕ → Bool) (P Q : AffineForm) (k : ℕ) :
    ∑ n ∈ Ico (2^k) (2^(k+1)), chiveWeight g P Q (1/2) n ≤
      (orientCount g P Q true false (2^k) : ℝ) / (2^k * Real.sqrt ((k:ℝ)+1)) := by
  have hs : 0 < Real.sqrt ((k:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
  have e2 : 2^(k+1) = 2 * 2^k := by ring
  have e : (orientCount g P Q true false (2^k) : ℝ) / (2^k * Real.sqrt ((k:ℝ)+1)) =
      ∑ n ∈ Ico (2^k) (2^(k+1)),
        (if g (P.evalNat n) = true ∧ g (Q.evalNat n) = false then
          1/(2^k * Real.sqrt ((k:ℝ)+1)) else 0) := by
    have ho : orientCount g P Q true false (2^k) =
        ((Ico (2^k) (2 * 2^k)).filter
          (fun n => g (P.evalNat n) = true ∧ g (Q.evalNat n) = false)).card := rfl
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      ho, e2]
    ring
  rw [e]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨h1, h2⟩ := mem_Ico.mp hn
  have hlog : Nat.log 2 n = k := Nat.log_eq_of_pow_le_of_lt_pow h1 h2
  have hn0 : (2:ℝ)^k ≤ (n:ℝ) := by exact_mod_cast h1
  unfold chiveWeight marjPay
  rw [hlog, ← Real.sqrt_eq_rpow]
  split_ifs
  · rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hn0 hs.le)
  · simp

/-- **Octave form.** If `∑_k V_k / (2^k √(k+1)) < ∞`, where
`V_k = #{n ∈ [2^k, 2^(k+1)) : n reaches 1, 3n+2 does not}`, then both open steps hold. -/
theorem collatz_of_orient_x_3x2_octave_summable
    (h : Summable (fun k : ℕ =>
      (orientCount reachesOneBool formX form3x2 true false (2^k) : ℝ) /
        (2^k * Real.sqrt ((k:ℝ)+1)))) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply collatz_of_orient_x_3x2_weighted
  set f := chiveWeight reachesOneBool formX form3x2 (1/2) with hf
  have f0 : f 0 = 0 := by simp [hf, chiveWeight, marj_zero]
  refine summable_of_sum_range_le (c := ∑' k : ℕ,
      (orientCount reachesOneBool formX form3x2 true false (2^k) : ℝ) /
        (2^k * Real.sqrt ((k:ℝ)+1)))
    (fun n => chive_weight _ _ _ _ n) (fun N => ?_)
  have hN : N ≤ 2^N := Nat.lt_two_pow_self.le
  calc ∑ i ∈ range N, f i ≤ ∑ i ∈ range (2^N), f i :=
        sum_le_sum_of_subset_of_nonneg (range_mono hN) (fun i _ _ => chive_weight _ _ _ _ i)
    _ = ∑ i ∈ range N, ∑ n ∈ Ico (2^i) (2^(i+1)), f n := by
        rw [← CollatzConjecture.Ceiling.WeightedSquareRoot.tulip_blocks f f0 N]; rfl
    _ ≤ ∑ i ∈ range N, (orientCount reachesOneBool formX form3x2 true false (2^i) : ℝ) /
          (2^i * Real.sqrt ((i:ℝ)+1)) := sum_le_sum fun i _ => block_le _ _ _ i
    _ ≤ _ := h.sum_le_tsum _ (fun i _ => by positivity)

end CollatzConjecture.HartWeightedSummable

#print axioms CollatzConjecture.HartWeightedSummable.collatz_of_orient_x_3x2_weighted
#print axioms CollatzConjecture.HartWeightedSummable.collatz_of_orient_x_3x2_octave_summable
