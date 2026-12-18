import Collatz.Community.Ledger.PredWeightLiminf

/-!
# Uniform decay of the predecessor weight excludes divergent orbits

`UniformDecay` says the liminf predecessor weight tends to zero off the multiples of three:
`∀ ε > 0, ∃ Y, ∀ z ≥ Y, z % 3 ≠ 0 → predWeight z < ε`. It is kept as an explicit
hypothesis here and is not proved.

* `eq_two_pow_mul_of_reaches`: only the doublings `2^k z` reach a multiple of three `z`,
  because an odd step `3n + 1` is never divisible by three.
* `predWeight_eq_zero_of_three_dvd`: such targets have weight zero.
* `small_on_exitCandidates`, `statement_of_uniformDecay`,
  `noDivergentOrbit_of_uniformDecay`: under `UniformDecay` every exit candidate at a large
  cutoff has small weight (candidates satisfy `2X < 3z + 1`). This gives the route's
  `SmallExitWeight.Statement` with `w = predWeight` and the constant horizon `H = 40`,
  hence `NoDivergentOrbit` through `noDivergentOrbit_of_smallExitWeights`.

Nothing here bears on `noNontrivialCycle`.
-/

namespace CollatzConjecture
namespace PredWeightUniformDecay

open Filter PredWeightLiminf

/-- Only doublings reach a multiple of three. -/
theorem eq_two_pow_mul_of_reaches {z n : ℕ} (hz : 3 ∣ z) (h : reachesTarget z n) :
    ∃ k, n = 2 ^ k * z := by
  obtain ⟨i, hi⟩ := h
  induction i generalizing n with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at hi
    exact ⟨0, by simp [hi]⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply] at hi
    obtain ⟨k, hk⟩ := ih hi
    unfold collatzStep at hk
    split_ifs at hk with he
    · refine ⟨k + 1, ?_⟩
      rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc, ← hk]
      obtain ⟨m, rfl⟩ := he
      omega
    · exfalso
      have h3 : 3 ∣ 3 * n + 1 := by
        rw [hk]
        exact Dvd.dvd.mul_left hz _
      omega

/-- Along the cutoffs `4^m` the predecessor fraction of a multiple of three is at most
`2/(m+1)`. -/
theorem predecessorFraction_four_pow_le {z : ℕ} (hz : 3 ∣ z) (m : ℕ) :
    predecessorFraction z (4 ^ m) ≤ 2 / (m + 1) := by
  classical
  have hsub : (Finset.range (4 ^ m)).filter (fun j => reachesTarget z (j + 1)) ⊆
      (Finset.range (2 * m + 1)).image (fun k => 2 ^ k * z - 1) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨k, hk⟩ := eq_two_pow_mul_of_reaches hz hj.2
    have hz0 : 1 ≤ z := by
      rcases Nat.eq_zero_or_pos z with h0 | h0
      · rw [h0, mul_zero] at hk
        omega
      · exact h0
    have hpow : 2 ^ k ≤ 2 ^ (2 * m) := by
      calc 2 ^ k ≤ 2 ^ k * z := Nat.le_mul_of_pos_right _ hz0
        _ = j + 1 := hk.symm
        _ ≤ 4 ^ m := hj.1
        _ = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
    have hk2 : k ≤ 2 * m := (Nat.pow_le_pow_iff_right (by norm_num)).1 hpow
    rw [Finset.mem_image]
    exact ⟨k, Finset.mem_range.2 (by omega), by omega⟩
  have hcard : ((Finset.range (4 ^ m)).filter (fun j => reachesTarget z (j + 1))).card ≤
      2 * m + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)
  have hsq : (m + 1) ^ 2 ≤ 4 ^ m := by
    have h2 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    calc (m + 1) ^ 2 ≤ (2 ^ m) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = 4 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hcardR : (((Finset.range (4 ^ m)).filter
      (fun j => reachesTarget z (j + 1))).card : ℝ) ≤ 2 * m + 1 := by exact_mod_cast hcard
  have hsqR : ((m : ℝ) + 1) ^ 2 ≤ (4 : ℝ) ^ m := by exact_mod_cast hsq
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  unfold predecessorFraction positiveStartsFraction
  push_cast
  rw [div_le_div_iff₀ h4pos hm1]
  nlinarith [mul_le_mul_of_nonneg_right hcardR hm1.le, hsqR]

/-- Multiples of three carry weight zero. -/
theorem predWeight_eq_zero_of_three_dvd {z : ℕ} (hz : 3 ∣ z) : predWeight z = 0 := by
  refine le_antisymm ?_ (predWeight_nonneg z)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  apply predWeight_le_of_frequently
  intro N₀
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
  set m := max N₀ M
  refine ⟨4 ^ m, ?_, ?_⟩
  · calc N₀ ≤ m := le_max_left _ _
      _ ≤ 2 ^ m := Nat.lt_two_pow_self.le
      _ ≤ 4 ^ m := Nat.pow_le_pow_left (by norm_num) m
  · have hmM : (M : ℝ) ≤ m := by exact_mod_cast le_max_right N₀ M
    have hm1 : (0 : ℝ) < m + 1 := by positivity
    calc predecessorFraction z (4 ^ m) ≤ 2 / (m + 1) := predecessorFraction_four_pow_le hz m
      _ < ε := by
        rw [div_lt_iff₀ hm1]
        have h2 : 2 < M * ε := (div_lt_iff₀ hε).1 hM
        nlinarith [mul_le_mul_of_nonneg_right hmM hε.le]

/-- Uniform decay of the weight off the multiples of three. Kept as a hypothesis. -/
def UniformDecay : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Y : ℕ, ∀ z ≥ Y, z % 3 ≠ 0 → predWeight z < ε

/-- Under `UniformDecay`, all exit candidates at large cutoffs have small weight, for every
horizon function. -/
theorem small_on_exitCandidates (hUD : UniformDecay) (H : ℕ → ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ R : ℕ,
      ∃ X, R ≤ X ∧ ∀ z, ExitCandidate X (H X) z → predWeight z < ε := by
  intro ε hε R
  obtain ⟨Y, hY⟩ := hUD ε hε
  refine ⟨max R (2 * Y), le_max_left _ _, fun z hz => ?_⟩
  unfold ExitCandidate at hz
  obtain ⟨-, -, h2, -⟩ := hz
  have hmax := le_max_right R (2 * Y)
  have hzY : Y ≤ z := by omega
  by_cases h3 : z % 3 = 0
  · rw [predWeight_eq_zero_of_three_dvd (Nat.dvd_of_mod_eq_zero h3)]
    exact hε
  · exact hY z hzY h3

/-- `UniformDecay` gives the route statement with `w = predWeight` and horizon `H = 40`. -/
theorem statement_of_uniformDecay (hUD : UniformDecay) : SmallExitWeight.Statement :=
  ⟨predWeight, fun _ => 40, predWeight_le_step, predWeight_positive_on_unbounded,
    small_on_exitCandidates hUD _⟩

/-- **Glue.** Uniform decay of the predecessor weight excludes divergent orbits. -/
theorem noDivergentOrbit_of_uniformDecay (hUD : UniformDecay) : NoDivergentOrbit :=
  noDivergentOrbit_of_small_predWeight (fun _ => 40) (small_on_exitCandidates hUD _)

#print axioms eq_two_pow_mul_of_reaches
#print axioms predWeight_eq_zero_of_three_dvd
#print axioms small_on_exitCandidates
#print axioms statement_of_uniformDecay
#print axioms noDivergentOrbit_of_uniformDecay

end PredWeightUniformDecay
end CollatzConjecture
