import Mathlib
import Collatz.Community.Ledger.DobrushinContraction
import Collatz.Community.Ledger.DobrushinIteration

/-! [lean-g] DobrushinAlphaSummable (thinking-g). Summable form of
the Dobrushin pairing bound: for row-stochastic R with entries
>= delta, zero-sum v and bounded f, the pairings
sum_j vecPow R k v j * f j are summable in k when card*delta > 0,
with total absolute sum at most M * (sum_i |v i|) / (card*delta).
Abstract only; concrete R/pi/linf, primitivity of any census
matrix, persistence, gamma, StepOnS NOT established.
Consumer: thinking-g 053a closed-class screen (summable alpha
errors); v = linf - pi identification is a consumer hypothesis. -/

namespace DobrushinAlphaSummable

open Finset DobrushinContraction DobrushinIteration

variable {ι : Type*} [Fintype ι]

theorem abs_pairing_le [Nonempty ι]
    (R : ι → ι → ℝ) (v f : ι → ℝ) (δ M : ℝ) (hδ : 0 ≤ δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hv : ∑ i, v i = 0) (hf : ∀ j, |f j| ≤ M) (k : ℕ) :
    |∑ j, vecPow R k v j * f j|
      ≤ M * ((1 - (Fintype.card ι : ℝ) * δ) ^ k
        * ∑ i, |v i|) := by
  have hM : 0 ≤ M := by
    obtain ⟨j0⟩ := ‹Nonempty ι›
    exact le_trans (abs_nonneg (f j0)) (hf j0)
  calc |∑ j, vecPow R k v j * f j|
      ≤ ∑ j, |vecPow R k v j| * M := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hf j) (abs_nonneg _)
    _ = M * ∑ j, |vecPow R k v j| := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ ≤ M * ((1 - (Fintype.card ι : ℝ) * δ) ^ k
          * ∑ i, |v i|) :=
        mul_le_mul_of_nonneg_left
          (l1_vecPow_le R v δ hδ hRrow hentry hv k) hM

theorem summable_pairing [Nonempty ι]
    (R : ι → ι → ℝ) (v f : ι → ℝ) (δ M : ℝ) (hδ : 0 ≤ δ)
    (hδpos : 0 < (Fintype.card ι : ℝ) * δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hv : ∑ i, v i = 0) (hf : ∀ j, |f j| ≤ M) :
    Summable (fun k => ∑ j, vecPow R k v j * f j) := by
  have hcard : (Fintype.card ι : ℝ) * δ ≤ 1 :=
    card_mul_delta_le_one hRrow hentry
  have hrho0 : 0 ≤ 1 - (Fintype.card ι : ℝ) * δ := by linarith
  have hrho1 : 1 - (Fintype.card ι : ℝ) * δ < 1 := by linarith
  refine Summable.of_norm_bounded
    (g := fun k => (M * ∑ i, |v i|)
      * (1 - (Fintype.card ι : ℝ) * δ) ^ k) ?_ ?_
  · exact Summable.mul_left _
      (summable_geometric_of_lt_one hrho0 hrho1)
  · intro k
    rw [Real.norm_eq_abs]
    have h := abs_pairing_le R v f δ M hδ hRrow hentry hv hf k
    refine le_trans h (le_of_eq ?_)
    ring

theorem tsum_abs_pairing_le [Nonempty ι]
    (R : ι → ι → ℝ) (v f : ι → ℝ) (δ M : ℝ) (hδ : 0 ≤ δ)
    (hδpos : 0 < (Fintype.card ι : ℝ) * δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hv : ∑ i, v i = 0) (hf : ∀ j, |f j| ≤ M) :
    ∑' k, |∑ j, vecPow R k v j * f j|
      ≤ M * (∑ i, |v i|) / ((Fintype.card ι : ℝ) * δ) := by
  have hcard : (Fintype.card ι : ℝ) * δ ≤ 1 :=
    card_mul_delta_le_one hRrow hentry
  have hrho0 : 0 ≤ 1 - (Fintype.card ι : ℝ) * δ := by linarith
  have hrho1 : 1 - (Fintype.card ι : ℝ) * δ < 1 := by linarith
  have hM : 0 ≤ M := by
    obtain ⟨j0⟩ := ‹Nonempty ι›
    exact le_trans (abs_nonneg (f j0)) (hf j0)
  have hC : 0 ≤ M * ∑ i, |v i| :=
    mul_nonneg hM (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have hbound : ∀ k, |∑ j, vecPow R k v j * f j|
      ≤ (M * ∑ i, |v i|)
        * (1 - (Fintype.card ι : ℝ) * δ) ^ k := by
    intro k
    have h := abs_pairing_le R v f δ M hδ hRrow hentry hv hf k
    refine le_trans h (le_of_eq ?_)
    ring
  have hsumm : Summable (fun k =>
      (M * ∑ i, |v i|)
        * (1 - (Fintype.card ι : ℝ) * δ) ^ k) :=
    Summable.mul_left _
      (summable_geometric_of_lt_one hrho0 hrho1)
  have hsumm_abs : Summable
      (fun k => |∑ j, vecPow R k v j * f j|) :=
    Summable.of_nonneg_of_le (fun k => abs_nonneg _) hbound hsumm
  calc ∑' k, |∑ j, vecPow R k v j * f j|
      ≤ ∑' k, (M * ∑ i, |v i|)
          * (1 - (Fintype.card ι : ℝ) * δ) ^ k :=
        Summable.tsum_le_tsum hbound hsumm_abs hsumm
    _ = M * (∑ i, |v i|) / ((Fintype.card ι : ℝ) * δ) := by
        rw [tsum_mul_left,
          tsum_geometric_of_lt_one hrho0 hrho1]
        have h1 : (1 : ℝ) - (1 - (Fintype.card ι : ℝ) * δ)
            = (Fintype.card ι : ℝ) * δ := by ring
        rw [h1, div_eq_mul_inv]

end DobrushinAlphaSummable
