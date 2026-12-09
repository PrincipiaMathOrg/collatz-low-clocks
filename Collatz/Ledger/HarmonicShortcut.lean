import Collatz.Ledger.MixedResiduesMore

/-!
# Finite harmonic sums for the shortcut map
-/

namespace CollatzConjecture

noncomputable section

open Finset

/-- The harmonic sum of `F` over positive integers through `N`. -/
def harmonicSum (F : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, F n / (n : ℝ)

/-- The part of the harmonic sum in the image residue of the odd shortcut branch. -/
def harmonicResidueTwoSum (F : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 N).filter (fun n => n % 3 = 2), F n / (n : ℝ)

/-- The correction from the `+1` in the odd shortcut branch. -/
def harmonicOddCorrection (F : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 N).filter (fun n => n % 3 = 2), F n / ((n : ℝ) * (2 * n - 1))

/-- The finite harmonic sum of the one-step change in `F`. -/
def harmonicStepDefect (F : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, (F n - F (shortcutStep n)) / (n : ℝ)

/-- The signed harmonic discrepancy of the residue two modulo three. -/
def harmonicResidueContrast (F : ℕ → ℝ) (N : ℕ) : ℝ :=
  harmonicResidueTwoSum F N - (1 / 3 : ℝ) * harmonicSum F N

/-- A termwise form of the residue contrast, with the signed residue coefficient. -/
theorem harmonicResidueContrast_eq_sum (F : ℕ → ℝ) (N : ℕ) :
    harmonicResidueContrast F N =
      ∑ n ∈ Icc 1 N, ((if n % 3 = 2 then 1 else 0) - (1 / 3 : ℝ)) * F n / (n : ℝ) := by
  rw [harmonicResidueContrast, harmonicResidueTwoSum, harmonicSum, Finset.sum_filter,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases h : n % 3 = 2 <;> simp [h] <;> ring

private theorem harmonicSum_shortcut_even (F : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ (Icc 1 N).filter Even, F (shortcutStep n) / (n : ℝ)) =
      (1 / 2 : ℝ) * harmonicSum F (N / 2) := by
  rw [harmonicSum, Finset.mul_sum]
  apply Finset.sum_bij (fun n _ => n / 2)
  · intro n hn
    simp only [mem_filter, mem_Icc, Nat.even_iff] at hn
    simp only [mem_Icc]
    omega
  · intro n hn m hm hnm
    simp only [mem_filter, mem_Icc, Nat.even_iff] at hn hm
    omega
  · intro y hy
    simp only [mem_Icc] at hy
    refine ⟨2 * y, ?_, by omega⟩
    simp only [mem_filter, mem_Icc, Nat.even_iff]
    omega
  · intro n hn
    have he := (mem_filter.mp hn).2
    have hn' : 1 ≤ n := (mem_Icc.mp (mem_filter.mp hn).1).1
    have hdouble : 2 * (n / 2) = n := by
      rw [Nat.even_iff] at he
      omega
    have hy : (n / 2 : ℕ) ≠ 0 := by omega
    have hyR : ((n / 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hy
    have hdoubleR : 2 * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hdouble
    simp only [shortcutStep, ite_eq_left he]
    rw [← hdoubleR]
    field_simp

private theorem harmonicSum_shortcut_odd (F : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ (Icc 1 N).filter (fun n => ¬ Even n), F (shortcutStep n) / (n : ℝ)) =
      (3 / 2 : ℝ) * (harmonicResidueTwoSum F ((3 * N + 1) / 2) +
        harmonicOddCorrection F ((3 * N + 1) / 2)) := by
  rw [harmonicResidueTwoSum, harmonicOddCorrection, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_bij (fun n _ => (3 * n + 1) / 2)
  · intro n hn
    simp only [mem_filter, mem_Icc, Nat.even_iff] at hn ⊢
    omega
  · intro n hn m hm hnm
    omega
  · intro y hy
    simp only [mem_filter, mem_Icc] at hy
    refine ⟨(2 * y - 1) / 3, ?_, ?_⟩
    · simp only [mem_filter, mem_Icc, Nat.even_iff]
      omega
    · omega
  · intro n hn
    let y := (3 * n + 1) / 2
    have ho := (mem_filter.mp hn).2
    have hn' : 1 ≤ n := (mem_Icc.mp (mem_filter.mp hn).1).1
    have htwice : 2 * y = 3 * n + 1 := by
      rw [Nat.even_iff] at ho
      dsimp [y]
      omega
    have htwiceR : 2 * (y : ℝ) = 3 * (n : ℝ) + 1 := by exact_mod_cast htwice
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hyR : (y : ℝ) ≠ 0 := by
      exact_mod_cast (show y ≠ 0 by omega)
    have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hsub : 2 * (y : ℝ) - 1 ≠ 0 := by linarith
    simp only [shortcutStep, ite_eq_right ho]
    change F y / (n : ℝ) = (3 / 2 : ℝ) * (F y / (y : ℝ) +
      F y / ((y : ℝ) * (2 * (y : ℝ) - 1)))
    field_simp
    linear_combination (2 * F y * (y : ℝ)) * htwiceR

/-- Reindex the even and odd contributions to the harmonic sum of the shortcut image. -/
theorem harmonicSum_shortcut (F : ℕ → ℝ) (N : ℕ) :
    harmonicSum (F ∘ shortcutStep) N =
      (1 / 2 : ℝ) * harmonicSum F (N / 2) +
      (3 / 2 : ℝ) * (harmonicResidueTwoSum F ((3 * N + 1) / 2) +
        harmonicOddCorrection F ((3 * N + 1) / 2)) := by
  rw [harmonicSum_shortcut_even (F := F) (N := N) |>.symm,
    harmonicSum_shortcut_odd (F := F) (N := N) |>.symm]
  symm
  exact Finset.sum_filter_add_sum_filter_not (Icc 1 N) Even _

/-- Move the odd correction to the defect side of the finite shortcut identity. -/
theorem harmonicStepDefect_add_oddCorrection (F : ℕ → ℝ) (N : ℕ) :
    harmonicStepDefect F N + (3 / 2 : ℝ) * harmonicOddCorrection F ((3 * N + 1) / 2) =
      harmonicSum F N - (1 / 2 : ℝ) * harmonicSum F (N / 2) -
        (3 / 2 : ℝ) * harmonicResidueTwoSum F ((3 * N + 1) / 2) := by
  have h : harmonicStepDefect F N = harmonicSum F N - harmonicSum (F ∘ shortcutStep) N := by
    simp only [harmonicStepDefect, harmonicSum, sub_div, Finset.sum_sub_distrib, Function.comp_apply]
  rw [h, harmonicSum_shortcut]
  ring

/-- Express the residue contrast, step defect and odd correction as two annular sums. -/
theorem harmonicResidueContrast_balance (F : ℕ → ℝ) (N : ℕ) :
    harmonicResidueContrast F N + (2 / 3 : ℝ) * harmonicStepDefect F N +
        harmonicOddCorrection F ((3 * N + 1) / 2) =
      (1 / 3 : ℝ) * (harmonicSum F N - harmonicSum F (N / 2)) -
        (harmonicResidueTwoSum F ((3 * N + 1) / 2) - harmonicResidueTwoSum F N) := by
  unfold harmonicResidueContrast
  linarith only [harmonicStepDefect_add_oddCorrection F N]

/-- The signed indicator of class `r` against class zero modulo three. -/
def modThreeContrast (r n : ℕ) : ℝ :=
  (if n % 3 = r then 1 else 0) - (if n % 3 = 0 then 1 else 0)

/-- Compare odd starts in class two with odd starts in class zero modulo three. -/
def harmonicOddResidueDifference (F : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 N).filter (fun n => ¬Even n), modThreeContrast 2 n * F n / (n : ℝ)

/-- Removing the even terms leaves one boundary annulus for a mark invariant under doubling. -/
theorem harmonicResidueContrast_eq_odd_sub_annulus {F : ℕ → ℝ}
    (hF : ∀ n, F (2 * n) = F n) (N : ℕ) :
    harmonicResidueContrast F N =
      (2 / 3 : ℝ) * harmonicOddResidueDifference F N -
        (1 / 3 : ℝ) * (harmonicSum (fun n => modThreeContrast 1 n * F n) N -
          harmonicSum (fun n => modThreeContrast 1 n * F n) (N / 2)) := by
  let G (r n : ℕ) : ℝ := modThreeContrast r n * F n
  have hdouble (n : ℕ) : G 2 (2 * n) = G 1 n := by
    have h0 : (2 * n) % 3 = 0 ↔ n % 3 = 0 := by omega
    have h1 : (2 * n) % 3 = 2 ↔ n % 3 = 1 := by omega
    simp only [G, modThreeContrast, hF, h0, h1]
  have heven :
      (∑ n ∈ (Icc 1 N).filter Even, G 2 n / (n : ℝ)) =
        (1 / 2 : ℝ) * harmonicSum (G 1) (N / 2) := by
    rw [← harmonicSum_shortcut_even (F := G 1)]
    apply Finset.sum_congr rfl
    intro n hn
    have he := (mem_filter.mp hn).2
    have hn2 : 2 * (n / 2) = n := by
      have hnpar := Nat.even_iff.mp he
      omega
    rw [shortcutStep, ite_eq_left he, ← hdouble (n / 2), hn2]
  have hsplit : harmonicSum (G 2) N =
      harmonicOddResidueDifference F N + (1 / 2 : ℝ) * harmonicSum (G 1) (N / 2) := by
    rw [← heven, harmonicOddResidueDifference, harmonicSum, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not (Icc 1 N) Even _).symm
  have hcoeff (n : ℕ) :
      (if n % 3 = 2 then (1 : ℝ) else 0) - 1 / 3 =
        (2 / 3 : ℝ) * modThreeContrast 2 n - (1 / 3 : ℝ) * modThreeContrast 1 n := by
    have hn : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hn with h | h | h <;> norm_num [modThreeContrast, h]
  have hcontrast : harmonicResidueContrast F N =
      (2 / 3 : ℝ) * harmonicSum (G 2) N - (1 / 3 : ℝ) * harmonicSum (G 1) N := by
    rw [harmonicResidueContrast_eq_sum]
    simp only [harmonicSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [hcoeff]
    dsimp only [G]
    ring
  change _ = _ * _ - _ * (harmonicSum (G 1) N - harmonicSum (G 1) (N / 2))
  rw [hcontrast, hsplit]
  ring

end

end CollatzConjecture
