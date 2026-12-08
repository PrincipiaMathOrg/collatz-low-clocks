import Collatz.Ledger.ShortcutSignedEndpoint
import Collatz.Ledger.ShortcutPoweredSurvival

/-! # The first-source-step recurrence for signed endpoint weights -/

namespace CollatzConjecture

open Finset Function

/-- The centered parity sign is positive at odd labels. -/
noncomputable def shortcutCenteredOddMark (n : ℕ) : ℝ := if Even n then -(1 / 2) else 1 / 2

/-- The endpoint parity sign, weighted by the survival of its source. -/
noncomputable def shortcutSignedSourceMark (t n : ℕ) : ℝ :=
  shortcutSurvival t n * shortcutCenteredOddMark (shortcutStep^[t] n)

/-- The centered residue contrast on the original dyadic block. -/
noncomputable def shortcutSignedSourceContrast (t : ℕ) : ℝ :=
  harmonicResidueContrast (shortcutSignedSourceMark t) (2 ^ t)

/-- The extra residue-two annulus from the range of the odd source branch. -/
noncomputable def shortcutSignedSourceBoundary (t : ℕ) : ℝ :=
  harmonicResidueTwoSum (shortcutSignedSourceMark t) (3 * 2 ^ t) -
    harmonicResidueTwoSum (shortcutSignedSourceMark t) (2 ^ t)

/-- Multiplying by a mark at the image commutes with the survival reindexing.
The first correction cancels the odd branch's reciprocal denominator exactly. -/
theorem harmonicSum_shortcutSurvival_succ_mul_comp (t N : ℕ) (F : ℕ → ℝ) :
    harmonicSum (fun n => shortcutSurvival (t + 1) n * F (shortcutStep n)) N =
      (1 / 2 : ℝ) * harmonicSum (fun y => shortcutSurvival t y * F y) (N / 2) +
      (3 / 2 : ℝ) * harmonicResidueTwoSum (fun y => shortcutSurvival t y * F y) ((3 * N + 1) / 2) := by
  unfold harmonicSum harmonicResidueTwoSum
  rw [← sum_filter_add_sum_filter_not (Icc 1 N) Even
    (fun n => shortcutSurvival (t + 1) n * F (shortcutStep n) / (n : ℝ)), mul_sum, mul_sum]
  congr 1
  · apply sum_bij (fun n _ => n / 2)
    · intro n hn
      simp only [mem_filter, mem_Icc, Nat.even_iff] at hn
      simp only [mem_Icc]
      omega
    · intro n hn z hz h
      simp only [mem_filter, mem_Icc, Nat.even_iff] at hn hz
      omega
    · intro y hy
      simp only [mem_Icc] at hy
      refine ⟨2 * y, ?_, by omega⟩
      simp only [mem_filter, mem_Icc, Nat.even_iff]
      omega
    · intro n hn
      have he := (mem_filter.mp hn).2
      have hnpos := (mem_Icc.mp (mem_filter.mp hn).1).1
      have h := congrArg (fun x : ℝ => x * F (shortcutStep n))
        (shortcutPoweredSurvival_succ_even t 1 hnpos he)
      simp only [pow_one, shortcutStep, ite_eq_left he] at h ⊢
      convert h using 1 <;> ring
  · apply sum_bij (fun n _ => (3 * n + 1) / 2)
    · intro n hn
      simp only [mem_filter, mem_Icc, Nat.even_iff] at hn ⊢
      omega
    · intro n hn z hz h
      omega
    · intro y hy
      simp only [mem_filter, mem_Icc] at hy
      refine ⟨(2 * y - 1) / 3, ?_, by omega⟩
      simp only [mem_filter, mem_Icc, Nat.even_iff]
      omega
    · intro n hn
      have hnot := (mem_filter.mp hn).2
      have ho := Nat.not_even_iff_odd.mp hnot
      have h := congrArg (fun x : ℝ => x * F (shortcutStep n))
        (shortcutPoweredSurvival_succ_odd t 0 ho)
      simp only [zero_add, pow_one, pow_zero, one_mul, shortcutStep, ite_eq_right hnot] at h ⊢
      convert h using 1 <;> ring

private theorem shortcutEndpointOddContrast_eq_harmonicSum_mark (t : ℕ) :
    shortcutEndpointOddContrast t = harmonicSum (shortcutSignedSourceMark t) (2 ^ t) := by
  unfold shortcutEndpointOddContrast harmonicSum shortcutSignedSourceMark shortcutCenteredOddMark
  exact sum_congr rfl (fun n _ => by ring)

/-- The even-or-odd source split isolates the interior residue contrast
and its signed boundary annulus. -/
theorem shortcutEndpointOddContrast_succ_sub_eq_signedSource (t : ℕ) :
    shortcutEndpointOddContrast (t + 1) - shortcutEndpointOddContrast t =
      (3 / 2 : ℝ) * (shortcutSignedSourceContrast t + shortcutSignedSourceBoundary t) := by
  have hhalf : (2 : ℕ) ^ (t + 1) / 2 = 2 ^ t := by rw [pow_succ]; omega
  have hodd : (3 * (2 : ℕ) ^ (t + 1) + 1) / 2 = 3 * 2 ^ t := by rw [pow_succ]; omega
  have h := harmonicSum_shortcutSurvival_succ_mul_comp t (2 ^ (t + 1))
    (fun y => shortcutCenteredOddMark (shortcutStep^[t] y))
  rw [hhalf, hodd] at h
  have hsplit : shortcutEndpointOddContrast (t + 1) =
      (1 / 2 : ℝ) * harmonicSum (shortcutSignedSourceMark t) (2 ^ t) +
      (3 / 2 : ℝ) * harmonicResidueTwoSum (shortcutSignedSourceMark t) (3 * 2 ^ t) := by
    rw [shortcutEndpointOddContrast_eq_harmonicSum_mark]
    have hmark (s : ℕ) : shortcutSignedSourceMark s =
        fun n => shortcutSurvival s n * shortcutCenteredOddMark (shortcutStep^[s] n) := rfl
    simpa only [hmark, iterate_succ_apply] using h
  unfold shortcutSignedSourceContrast shortcutSignedSourceBoundary
  rw [harmonicResidueContrast, hsplit, shortcutEndpointOddContrast_eq_harmonicSum_mark]
  ring

/-- The boundary difference consists exactly of the residue-two terms in
the annulus from the parent cutoff to three times that cutoff. -/
theorem shortcutSignedSourceBoundary_eq_shell (t : ℕ) :
    shortcutSignedSourceBoundary t =
      ∑ n ∈ (Ioc (2 ^ t) (3 * 2 ^ t)).filter (fun n => n % 3 = 2),
        shortcutSignedSourceMark t n / (n : ℝ) := by
  let N := (2 : ℕ) ^ t
  have hN : 0 < N := by dsimp [N]; positivity
  have hunion : Icc 1 (3 * N) = Icc 1 N ∪ Ioc N (3 * N) := by
    ext n
    simp only [mem_Icc, mem_Ioc, mem_union]
    omega
  have hd : Disjoint (Icc 1 N) (Ioc N (3 * N)) := by
    refine disjoint_left.mpr ?_
    simp only [mem_Icc, mem_Ioc]
    omega
  unfold shortcutSignedSourceBoundary harmonicResidueTwoSum
  rw [sum_filter, sum_filter, hunion, sum_union hd, add_sub_cancel_left, ← sum_filter]

/-- For a profile preserved by survival-weighted transport, the centered
residue sum at a finite cutoff is exactly a difference of two annuli. -/
theorem harmonicResidueContrast_eq_annuli_of_stationary_survival (p : ℕ → ℝ)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (X : ℕ) :
    (3 / 2 : ℝ) * harmonicResidueContrast p X =
      (1 / 2 : ℝ) * (harmonicSum p X - harmonicSum p (X / 2)) -
        (3 / 2 : ℝ) * (harmonicResidueTwoSum p ((3 * X + 1) / 2) -
          harmonicResidueTwoSum p X) := by
  have hzero (n : ℕ) : shortcutSurvival 0 n = 1 := by
    simp [shortcutSurvival, shortcutPrefixCorrection]
  have hmark : (fun n => shortcutSurvival 1 n * p (shortcutStep n)) = p := funext (fun n => (hp n).symm)
  have htransport := harmonicSum_shortcutSurvival_succ_mul_comp 0 X p
  simp only [zero_add, hzero, one_mul, hmark] at htransport
  unfold harmonicResidueContrast
  linarith only [htransport]

end CollatzConjecture
