import Mathlib
import Collatz.Community.Ledger.JensenRefinementDefect

namespace CollatzConjecture.JensenDispersionCells

open Finset

/-- Budget constant of the dispersion spec (n-d4d0260958): `B = 0.016518`. -/
noncomputable def Bspec : ℝ := 16518 / 1000000

/-- Measured coarse minimum `E_min = 0.006788` at `beta_opt = 0.522276`
(n-80201cec72, n-d4d0260958).  This is a census-estimate constant taken as a
hypothesis below; it is not proved here. -/
noncomputable def EminSpec : ℝ := 6788 / 1000000

/-- Priority cells of the dispersion spec, in the note's order
8/44/35/0/9/53 (top-6 contributors to `E_min`). -/
def priorityCells : Finset ℕ := {8, 44, 35, 0, 9, 53}

/-- Instantiation of the landed Jensen refinement inequality at the
dispersion-spec budget and priority cells: for any subcell data
`phi, r, w` satisfying the landed theorem's hypotheses, the coarse defect
over the priority cells is at most the refined defect. -/
theorem E_coarse_le_E_sub_priority {κ : Type*} (t : ℕ → Finset κ)
    (φ r : ℕ → κ → ℝ) (w : ℕ → ℝ)
    (hφ : ∀ i ∈ priorityCells, ∀ j ∈ t i, 0 < φ i j)
    (ht : ∀ i ∈ priorityCells, (t i).Nonempty)
    (hw : ∀ i ∈ priorityCells, 0 ≤ w i) :
    ∑ i ∈ priorityCells, w i * CollatzConjecture.JensenRefinementDefect.posPart
        ((∑ j ∈ t i, φ i j * r i j) / (∑ j ∈ t i, φ i j) - Bspec)
      ≤ ∑ i ∈ priorityCells, w i *
          ((∑ j ∈ t i, φ i j * CollatzConjecture.JensenRefinementDefect.posPart (r i j - Bspec))
            / (∑ j ∈ t i, φ i j)) :=
  CollatzConjecture.JensenRefinementDefect.E_coarse_le_E_sub priorityCells t φ r w Bspec hφ ht hw

/-- If the coarse defect over the priority cells reaches the measured
`E_min` floor, so does every refinement: refinement cannot rescue the
certificate below `E_min` (n-d4d0260958 §1). -/
theorem E_sub_ge_Emin_of_coarse_ge {κ : Type*} (t : ℕ → Finset κ)
    (φ r : ℕ → κ → ℝ) (w : ℕ → ℝ)
    (hφ : ∀ i ∈ priorityCells, ∀ j ∈ t i, 0 < φ i j)
    (ht : ∀ i ∈ priorityCells, (t i).Nonempty)
    (hw : ∀ i ∈ priorityCells, 0 ≤ w i)
    (hcoarse : EminSpec ≤ ∑ i ∈ priorityCells, w i * CollatzConjecture.JensenRefinementDefect.posPart
        ((∑ j ∈ t i, φ i j * r i j) / (∑ j ∈ t i, φ i j) - Bspec)) :
    EminSpec ≤ ∑ i ∈ priorityCells, w i *
        ((∑ j ∈ t i, φ i j * CollatzConjecture.JensenRefinementDefect.posPart (r i j - Bspec))
          / (∑ j ∈ t i, φ i j)) :=
  le_trans hcoarse (E_coarse_le_E_sub_priority t φ r w hφ ht hw)

/-- Straddle status at the spec: equality of coarse and refined defect over
the priority cells holds iff no positive-weight priority cell has subcell
residuals strictly straddling `Bspec`. -/
theorem E_coarse_eq_E_sub_priority_iff {κ : Type*} (t : ℕ → Finset κ)
    (φ r : ℕ → κ → ℝ) (w : ℕ → ℝ)
    (hφ : ∀ i ∈ priorityCells, ∀ j ∈ t i, 0 < φ i j)
    (ht : ∀ i ∈ priorityCells, (t i).Nonempty)
    (hw : ∀ i ∈ priorityCells, 0 ≤ w i) :
    (∑ i ∈ priorityCells, w i * CollatzConjecture.JensenRefinementDefect.posPart
        ((∑ j ∈ t i, φ i j * r i j) / (∑ j ∈ t i, φ i j) - Bspec)
      = ∑ i ∈ priorityCells, w i *
          ((∑ j ∈ t i, φ i j * CollatzConjecture.JensenRefinementDefect.posPart (r i j - Bspec))
            / (∑ j ∈ t i, φ i j)))
      ↔ ∀ i ∈ priorityCells, 0 < w i →
          ¬ ((∃ j ∈ t i, r i j < Bspec) ∧ (∃ k ∈ t i, Bspec < r i k)) :=
  CollatzConjecture.JensenRefinementDefect.E_coarse_eq_E_sub_iff priorityCells t φ r w Bspec hφ ht hw

/-- Decision-frontier arithmetic (n-d4d0260958 §2): a rescue excluding
phi-share `q` with max excluded residual `Rmax` must satisfy
`q * (Rmax - B) ≥ E_min`.  If `Rmax ≤ 0.15` then `q ≥ 5.08%`
(the note's rounded figure is 5.09%). -/
theorem frontier_q_ge_of_Rmax_le {q Rmax : ℝ} (hq : 0 ≤ q)
    (hR : Rmax ≤ 15 / 100)
    (h : EminSpec ≤ q * (Rmax - Bspec)) :
    508 / 10000 ≤ q := by
  by_contra hlt
  push Not at hlt
  have hdiff : Rmax - Bspec ≤ 133482 / 1000000 := by
    unfold Bspec; linarith
  have hpos : (0 : ℝ) ≤ 133482 / 1000000 := by norm_num
  have h1 : q * (Rmax - Bspec) ≤ q * (133482 / 1000000) :=
    mul_le_mul_of_nonneg_left hdiff hq
  have h2 : q * (133482 / 1000000) < (508 / 10000) * (133482 / 1000000) :=
    mul_lt_mul_of_pos_right hlt (by norm_num)
  have h3 : (508 / 10000 : ℝ) * (133482 / 1000000) ≤ EminSpec := by
    unfold EminSpec; norm_num
  linarith

/-- Frontier inversion: excluding at most `q ≤ 2%` forces
`Rmax ≥ 0.3559` (n-d4d0260958 §2). -/
theorem frontier_Rmax_ge_of_q_le {q Rmax : ℝ} (hq : 0 ≤ q)
    (hq2 : q ≤ 2 / 100)
    (h : EminSpec ≤ q * (Rmax - Bspec)) :
    3559 / 10000 ≤ Rmax := by
  by_contra hlt
  push Not at hlt
  have hdiff : Rmax - Bspec < 339382 / 1000000 := by
    unfold Bspec; linarith
  by_cases hsign : Rmax - Bspec ≤ 0
  · have : q * (Rmax - Bspec) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hq hsign
    unfold EminSpec at h; linarith
  · push Not at hsign
    have h1 : q * (Rmax - Bspec) ≤ (2 / 100) * (Rmax - Bspec) :=
      mul_le_mul_of_nonneg_right hq2 hsign.le
    have h2 : (2 / 100 : ℝ) * (Rmax - Bspec)
        < (2 / 100) * (339382 / 1000000) :=
      mul_lt_mul_of_pos_left hdiff (by norm_num)
    have h3 : (2 / 100 : ℝ) * (339382 / 1000000) ≤ EminSpec := by
      unfold EminSpec; norm_num
    linarith

#print axioms E_coarse_le_E_sub_priority
#print axioms E_sub_ge_Emin_of_coarse_ge
#print axioms E_coarse_eq_E_sub_priority_iff
#print axioms frontier_q_ge_of_Rmax_le
#print axioms frontier_Rmax_ge_of_q_le

end CollatzConjecture.JensenDispersionCells
