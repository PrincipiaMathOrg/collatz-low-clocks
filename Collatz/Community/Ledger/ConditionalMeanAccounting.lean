import Mathlib

/-!
# Within/composition accounting identity for conditional means

Formalizes the abstract identity requested in part `lean-ec315c853af0`
(source note `n-813201386c`), finite-sum form, hypotheses explicit.

A finite weighted population is partitioned by source cell.  Survivors
landing in cell `d` carry a source value `kSrc` and a landing value
`kLand`.  Writing `mu'` for the weighted mean landing value in cell `d`
and `mu` for the (arbitrary, in applications pre-move) reference mean of
cell `d`, the change splits exactly as

  `mu' - mu = E[kLand - kSrc | land d] + (E[kSrc | land d] - mu)`,

a within term plus a composition (selection) term, and the composition
term further splits over source cells `s` as

  `E[kSrc | land d] - mu = ∑ s, share_s * (E[kSrc | land d, src s] - mu)`.

The identity holds for every real `mu`; no positivity of weights is
needed except in the share form for source cells of zero total weight,
where nonneg weights make the corresponding summand vanish.  This is
pure accounting: it proves no decay, no descent, and discharges neither
Row314 callback nor ChartAsk.
-/

namespace ConditionalMeanAccounting

open Finset

variable {α σ : Type*} [DecidableEq σ]

/-- Total weight of survivors landing in cell `d`. -/
noncomputable def landWeight (pop : Finset α) (w : α → ℝ) (land : α → σ)
    (d : σ) : ℝ :=
  ∑ i ∈ pop.filter (fun i => land i = d), w i

/-- Weighted mean of a value `k` over survivors landing in cell `d`. -/
noncomputable def landMean (pop : Finset α) (w : α → ℝ) (land : α → σ)
    (d : σ) (k : α → ℝ) : ℝ :=
  (∑ i ∈ pop.filter (fun i => land i = d), w i * k i) /
    landWeight pop w land d

/-- Total weight of survivors from source cell `s` landing in cell `d`. -/
noncomputable def cellWeight (pop : Finset α) (w : α → ℝ)
    (src land : α → σ) (s d : σ) : ℝ :=
  ∑ i ∈ pop.filter (fun i => land i = d ∧ src i = s), w i

/-- Weighted mean of `k` over survivors from source cell `s` landing in
cell `d`. -/
noncomputable def cellMean (pop : Finset α) (w : α → ℝ)
    (src land : α → σ) (s d : σ) (k : α → ℝ) : ℝ :=
  (∑ i ∈ pop.filter (fun i => land i = d ∧ src i = s), w i * k i) /
    cellWeight pop w src land s d

/-- The within/composition split: the change in the cell-`d` mean is the
within term `E[kLand - kSrc | land d]` plus the composition term
`E[kSrc | land d] - mu`, for any reference mean `mu`, provided the
landing weight is nonzero. -/
theorem mean_change_eq_within_add_composition
    (pop : Finset α) (w : α → ℝ) (land : α → σ) (d : σ)
    (kSrc kLand : α → ℝ) (mu : ℝ)
    (hW : landWeight pop w land d ≠ 0) :
    landMean pop w land d kLand - mu
      = landMean pop w land d (fun i => kLand i - kSrc i)
        + (landMean pop w land d kSrc - mu) := by
  have hsum :
      (∑ i ∈ pop.filter (fun i => land i = d), w i * (kLand i - kSrc i))
        = (∑ i ∈ pop.filter (fun i => land i = d), w i * kLand i)
          - ∑ i ∈ pop.filter (fun i => land i = d), w i * kSrc i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold landMean
  rw [hsum]
  field_simp
  ring

/-- Partition of a landing-cell sum over source cells: if every survivor
landing in `d` has source in `cells`, the weighted sum over the landing
cell is the sum over source cells of the cell sums. -/
theorem land_sum_eq_sum_cells
    (pop : Finset α) (src land : α → σ) (d : σ) (cells : Finset σ)
    (f : α → ℝ)
    (hcover : ∀ i ∈ pop, land i = d → src i ∈ cells) :
    (∑ i ∈ pop.filter (fun i => land i = d), f i)
      = ∑ s ∈ cells,
          ∑ i ∈ pop.filter (fun i => land i = d ∧ src i = s), f i := by
  have h := Finset.sum_fiberwise_of_maps_to
    (s := pop.filter (fun i => land i = d)) (t := cells) (g := src)
    (f := f) (fun i hi => by
      simp only [Finset.mem_filter] at hi
      exact hcover i hi.1 hi.2)
  rw [← h]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  ext i
  simp only [Finset.mem_filter]
  tauto

/-- The composition term splits over source cells in numerator form:
`E[kSrc | land d] - mu` equals the sum over source cells of
`(cell numerator - mu * cell weight) / landing weight`.  This form needs
no positivity and no nonzero cell weights. -/
theorem composition_eq_sum_cells
    (pop : Finset α) (w : α → ℝ) (src land : α → σ) (d : σ)
    (cells : Finset σ) (kSrc : α → ℝ) (mu : ℝ)
    (hcover : ∀ i ∈ pop, land i = d → src i ∈ cells)
    (hW : landWeight pop w land d ≠ 0) :
    landMean pop w land d kSrc - mu
      = ∑ s ∈ cells,
          ((∑ i ∈ pop.filter (fun i => land i = d ∧ src i = s),
              w i * kSrc i)
            - mu * cellWeight pop w src land s d)
            / landWeight pop w land d := by
  have hnum := land_sum_eq_sum_cells pop src land d cells
    (fun i => w i * kSrc i) hcover
  have hwt : landWeight pop w land d
      = ∑ s ∈ cells, cellWeight pop w src land s d := by
    unfold landWeight cellWeight
    exact land_sum_eq_sum_cells pop src land d cells w hcover
  unfold landMean
  rw [hnum, Finset.sum_div]
  have hmu : mu = ∑ s ∈ cells,
      (mu * cellWeight pop w src land s d) / landWeight pop w land d := by
    rw [← Finset.sum_div, ← Finset.mul_sum, ← hwt]
    field_simp
  nth_rewrite 1 [hmu]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sub_div]

/-- Share form of the composition split, as requested:
`E[kSrc | land d] - mu
   = ∑ s, share_s * (E[kSrc | land d, src s] - mu)`
where `share_s = cellWeight s / landWeight`.  Nonnegative weights are
assumed so that zero-weight source cells contribute zero. -/
theorem composition_eq_sum_shares
    (pop : Finset α) (w : α → ℝ) (src land : α → σ) (d : σ)
    (cells : Finset σ) (kSrc : α → ℝ) (mu : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hcover : ∀ i ∈ pop, land i = d → src i ∈ cells)
    (hW : landWeight pop w land d ≠ 0) :
    landMean pop w land d kSrc - mu
      = ∑ s ∈ cells,
          (cellWeight pop w src land s d / landWeight pop w land d)
            * (cellMean pop w src land s d kSrc - mu) := by
  rw [composition_eq_sum_cells pop w src land d cells kSrc mu hcover hW]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : cellWeight pop w src land s d = 0
  · -- Zero-weight cell: every weight in it vanishes, so its numerator
    -- vanishes too and both sides are zero.
    have hnum : (∑ i ∈ pop.filter (fun i => land i = d ∧ src i = s),
        w i * kSrc i) = 0 := by
      have hzero : ∀ i ∈ pop.filter (fun i => land i = d ∧ src i = s),
          w i = 0 := by
        have h := (Finset.sum_eq_zero_iff_of_nonneg
          (s := pop.filter (fun i => land i = d ∧ src i = s))
          (f := w) (fun i _ => hw i)).mp hs
        exact h
      exact Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_mul]
    rw [hnum, hs]
    simp
  · unfold cellMean
    field_simp

/-- Full accounting identity combining both splits:
`mu' - mu = within + ∑ s, share_s * (E[kSrc | land d, src s] - mu)`. -/
theorem mean_change_eq_within_add_shares
    (pop : Finset α) (w : α → ℝ) (src land : α → σ) (d : σ)
    (cells : Finset σ) (kSrc kLand : α → ℝ) (mu : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hcover : ∀ i ∈ pop, land i = d → src i ∈ cells)
    (hW : landWeight pop w land d ≠ 0) :
    landMean pop w land d kLand - mu
      = landMean pop w land d (fun i => kLand i - kSrc i)
        + ∑ s ∈ cells,
            (cellWeight pop w src land s d / landWeight pop w land d)
              * (cellMean pop w src land s d kSrc - mu) := by
  rw [mean_change_eq_within_add_composition pop w land d kSrc kLand mu hW,
    composition_eq_sum_shares pop w src land d cells kSrc mu hw hcover hW]

end ConditionalMeanAccounting
