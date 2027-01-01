import Mathlib

/-!
Abstract row-absolute telescoping, defect-corrected centering, and tail split
(thinking-g consumer, part lean-f81e7de8cb09).

No census data, no row-stochastic assumption, and persistence is not established.
`Pb` may have death rows and `R` may have zero rows; only nonnegativity of the
laws is assumed where stated.
-/

namespace RowAbsTelescopingDefect

open Finset Matrix

variable {n : ℕ} {Pb R : Matrix (Fin n) (Fin n) ℝ}
variable {law : ℕ → Fin n → ℝ} {f g : Fin n → ℝ}

/-- One telescoping term `law_j · ((Pb - R) R^(m-1-j) f)`. -/
noncomputable def term (Pb R : Matrix (Fin n) (Fin n) ℝ)
    (law : ℕ → Fin n → ℝ) (f : Fin n → ℝ) (m j : ℕ) : ℝ :=
  ∑ s, law j s * ((Pb - R) *ᵥ (R ^ (m - 1 - j) *ᵥ f)) s

/-- Row-absolute bound `brow_m`. -/
noncomputable def brow (Pb R : Matrix (Fin n) (Fin n) ℝ)
    (law : ℕ → Fin n → ℝ) (f : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ range m, ∑ s, law j s * |((Pb - R) *ᵥ (R ^ (m - 1 - j) *ᵥ f)) s|

/-- Row-absolute term at law index `j` and propagator power `k`. -/
noncomputable def rowAbs (Pb R : Matrix (Fin n) (Fin n) ℝ)
    (law : ℕ → Fin n → ℝ) (f : Fin n → ℝ) (j k : ℕ) : ℝ :=
  ∑ s, law j s * |((Pb - R) *ᵥ (R ^ k *ᵥ f)) s|

theorem term_abs_le_rowAbs (hlaw : ∀ s, 0 ≤ law j s) :
    |term Pb R law f m j| ≤ rowAbs Pb R law f j (m - 1 - j) := by
  unfold term rowAbs
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro s _
  rw [abs_mul, abs_of_nonneg (hlaw s)]

/-- (1) Row-abs telescoping: both positive and negative parts of the sum of
telescoping terms are bounded by `brow_m`. -/
theorem max_posPart_negPart_sum_term_le_brow
    (hlaw : ∀ j s, 0 ≤ law j s) (m : ℕ) :
    max (posPart (∑ j ∈ range m, term Pb R law f m j))
        (negPart (∑ j ∈ range m, term Pb R law f m j))
      ≤ brow Pb R law f m := by
  have habs : |∑ j ∈ range m, term Pb R law f m j| ≤ brow Pb R law f m := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold brow
    apply Finset.sum_le_sum
    intro j _
    exact term_abs_le_rowAbs (hlaw j)
  apply max_le
  · refine (max_le (le_abs_self _) (abs_nonneg _)).trans habs
  · refine (max_le (neg_le_abs _) (abs_nonneg _)).trans habs

/-- (2) Defect-corrected centering.  The defect term `|c| * |law_j · (D 1)|`
is essential when `D 1 ≠ 0` (death / zero rows); no row-stochastic assumption
is made.  Entrywise absolute values are written out explicitly. -/
theorem abs_law_dot_sub_mulVec_le (hlaw : ∀ s, 0 ≤ law j s) (c : ℝ) :
    |∑ s, law j s * ((Pb - R) *ᵥ g) s|
      ≤ (∑ s, law j s * ∑ t, |(Pb - R) s t| * |g t - c|)
        + |c| * |∑ s, law j s * ((Pb - R) *ᵥ (fun _ => 1)) s| := by
  set D : Matrix (Fin n) (Fin n) ℝ := Pb - R with hD
  have hdecomp : ∀ s, (D *ᵥ g) s
      = (D *ᵥ (fun t => g t - c)) s + c * (D *ᵥ (fun _ => 1)) s := by
    intro s
    simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    have hcomm : (∑ t, D s t * c) = ∑ t, c * D s t := by
      apply Finset.sum_congr rfl
      intro t _
      ring
    rw [hcomm]
    simp only [mul_one]
    abel
  have hsum : (∑ s, law j s * (D *ᵥ g) s)
      = (∑ s, law j s * (D *ᵥ (fun t => g t - c)) s)
        + c * (∑ s, law j s * (D *ᵥ (fun _ => 1)) s) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [hdecomp s]
    ring
  rw [hsum]
  refine (abs_add_le _ _).trans ?_
  apply add_le_add _ (by rw [abs_mul])
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro s _
  rw [abs_mul, abs_of_nonneg (hlaw s)]
  apply mul_le_mul_of_nonneg_left _ (hlaw s)
  simp only [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro t _
  rw [abs_mul]

/-- (3a) Exact tail split of `brow_m` at the `j + k < 60` predicate, where
`k = m - 1 - j` is the propagator power in the `j`-th term. -/
theorem brow_eq_finite_add_tail (m : ℕ) :
    brow Pb R law f m
      = (∑ j ∈ (range m).filter (fun j => j + (m - 1 - j) < 60),
          rowAbs Pb R law f j (m - 1 - j))
        + ∑ j ∈ (range m).filter (fun j => ¬ j + (m - 1 - j) < 60),
          rowAbs Pb R law f j (m - 1 - j) := by
  unfold brow rowAbs
  rw [← Finset.sum_filter_add_sum_filter_not (range m)
    (fun j => j + (m - 1 - j) < 60)
    (fun j => ∑ s, law j s * |((Pb - R) *ᵥ (R ^ (m - 1 - j) *ᵥ f)) s|)]

/-- (3b) Finite check plus hypothesised tail bound gives the total bound. -/
theorem brow_le_of_finite_tail {F eps : ℝ} (m : ℕ)
    (hfin : (∑ j ∈ (range m).filter (fun j => j + (m - 1 - j) < 60),
        rowAbs Pb R law f j (m - 1 - j)) ≤ F)
    (htail : (∑ j ∈ (range m).filter (fun j => ¬ j + (m - 1 - j) < 60),
        rowAbs Pb R law f j (m - 1 - j)) ≤ eps) :
    brow Pb R law f m ≤ F + eps := by
  rw [brow_eq_finite_add_tail]
  exact add_le_add hfin htail

/-- (3c) Grid form of the tail split: over law indices `j < H` and propagator
powers `k < H`, split at `j + k < 60`.  This is the form a finite `H = 60`
check plus a hypothesised tail `eps` feeds. -/
theorem grid_eq_finite_add_tail (H : ℕ) :
    (∑ j ∈ range H, ∑ k ∈ range H, rowAbs Pb R law f j k)
      = (∑ j ∈ range H, ∑ k ∈ (range H).filter (fun k => j + k < 60),
          rowAbs Pb R law f j k)
        + ∑ j ∈ range H, ∑ k ∈ (range H).filter (fun k => ¬ j + k < 60),
          rowAbs Pb R law f j k := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact (Finset.sum_filter_add_sum_filter_not (range H)
    (fun k => j + k < 60) (fun k => rowAbs Pb R law f j k)).symm

theorem grid_le_of_finite_tail {F eps : ℝ} (H : ℕ)
    (hfin : (∑ j ∈ range H, ∑ k ∈ (range H).filter (fun k => j + k < 60),
        rowAbs Pb R law f j k) ≤ F)
    (htail : (∑ j ∈ range H, ∑ k ∈ (range H).filter (fun k => ¬ j + k < 60),
        rowAbs Pb R law f j k) ≤ eps) :
    (∑ j ∈ range H, ∑ k ∈ range H, rowAbs Pb R law f j k) ≤ F + eps := by
  rw [grid_eq_finite_add_tail]
  exact add_le_add hfin htail

end RowAbsTelescopingDefect
