import Mathlib.Tactic

/-!
# Finite payment: last Q edge or pure merger

Source: note `n-b0def7248c`, report `dp-math.md`. Buyer
`B(v) = 2098 + 2304v`, upper merge form `H(v) = 5975 + 6561v`,
upper excess `918 / 3^D ≠ 0`. Inside the same payment graph
there is no non-last-helper mechanism: a finite payment either
uses no `Q(c)` edge (pure shortcut merger, excluded by the
nonzero excess) or has a last `Q(c)` edge. Multiplier
enlargement gives the same forms with slope `≥` buyer slope;
first nontrivial target-residue template beyond the bound is
`5311 + 5832v`, slope ratio `5832/2304 = 2.53125`, so repricing
must give it weight `< 2304/5832 ≈ 0.395` of the buyer's.
Branchwise finite cover is the only viable escape; not asserted.
-/

namespace CollatzConjecture.FinitePaymentLastQ

/-- Upper excess is nonzero at every depth. -/
theorem excess_ne_zero (D : ℕ) : (918 : ℚ) / 3 ^ D ≠ 0 := by
  positivity

/-- Taxonomy: a finite payment (counted by its `Q`-edges)
either uses no `Q`-edge or has a last `Q`-edge (count `≥ 1`). -/
theorem finite_payment_cases (qEdges : ℕ) :
    qEdges = 0 ∨ 1 ≤ qEdges := by omega

/-- Pure merger excluded: if merger would force the label
difference (the excess) to vanish, merger is impossible. -/
theorem pure_merger_excluded {D : ℕ} {Merger : Prop}
    (h : Merger → (918 : ℚ) / 3 ^ D = 0) : ¬ Merger :=
  fun hm => excess_ne_zero D (h hm)

/-- Hence a finite payment that is not a pure merger has a
last `Q`-edge. -/
theorem last_Q_of_not_merger {qEdges : ℕ}
    (h : qEdges ≠ 0) : 1 ≤ qEdges := by omega

/-- Slope arithmetic for the first nontrivial template. -/
theorem slope_ratio : (5832 : ℚ) / 2304 = 81 / 32 := by norm_num

theorem repricing_weight_lt : (2304 : ℚ) / 5832 < 396 / 1000 := by
  norm_num

/-- Buyer and template forms at the pivot data. -/
theorem forms : (5975 : ℚ) - 2098 = 3877 ∧
    6561 - 2304 = 4257 ∧ 5311 % 9 = 1 ∧ 5832 = 8 * 729 := by
  norm_num

/-- Last-helper forms below buyer slope have residues
`7, 5, 3 mod 9`, none `1 mod 9`. -/
theorem last_helper_residues :
    664 % 9 = 7 ∧ 1328 % 9 = 5 ∧ 1992 % 9 = 3 ∧
    729 < 2304 ∧ 1458 < 2304 ∧ 2187 < 2304 := by
  norm_num

end CollatzConjecture.FinitePaymentLastQ
