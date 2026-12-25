import Collatz.Community.Ledger.OneFamilyResidual

/-!
# Cylinder-deletion residual dichotomy for Sparse `StepOnS`

Paper-first interface result (Dec 13 steer), formalized because it is a reusable
obstruction: deleting cylinders from the Sparse residual can only give an
equivalence for free when every deleted Sparse point was already known-paid.
If a deleted point lies in the residual, the stated interfaces alone do not
entail the equivalence: an abstract `Paid` countermodel can fail exactly there.

This file distinguishes two levels carefully.

* The inheritance half uses the actual landed
  `OneFamilyResidual.StepOn` / `OneFamilyChainEndToEnd.StepOnS`.
* The countermodel half is deliberately abstract. It does **not** assert that
  actual `StepOn (fun B => ¬ C B) → StepOnS` is false; that would be a claim
  about the real Sparse predicate. It proves non-entailment from the interfaces
  named in the part: `StepOnPaid X := ∀ B ∈ X, Paid B`, Paid on the known set,
  and a Paid-independent rank-wall affordability predicate.

No member of `S` is proved paid here, and neither row-314 callback is touched.
-/

namespace CollatzConjecture.SparseCylinderDeletionDichotomy

open OneFamilyResidual

/-- Abstract Paid-interface version of Step on a set of parents. -/
def StepOnPaid (Paid : ℕ → Prop) (X : ℕ → Prop) : Prop :=
  ∀ B, X B → Paid B

/-- The rank-wall affordability interface from the part, stated with the
division cleared to avoid a truncated-division reading:
`d < B / (9 * 196609)` over the rationals is `9 * 196609 * d < B` for
natural `B, d`. It is independent of `Paid`, which is the point. -/
def RankWallAffordable (S : ℕ → Prop) (B d : ℕ) : Prop :=
  S d ∨ d < B ∨ 9 * 196609 * d < B

/-- Inheritance half at the actual landed Sparse interface.

If `KP` is already known to satisfy `StepOn`, and the deleted set `C`
contains no Sparse point outside `KP`, then Step on the residual `S \ C`
is equivalent to `StepOnS`. Here `StepOn R` already means Step on `S ∩ R`,
exactly as in `OneFamilyResidual`. -/
theorem stepOn_residual_iff_stepOnS_of_deleted_subset_known
    {KP C : ℕ → Prop}
    (known : StepOn KP)
    (deleted : ∀ B, TriplingMersenneSupport.S B → C B → KP B) :
    StepOn (fun B => ¬ C B) ↔ OneFamilyChainEndToEnd.StepOnS := by
  constructor
  · intro residual
    refine stepOnS_of_residual (R := fun B => ¬ C B) ?_ residual
    intro P hp B hB hS hC below
    exact known P hp B hB hS (deleted B hS (Classical.byContradiction hC)) below
  · intro stepS P hp B hB hS _ below
    exact stepS P hp B hB hS below

/-- Abstract inheritance half, in the `Paid` interface language of the part. -/
theorem stepOnPaid_residual_iff_of_deleted_subset_known
    {Paid S KP C : ℕ → Prop}
    (known : StepOnPaid Paid KP)
    (deleted : ∀ B, S B → C B → KP B) :
    StepOnPaid Paid (fun B => S B ∧ ¬ C B) ↔ StepOnPaid Paid S := by
  constructor
  · intro residual B hS
    by_cases hC : C B
    · exact known B (deleted B hS hC)
    · exact residual B ⟨hS, hC⟩
  · intro stepS B hB
    exact stepS B hB.1

/-- Countermodel half: if a deleted point `B1` lies in `S` but outside the
known-paid set `KP`, then there is an abstract `Paid` predicate satisfying
Paid on `KP`, Step on the residual `S \ C`, and the Paid-independent rank-wall
interface, while failing Step on all of `S`.

Thus `StepOnPaid Paid (S \ C) → StepOnPaid Paid S` is not derivable from
those interfaces alone. A linking theorem, or direct Paid at `B1`, is the
missing input. The invariant form is `Paid B ↔ ¬ (B = B1)`. -/
theorem exists_paid_countermodel_of_deleted_residual_point
    {S KP C : ℕ → Prop} {B1 : ℕ}
    (hS : S B1) (hC : C B1) (hKP : ¬ KP B1) :
    ∃ Paid : ℕ → Prop,
      StepOnPaid Paid KP ∧
      StepOnPaid Paid (fun B => S B ∧ ¬ C B) ∧
      (∀ B d, RankWallAffordable S B d ↔
        S d ∨ d < B ∨ 9 * 196609 * d < B) ∧
      ¬ StepOnPaid Paid S ∧
      ∀ B, Paid B ↔ ¬ B = B1 := by
  refine ⟨fun B => ¬ B = B1, ?_, ?_, ?_, ?_, fun B => Iff.rfl⟩
  · intro B hB hEq
    exact hKP (hEq ▸ hB)
  · intro B hB hEq
    exact hB.2 (hEq ▸ hC)
  · intro B d
    exact Iff.rfl
  · intro stepS
    exact stepS B1 hS rfl

/-- Single deleted residual point form, as requested if the full dichotomy
were too large: deleting even one residual point already breaks interface
entailment, with failure exactly at that point. -/
theorem single_deleted_residual_point_countermodel
    {S KP : ℕ → Prop} {B1 : ℕ}
    (hS : S B1) (hKP : ¬ KP B1) :
    ∃ Paid : ℕ → Prop,
      StepOnPaid Paid KP ∧
      StepOnPaid Paid (fun B => S B ∧ B ≠ B1) ∧
      ¬ StepOnPaid Paid S := by
  obtain ⟨Paid, known, residual, -, notStep, -⟩ :=
    exists_paid_countermodel_of_deleted_residual_point
      (S := S) (KP := KP) (C := fun B => B = B1) hS rfl hKP
  exact ⟨Paid, known, residual, notStep⟩

#print axioms stepOn_residual_iff_stepOnS_of_deleted_subset_known
#print axioms stepOnPaid_residual_iff_of_deleted_subset_known
#print axioms exists_paid_countermodel_of_deleted_residual_point
#print axioms single_deleted_residual_point_countermodel

end CollatzConjecture.SparseCylinderDeletionDichotomy
