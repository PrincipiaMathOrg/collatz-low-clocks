import Mathlib.Tactic.Linarith

/-!
# A label set does not determine Paid

Abstract countermodel for part `lean-c971b73e50b3`.

Two finite books share the same label set `Fin 2`.  In book A every
partner loss is `0`, so the book is Paid (all partner losses
vanish).  In book B every partner loss is `1`, so the book is not
Paid.  Identical label set, opposite Paid predicates: the label
set alone does not determine Paid; partner-loss data is essential.

Abstract countermodel only: it instantiates no Collatz crossing,
ray, or price, and discharges neither `noDivergentOrbit` nor
`noNontrivialCycle`.
-/

namespace CollatzConjecture.LabelSetPaidCountermodel

/-- A book: a label type with a partner-loss function. -/
structure Book where
  loss : Fin 2 → ℚ

/-- Paid means every partner loss vanishes. -/
def Paid (b : Book) : Prop := ∀ i, b.loss i = 0

/-- Book A: zero partner losses. -/
def bookA : Book := ⟨fun _ => 0⟩

/-- Book B: unit partner losses. -/
def bookB : Book := ⟨fun _ => 1⟩

theorem paid_bookA : Paid bookA := fun _ => rfl

theorem not_paid_bookB : ¬ Paid bookB := by
  intro h
  have h0 := h 0
  norm_num [bookB] at h0

/-- Main countermodel: same label type `Fin 2` for both books,
opposite Paid predicates. -/
theorem label_set_not_determine_paid :
    Paid bookA ∧ ¬ Paid bookB :=
  ⟨paid_bookA, not_paid_bookB⟩

end CollatzConjecture.LabelSetPaidCountermodel
