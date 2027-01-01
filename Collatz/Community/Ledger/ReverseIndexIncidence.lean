import Mathlib.Tactic

/-! Reverse-index incidence equivalence, abstract suffix-evolution form.
Candidate incidence at depth `h` is defined as the depth-`h` label
lying in the preimage reverse index of the target under suffix
evolution; the equivalence and its one-step unfolding are proved.
Concrete Collatz suffix evolution / Q(B) incidence data are explicit
inputs, not proved here. -/

namespace ReverseIndexIncidenceW12

variable {Label : Type*} (evolve : Label → Label) (target : Label)

/-- Reverse index at depth `h`: labels whose `h`-fold suffix evolution
reaches the target. -/
def reverseIndex (h : ℕ) : Set Label :=
  {x | evolve^[h] x = target}

/-- Candidate incidence at depth `h`. -/
def incidence (h : ℕ) (x : Label) : Prop :=
  x ∈ reverseIndex evolve target h

theorem incidence_iff_mem_reverseIndex (h : ℕ) (x : Label) :
    incidence evolve target h x ↔ x ∈ reverseIndex evolve target h :=
  Iff.rfl

theorem incidence_iff_evolve_iterate (h : ℕ) (x : Label) :
    incidence evolve target h x ↔ evolve^[h] x = target :=
  Iff.rfl

theorem incidence_zero_iff (x : Label) :
    incidence evolve target 0 x ↔ x = target := by
  simp [incidence, reverseIndex]

theorem incidence_succ_iff (h : ℕ) (x : Label) :
    incidence evolve target (h + 1) x ↔
      incidence evolve target h (evolve x) := by
  simp [incidence, reverseIndex, Function.iterate_succ_apply]

theorem evolve_mem_of_incidence_succ {h : ℕ} {x : Label}
    (hx : incidence evolve target (h + 1) x) :
    evolve x ∈ reverseIndex evolve target h :=
  (incidence_succ_iff evolve target h x).mp hx

theorem incidence_succ_of_evolve_mem {h : ℕ} {x : Label}
    (hx : evolve x ∈ reverseIndex evolve target h) :
    incidence evolve target (h + 1) x :=
  (incidence_succ_iff evolve target h x).mpr hx

end ReverseIndexIncidenceW12

#print axioms ReverseIndexIncidenceW12.incidence_iff_mem_reverseIndex
#print axioms ReverseIndexIncidenceW12.incidence_succ_iff
