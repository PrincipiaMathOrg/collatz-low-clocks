import Mathlib.Tactic

/- Abstract verifier core for part `lean-585e784a131a`.
Set-cover certificates and UNSAT witnesses, with checker
soundness and completeness. No Collatz covering instance,
minimal-block identification, or covering-number claim is made;
those remain external. -/
namespace SetCoverCertificate

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {U : Finset α} {family : ι → Finset α} {selected : Finset ι} {k : ℕ}

/-- Selected sets cover the universe `U`. -/
def Covers (U : Finset α) (family : ι → Finset α)
    (selected : Finset ι) : Prop :=
  U ⊆ selected.biUnion family

/-- Decidable cover checker: every universe element lies in at
least one selected set. -/
def checkCover (U : Finset α) (family : ι → Finset α)
    (selected : Finset ι) : Bool :=
  decide (U ⊆ selected.biUnion family)

theorem checkCover_iff :
    checkCover U family selected = true ↔ Covers U family selected := by
  simp [checkCover, Covers]

/-- Budgeted cover certificate: a cover using at most `k` sets. -/
def BudgetCover (U : Finset α) (family : ι → Finset α)
    (selected : Finset ι) (k : ℕ) : Prop :=
  selected.card ≤ k ∧ Covers U family selected

theorem budgetCover_of_check (hcard : selected.card ≤ k)
    (hcheck : checkCover U family selected = true) :
    BudgetCover U family selected k :=
  ⟨hcard, checkCover_iff.mp hcheck⟩

/-- UNSAT witness: a universe element in no family set at all. -/
def UnsatWitness (U : Finset α) (family : ι → Finset α) (x : α) : Prop :=
  x ∈ U ∧ ∀ i, x ∉ family i

/-- An UNSAT witness rules out every selected cover, any budget. -/
theorem unsat_no_cover {x : α} (hx : UnsatWitness U family x)
    (selected : Finset ι) : ¬ Covers U family selected := by
  intro hcover
  have hxmem : x ∈ selected.biUnion family := hcover hx.1
  rw [Finset.mem_biUnion] at hxmem
  obtain ⟨i, -, hi⟩ := hxmem
  exact hx.2 i hi

theorem unsat_no_budgetCover {x : α} (hx : UnsatWitness U family x)
    (selected : Finset ι) (k : ℕ) :
    ¬ BudgetCover U family selected k :=
  fun h => unsat_no_cover hx selected h.2

/-- Completeness of UNSAT witnesses: if even selecting every
index fails to cover, some universe element is in no set. -/
theorem exists_unsatWitness_of_not_cover_all [Fintype ι]
    (h : ¬ Covers U family Finset.univ) :
    ∃ x, UnsatWitness U family x := by
  unfold Covers at h
  rw [Finset.not_subset] at h
  obtain ⟨x, hxU, hxnot⟩ := h
  refine ⟨x, hxU, fun i hi => hxnot ?_⟩
  rw [Finset.mem_biUnion]
  exact ⟨i, Finset.mem_univ i, hi⟩

/-- Decision dichotomy for a finite family: either the full family
covers, or there is an UNSAT witness ruling out all covers. -/
theorem cover_all_or_unsat [Fintype ι] :
    Covers U family Finset.univ ∨ ∃ x, UnsatWitness U family x := by
  by_cases h : Covers U family Finset.univ
  · exact Or.inl h
  · exact Or.inr (exists_unsatWitness_of_not_cover_all h)

#print axioms checkCover_iff
#print axioms unsat_no_budgetCover
#print axioms cover_all_or_unsat

end SetCoverCertificate
