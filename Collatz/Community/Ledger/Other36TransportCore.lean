import Mathlib

/- Other36 off-ray per-ray Shield transported table: abstract core.
Staged slice of lean-613c470554b2. The chart/price computation,
Shield intersections with CheapSix, transported premises, merge
closure and certified mass per ray are NOT established here. This
file proves the per-ray transport layer over a 36-ray table: if each
ray carries a Shield certificate and transport preserves the
certificate predicate, every transported ray is certified; certified
mass sums over rays; and open (uncertified) rays are exactly the
complement. Collatz is not proved; neither open step is discharged. -/

namespace CollatzConjecture.Other36TransportCore

/-- The other 36 off-ray rays as a finite index set. -/
def rays36 : Finset ℕ := Finset.range 36

theorem rays36_card : rays36.card = 36 := by
  simp [rays36]

/-- Transport preserves certification ray by ray. -/
theorem transport_preserves {Cert : ℕ → Prop}
    {transport : ℕ → ℕ}
    (hpres : ∀ r, Cert r → Cert (transport r))
    (hcert : ∀ r ∈ rays36, Cert r) :
    ∀ r ∈ rays36, Cert (transport r) :=
  fun r hr => hpres r (hcert r hr)

/-- Certified mass is additive over the ray table: total mass is the
sum of per-ray masses, and a uniform per-ray lower bound gives a
total lower bound of 36 times it. -/
theorem mass_lower {mass : ℕ → ℚ} {m : ℚ}
    (h : ∀ r ∈ rays36, m ≤ mass r) :
    36 * m ≤ ∑ r ∈ rays36, mass r := by
  have := Finset.sum_le_sum h
  simpa [rays36, Finset.sum_const, nsmul_eq_mul] using this

/-- Open rays are the uncertified complement; if all 36 are
certified the open set is empty. -/
theorem open_empty_of_all_certified {Cert : ℕ → Prop}
    [DecidablePred Cert]
    (hcert : ∀ r ∈ rays36, Cert r) :
    rays36.filter (fun r => ¬ Cert r) = ∅ := by
  apply Finset.filter_false_of_mem
  intro r hr
  exact not_not_intro (hcert r hr)

/-- Merge closure: union of two certified ray sets is certified. -/
theorem merge_certified {Cert : ℕ → Prop} {S T : Finset ℕ}
    (hS : ∀ r ∈ S, Cert r) (hT : ∀ r ∈ T, Cert r) :
    ∀ r ∈ S ∪ T, Cert r := by
  intro r hr
  rcases Finset.mem_union.mp hr with h | h
  · exact hS r h
  · exact hT r h

end CollatzConjecture.Other36TransportCore
