-- R=201 mod512 forest bridge discharge (part lean-2147063d1c54;
-- payload n-a8c386b81f, pool n-9cc7af5aae translated, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone.
import Collatz.Community.Ledger.R201ForestData
import Collatz.Community.Ledger.Row314LocalizedFootprints

namespace CollatzConjecture.R201Receipts
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

structure ReceiptProof where
  form : R201Forest.Form
  floor : ∀ z, Floor LowDonors (form.1 + form.2 * z)

theorem hfloor_of_forms_eq {slice : List R201Forest.Form}
    {proofs : List ReceiptProof}
    (h : slice = proofs.map ReceiptProof.form) :
    ∀ f ∈ slice, ∀ z, Floor LowDonors (R201Forest.eval f z) := by
  intro f hf z
  rw [h] at hf
  obtain ⟨⟨g, hg⟩, -, rfl⟩ := List.mem_map.mp hf
  exact hg z

theorem mem_take_drop {l : List R201Forest.Form} {f : R201Forest.Form}
    {a n i : Nat} (hi : i < l.length) (h : l[i] = f)
    (ha : a ≤ i) (hn : i < a + n) :
    f ∈ (l.drop a).take n := by
  apply List.mem_iff_getElem.mpr
  refine ⟨i - a, ?_, ?_⟩
  · simp only [List.length_take, List.length_drop]
    omega
  · simp only [List.getElem_take, List.getElem_drop, Nat.add_sub_cancel' ha]
    exact h

#print axioms hfloor_of_forms_eq
end CollatzConjecture.R201Receipts
