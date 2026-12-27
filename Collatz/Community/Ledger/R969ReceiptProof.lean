-- R=969 mod1024 forest bridge discharge (part lean-b13272598d5a;
-- payload n-5ae19bbac0, chunks n-b61902a33d, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone.
import Collatz.Community.Ledger.R969ForestData
import Collatz.Community.Ledger.Row314LocalizedFootprints

namespace CollatzConjecture.R969Receipts
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

structure ReceiptProof where
  form : R969Forest.Form
  floor : ∀ z, Floor LowDonors (form.1 + form.2 * z)

theorem hfloor_of_forms_eq {slice : List R969Forest.Form}
    {proofs : List ReceiptProof}
    (h : slice = proofs.map ReceiptProof.form) :
    ∀ f ∈ slice, ∀ z, Floor LowDonors (R969Forest.eval f z) := by
  intro f hf z
  rw [h] at hf
  obtain ⟨⟨g, hg⟩, -, rfl⟩ := List.mem_map.mp hf
  exact hg z

theorem mem_take_drop {l : List R969Forest.Form} {f : R969Forest.Form}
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
end CollatzConjecture.R969Receipts
