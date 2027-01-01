import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace CollatzConjecture.HeightOneFiniteEndpointUnion

/-- The union of exceptional parameter sets, all on the same parameter. -/
def exceptional {ι : Type*} (positive : ι → Finset ℕ) : List ι → Finset ℕ
  | [] => ∅
  | a :: as => positive a ∪ exceptional positive as

theorem member {ι : Type*} (positive : ι → Finset ℕ) (keys : List ι) (t : ℕ) :
    t ∈ exceptional positive keys ↔ ∃ i ∈ keys, t ∈ positive i := by
  induction keys with
  | nil => simp [exceptional]
  | cons a as ih =>
    constructor
    · intro h
      rcases Finset.mem_union.mp h with ha | hs
      · exact ⟨a, by simp, ha⟩
      · obtain ⟨i, hi, ht⟩ := ih.mp hs
        exact ⟨i, List.mem_cons_of_mem _ hi, ht⟩
    · rintro ⟨i, hi, ht⟩
      rcases List.mem_cons.mp hi with rfl | hs
      · exact Finset.mem_union_left _ ht
      · exact Finset.mem_union_right _ (ih.mpr ⟨i, hs, ht⟩)

theorem weighted_union {ι : Type*} (keys : List ι) (positive : ι → Finset ℕ)
    (w : ι → ℕ) (D K : ℕ)
    (local_bound : ∀ i ∈ keys, D * (positive i).card ≤ w i * K) :
    D * (exceptional positive keys).card ≤ (keys.map w).sum * K := by
  induction keys with
  | nil => simp [exceptional]
  | cons a as ih =>
    have hhead := local_bound a (by simp)
    have htail := ih (fun i hi => local_bound i (List.mem_cons_of_mem a hi))
    calc
      _ ≤ D * ((positive a).card + (exceptional positive as).card) :=
        Nat.mul_le_mul_left D (Finset.card_union_le ..)
      _ = D * (positive a).card + D * (exceptional positive as).card := Nat.mul_add _ _ _
      _ ≤ w a * K + (as.map w).sum * K := Nat.add_le_add hhead htail
      _ = _ := by simp [Nat.add_mul]

#print axioms member
#print axioms weighted_union
end CollatzConjecture.HeightOneFiniteEndpointUnion
