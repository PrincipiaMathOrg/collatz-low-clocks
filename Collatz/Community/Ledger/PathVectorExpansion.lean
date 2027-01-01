import Mathlib

namespace CollatzConjecture.PathVectorExpansion

variable {V C : Type*} {n : ℕ}

private theorem twice (v : Fin n → ZMod 2) : v + v = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero _

private theorem cancel_middle (a b c : Fin n → ZMod 2) :
    (a+b)+(b+c)=a+c := by
  calc
    _ = a + (b+b) + c := by abel
    _ = _ := by rw [twice, add_zero]

/-- Every finite equivalence-closure path expands into a list of priced
edges. Repetitions are allowed and cancel in characteristic two. -/
theorem expand {E : V → V → Prop} (F : V → Fin n → ZMod 2)
    (w : C → Fin n → ZMod 2) (ok : C → Prop)
    (edge : ∀ x y, E x y → ∃ l : List C,
      (∀ c ∈ l, ok c) ∧ (l.map w).sum = F x + F y)
    {x y : V} (path : Relation.EqvGen E x y) :
    ∃ l : List C, (∀ c ∈ l, ok c) ∧ (l.map w).sum = F x + F y := by
  induction path with
  | rel x y e => exact edge x y e
  | refl x =>
    exact ⟨[], by simp, by simpa using (twice (F x)).symm⟩
  | symm x y p ih =>
    obtain ⟨l, hl, hs⟩ := ih
    exact ⟨l, hl, hs.trans (add_comm _ _)⟩
  | trans x y z p q ih jh =>
    obtain ⟨l, hl, hs⟩ := ih
    obtain ⟨k, hk, ht⟩ := jh
    refine ⟨l ++ k, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with h | h
      · exact hl c h
      · exact hk c h
    · rw [List.map_append, List.sum_append, hs, ht, cancel_middle]

end CollatzConjecture.PathVectorExpansion
