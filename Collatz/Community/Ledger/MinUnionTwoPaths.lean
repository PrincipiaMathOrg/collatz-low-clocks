import Mathlib

/-!
# Minimum union of two paths over shared edge ids

Abstract core for lean-ca076f93522b (note n-0305429dbf).  Edge ids (helpers) live in a type
`α`; a path is the finite set of edge ids it uses.  `P` and `Q` are finite families of admissible
paths for two endpoints; choosing `p ∈ P`, `q ∈ Q` costs `(p ∪ q).card` (shared helpers are paid
once).

* `union_add_inter` : `|p ∪ q| + |p ∩ q| = |p| + |q|`;
* `lower_bound` : if all `P`-paths have `≥ a` edges and all `Q`-paths `≥ b`, every choice costs
  `≥ max a b`;
* `unionCost_eq_of_subset` : the bound is attained when one path contains the other;
* `exists_minimizer` : nonempty finite families have a minimizing pair;
* `countermodel_*` : on `Fin 7`, individually shortest paths have union cost `4` while the
  exact minimum union cost is `3`; so a joint certificate cannot in general be assembled from
  the two shortest paths separately.
-/

namespace CollatzConjecture.MinUnionTwoPaths

variable {α : Type*} [DecidableEq α]

theorem union_add_inter (p q : Finset α) : (p ∪ q).card + (p ∩ q).card = p.card + q.card :=
  Finset.card_union_add_card_inter p q

theorem lower_bound (P Q : Finset (Finset α)) (a b : ℕ)
    (hP : ∀ p ∈ P, a ≤ p.card) (hQ : ∀ q ∈ Q, b ≤ q.card) :
    ∀ p ∈ P, ∀ q ∈ Q, max a b ≤ (p ∪ q).card := by
  intro p hp q hq
  have h1 : p.card ≤ (p ∪ q).card := Finset.card_le_card Finset.subset_union_left
  have h2 : q.card ≤ (p ∪ q).card := Finset.card_le_card Finset.subset_union_right
  have := hP p hp
  have := hQ q hq
  omega

theorem unionCost_eq_of_subset {p q : Finset α} (h : p ⊆ q) : (p ∪ q).card = q.card := by
  rw [Finset.union_eq_right.mpr h]

theorem exists_minimizer (P Q : Finset (Finset α)) (hP : P.Nonempty) (hQ : Q.Nonempty) :
    ∃ p ∈ P, ∃ q ∈ Q, ∀ p' ∈ P, ∀ q' ∈ Q, (p ∪ q).card ≤ (p' ∪ q').card := by
  obtain ⟨x, hx, hmin⟩ :=
    Finset.exists_min_image (P ×ˢ Q) (fun x => (x.1 ∪ x.2).card) (hP.product hQ)
  rw [Finset.mem_product] at hx
  refine ⟨x.1, hx.1, x.2, hx.2, fun p' hp' q' hq' => ?_⟩
  exact hmin (p', q') (Finset.mem_product.mpr ⟨hp', hq'⟩)

/-! ### Countermodel: shortest paths are not enough -/

/-- Paths for the first endpoint. -/
def cmP : Finset (Finset (Fin 7)) := {{0, 1}, {2, 3, 4}}

/-- Paths for the second endpoint. -/
def cmQ : Finset (Finset (Fin 7)) := {{5, 6}, {2, 3, 4}}

/-- Both families have shortest length `2`. -/
theorem countermodel_shortest :
    (∀ p ∈ cmP, 2 ≤ p.card) ∧ (∃ p ∈ cmP, p.card = 2) ∧
    (∀ q ∈ cmQ, 2 ≤ q.card) ∧ (∃ q ∈ cmQ, q.card = 2) := by
  refine ⟨?_, ⟨{0, 1}, by simp [cmP], by decide⟩, ?_, ⟨{5, 6}, by simp [cmQ], by decide⟩⟩
  · intro p hp
    simp only [cmP, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  · intro q hq
    simp only [cmQ, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> decide

/-- Every pair of individually shortest paths costs `4`. -/
theorem countermodel_shortest_pair_cost :
    ∀ p ∈ cmP, ∀ q ∈ cmQ, p.card = 2 → q.card = 2 → (p ∪ q).card = 4 := by
  intro p hp q hq
  simp only [cmP, Finset.mem_insert, Finset.mem_singleton] at hp
  simp only [cmQ, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> decide

/-- The exact minimum union cost is `3`, attained by the longer coincident paths. -/
theorem countermodel_min_union :
    (∀ p ∈ cmP, ∀ q ∈ cmQ, 3 ≤ (p ∪ q).card) ∧
    (∃ p ∈ cmP, ∃ q ∈ cmQ, (p ∪ q).card = 3) := by
  refine ⟨?_, ⟨{2, 3, 4}, by simp [cmP], {2, 3, 4}, by simp [cmQ], by decide⟩⟩
  intro p hp q hq
  simp only [cmP, Finset.mem_insert, Finset.mem_singleton] at hp
  simp only [cmQ, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> decide

/-- Shortest paths chosen separately need not minimize the union cost, and the lower bound
`max a b = 2` is not tight. -/
theorem shortest_not_enough :
    ∃ p ∈ cmP, ∃ q ∈ cmQ, ∃ p' ∈ cmP, ∃ q' ∈ cmQ,
      p.card = 2 ∧ q.card = 2 ∧ (p' ∪ q').card < (p ∪ q).card := by
  decide

end CollatzConjecture.MinUnionTwoPaths
