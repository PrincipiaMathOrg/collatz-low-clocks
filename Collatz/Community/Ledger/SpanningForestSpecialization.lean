import Mathlib

/-!
# Spanning-forest specialization preserves connectivity

Abstract core for lean-86a3e98654eb (note n-843d7812cb).  `Conn R` is undirected connectivity:
the reflexive-transitive closure of the symmetrized relation.  `ImageRel φ R` is the edge
relation obtained by relabelling the endpoints of every `R`-edge through a label map `φ`
(specialization / contraction of labels).

* `conn_image_spanning_iff` : if every `F`-edge is an `E`-edge and every `E`-edge is joined by
  an `F`-path (a spanning forest, or any spanning subgraph), then for every label map `φ`
  the specialized connectivities agree: `Conn (ImageRel φ F) ↔ Conn (ImageRel φ E)`;
* `conn_union_of_receipts` : extra edges whose endpoints are already `R`-connected (each with a
  connecting path, a BFS receipt) do not change connectivity;
* `conn_image_eq_of_constant` : if `φ` is constant along `F`-edges, specialized connectivity is
  label equality;
* `image_conn_not_imp_conn` : connectivity after specialization does not imply connectivity
  before it.

The identification of `E`, `F`, `φ` with the gate16 solver's graphs and labels is not part of
this file.
-/

namespace CollatzConjecture.SpanningForestSpecialization

open Relation

variable {α β : Type*}

/-- Undirected connectivity of a relation. -/
abbrev Conn (R : α → α → Prop) : α → α → Prop := ReflTransGen (fun x y => R x y ∨ R y x)

/-- Edges relabelled through `φ`. -/
abbrev ImageRel (φ : α → β) (R : α → α → Prop) : β → β → Prop :=
  fun a b => ∃ x y, R x y ∧ φ x = a ∧ φ y = b

theorem conn_refl (R : α → α → Prop) (x : α) : Conn R x x := ReflTransGen.refl

theorem conn_symm {R : α → α → Prop} {x y : α} (h : Conn R x y) : Conn R y x := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head hbc.symm ih

theorem conn_trans {R : α → α → Prop} {x y z : α} (h₁ : Conn R x y) (h₂ : Conn R y z) :
    Conn R x z := ReflTransGen.trans h₁ h₂

theorem conn_of_rel {R : α → α → Prop} {x y : α} (h : R x y) : Conn R x y :=
  ReflTransGen.single (Or.inl h)

theorem conn_mono {R S : α → α → Prop} (hRS : ∀ x y, R x y → S x y) {x y : α}
    (h : Conn R x y) : Conn S x y := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.tail ih (hbc.imp (hRS _ _) (hRS _ _))

/-- Connectivity is carried through any label map. -/
theorem conn_map (φ : α → β) {R : α → α → Prop} {x y : α} (h : Conn R x y) :
    Conn (ImageRel φ R) (φ x) (φ y) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih =>
    refine ReflTransGen.tail ih ?_
    rcases hbc with h' | h'
    · exact Or.inl ⟨_, _, h', rfl, rfl⟩
    · exact Or.inr ⟨_, _, h', rfl, rfl⟩

/-- Spanning subgraphs (in particular spanning forests) have the same specialized
connectivity for every label map. -/
theorem conn_image_spanning_iff {E F : α → α → Prop} (hFE : ∀ x y, F x y → E x y)
    (hspan : ∀ x y, E x y → Conn F x y) (φ : α → β) (a b : β) :
    Conn (ImageRel φ F) a b ↔ Conn (ImageRel φ E) a b := by
  constructor
  · exact conn_mono (fun c d ⟨x, y, hxy, hx, hy⟩ => ⟨x, y, hFE x y hxy, hx, hy⟩)
  · intro h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ hcd ih =>
      rcases hcd with ⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩
      · exact conn_trans ih (conn_map φ (hspan x y hxy))
      · exact conn_trans ih (conn_symm (conn_map φ (hspan x y hxy)))

/-- Unspecialized form (`φ = id` up to relabelling): spanning subgraphs have the same
connectivity. -/
theorem conn_spanning_iff {E F : α → α → Prop} (hFE : ∀ x y, F x y → E x y)
    (hspan : ∀ x y, E x y → Conn F x y) (x y : α) : Conn F x y ↔ Conn E x y := by
  constructor
  · exact conn_mono hFE
  · intro h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ hcd ih =>
      rcases hcd with h' | h'
      · exact conn_trans ih (hspan _ _ h')
      · exact conn_trans ih (conn_symm (hspan _ _ h'))

/-- BFS-receipt form: extra edges whose endpoints are already connected do not change
connectivity (edges inside a contracted component are neutral). -/
theorem conn_union_of_receipts {R X : α → α → Prop} (hrec : ∀ x y, X x y → Conn R x y)
    (x y : α) : Conn (fun a b => R a b ∨ X a b) x y ↔ Conn R x y := by
  constructor
  · intro h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ hcd ih =>
      rcases hcd with (h' | h') | (h' | h')
      · exact conn_trans ih (conn_of_rel h')
      · exact conn_trans ih (hrec _ _ h')
      · exact conn_trans ih (conn_symm (conn_of_rel h'))
      · exact conn_trans ih (conn_symm (hrec _ _ h'))
  · exact conn_mono (fun _ _ h => Or.inl h)

/-- If `φ` is constant along `F`-edges, specialized connectivity is label equality. -/
theorem conn_image_eq_of_constant {F : α → α → Prop} {φ : α → β}
    (hconst : ∀ x y, F x y → φ x = φ y) {a b : β} (h : Conn (ImageRel φ F) a b) : a = b := by
  induction h with
  | refl => rfl
  | tail _ hcd ih =>
    rcases hcd with ⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩
    · exact ih.trans (hconst x y hxy)
    · exact ih.trans (hconst x y hxy).symm

/-- The empty relation connects only equal points. -/
theorem eq_of_conn_bot {x y : α} (h : Conn (fun _ _ : α => False) x y) : x = y := by
  induction h with
  | refl => rfl
  | tail _ hcd _ => simp at hcd

/-- Specialized connectivity does not imply connectivity before specialization: with no edges
and a constant label map, `true` and `false` become connected only after specialization. -/
theorem image_conn_not_imp_conn :
    ¬ ∀ (F : Bool → Bool → Prop) (φ : Bool → Unit) (x y : Bool),
        Conn (ImageRel φ F) (φ x) (φ y) → Conn F x y := by
  intro h
  have := h (fun _ _ => False) (fun _ => ()) true false ReflTransGen.refl
  exact absurd (eq_of_conn_bot this) (by decide)

end CollatzConjecture.SpanningForestSpecialization
