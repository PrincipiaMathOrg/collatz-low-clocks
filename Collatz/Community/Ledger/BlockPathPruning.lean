import Mathlib.Tactic

/- Abstract graph core for part `lean-2413b51862f6`.
Block-path pruning to a selected vertex set preserves endpoint
connectivity exactly when a connecting path survives the pruning.
This file formalizes that graph statement with explicit hypotheses.
It does not instantiate the graph, selected set, or Shield callback
for Collatz; those identifications remain external. -/
namespace BlockPathPruning

variable {V : Type*} {Adj : V → V → Prop} {S T : Set V} {a b c : V}

/-- Edges surviving pruning to selected vertices `S`. -/
def PrunedEdge (Adj : V → V → Prop) (S : Set V) : V → V → Prop :=
  fun x y => x ∈ S ∧ y ∈ S ∧ Adj x y

/-- Connectivity after pruning to `S`. -/
def PathWithin (Adj : V → V → Prop) (S : Set V) (a b : V) : Prop :=
  Relation.ReflTransGen (PrunedEdge Adj S) a b

theorem pathWithin_refl (ha : a ∈ S) : PathWithin Adj S a a :=
  Relation.ReflTransGen.refl

theorem pathWithin_edge (ha : a ∈ S) (hb : b ∈ S) (h : Adj a b) :
    PathWithin Adj S a b :=
  Relation.ReflTransGen.single ⟨ha, hb, h⟩

theorem pathWithin_trans (h₁ : PathWithin Adj S a b)
    (h₂ : PathWithin Adj S b c) : PathWithin Adj S a c :=
  Relation.ReflTransGen.trans h₁ h₂

/-- A surviving path is in particular an original path. -/
theorem pathWithin_to_path (h : PathWithin Adj S a b) :
    Relation.ReflTransGen Adj a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hedge ih =>
      exact Relation.ReflTransGen.tail ih hedge.2.2

/-- The final endpoint of a nontrivial surviving path is selected;
with the start hypothesis this covers the reflexive case too. -/
theorem endpoint_mem (ha : a ∈ S) (h : PathWithin Adj S a b) :
    b ∈ S := by
  induction h with
  | refl => exact ha
  | tail _ hedge _ => exact hedge.2.1

/-- Enlarging the selected set cannot destroy surviving paths. -/
theorem pathWithin_mono (hST : S ⊆ T) (h : PathWithin Adj S a b) :
    PathWithin Adj T a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hedge ih =>
      exact Relation.ReflTransGen.tail ih
        ⟨hST hedge.1, hST hedge.2.1, hedge.2.2⟩

/-- Exactness at no pruning: selecting every vertex preserves
connectivity in both directions. -/
theorem pathWithin_univ_iff :
    PathWithin Adj Set.univ a b ↔ Relation.ReflTransGen Adj a b := by
  constructor
  · exact pathWithin_to_path
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hedge ih =>
        exact Relation.ReflTransGen.tail ih ⟨trivial, trivial, hedge⟩

/-- Preservation criterion: if every original edge has selected
endpoints, pruning to `S` preserves all connectivity. The
hypothesis is explicit and is not asserted for any Collatz graph. -/
theorem pathWithin_of_edges_selected
    (hsel : ∀ x y, Adj x y → x ∈ S ∧ y ∈ S)
    (h : Relation.ReflTransGen Adj a b) :
    PathWithin Adj S a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hedge ih =>
      exact Relation.ReflTransGen.tail ih
        ⟨(hsel _ _ hedge).1, (hsel _ _ hedge).2, hedge⟩

/-- Guard against overclaiming: pruning can destroy connectivity.
On two vertices with the complete relation, selecting only `0`
leaves no surviving path from `0` to `1`, although the original
edge exists. Hence a selected-path hypothesis is essential. -/
theorem pruning_can_destroy :
    (fun _ _ : Fin 2 => True) 0 1 ∧
    ¬ PathWithin (fun _ _ : Fin 2 => True) {0} 0 1 := by
  refine ⟨trivial, ?_⟩
  intro h
  have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) :=
    endpoint_mem (by simp) h
  simp at h1

#print axioms pathWithin_univ_iff
#print axioms pathWithin_of_edges_selected
#print axioms pruning_can_destroy

end BlockPathPruning
