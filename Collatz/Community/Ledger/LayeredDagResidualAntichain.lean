import Mathlib.Tactic

/-!
# Exact Shared Shortest-Word Support via Mandatory Layers and Residual Antichains

Reusable combinatorial theorem motivated by Principia note `n-aabce946e2`
(separate from unrestricted coverage and `RaySharedCut`).

Given a finite family of layered directed acyclic graphs, each with a start vertex
in layer `0`, a target vertex in layer `d`, and `d` layers of directed edges carrying
helper indices in a shared type `I`:

1. **Mandatory layer cuts (`F`)**: Let `F` be the union of helper indices occurring
   alone across some whole layer cut on some graph in the family (subsuming
   single-edge layers). Any stock `S : Finset I` realizing a path on every graph
   satisfies `F ⊆ S` (`LayeredFamily.forced_subset_of_enablesAll`).
2. **Residual label propagation and antichain pruning**: Starting with `{∅}` at the
   start vertex (and `∅` at every other vertex), propagate across each layer the
   subset-minimal incoming predecessor labels enlarged by the incoming edge's helper
   index whenever it lies outside `F`. Every vertex's label set is an antichain of
   residual helper sets disjoint from `F`, empty at unreachable vertices, and
   handling empty paths (`d = 0`) uniformly.
3. **Exact support characterization**: A stock `S` enables all graphs in the family
   if and only if `F ⊆ S` and every graph's target has a residual label `L ⊆ S \ F`
   (`LayeredFamily.enablesAll_iff`). Combining residual antichains across the family
   (ignoring graphs already enabled by `F`) yields the exact antichain of
   inclusion-minimal residual additions, characterizing both all inclusion-minimal
   and all minimum-cardinality enabling stocks (`LayeredFamily.minimal_enabling_iff`,
   `LayeredFamily.minimum_card_enabling_iff`).
4. **Shortest-path DAG bridge**: For a finite family of base helper-labeled graphs
   and their (optionally backward-pruned) BFS shortest-path layered DAGs, the same
   criterion certifies simultaneous maintenance of every exact shortest-path distance
   (`preservesAllDistances_iff`).
-/

namespace CollatzConjecture.LayeredDagResidualAntichain

universe u v w

/-! ## Section 1: Finite Antichains of Helper Sets -/

section Antichain

variable {I : Type v}

/-- A finite family of helper sets is an antichain when no member strictly contains another. -/
def IsAntichain (A : Finset (Finset I)) : Prop :=
  ∀ X ∈ A, ∀ Y ∈ A, X ⊆ Y → X = Y

/-- Keep only the subset-minimal members of a finite family of helper sets. -/
def minAntichain [DecidableEq I] (A : Finset (Finset I)) : Finset (Finset I) :=
  A.filter fun L => ∀ T ∈ A, T ⊆ L → T = L

theorem mem_minAntichain_iff [DecidableEq I] (A : Finset (Finset I)) (L : Finset I) :
    L ∈ minAntichain A ↔ L ∈ A ∧ ∀ T ∈ A, T ⊆ L → T = L := by
  simp [minAntichain]

theorem minAntichain_subset [DecidableEq I] (A : Finset (Finset I)) :
    minAntichain A ⊆ A :=
  Finset.filter_subset _ _

theorem isAntichain_minAntichain [DecidableEq I] (A : Finset (Finset I)) :
    IsAntichain (minAntichain A) := by
  intro X hX Y hY hXY
  exact (mem_minAntichain_iff A Y).mp hY |>.2 X (minAntichain_subset A hX) hXY

theorem isAntichain_empty : IsAntichain (∅ : Finset (Finset I)) := by
  intro X hX
  simp at hX

theorem isAntichain_singleton (L : Finset I) : IsAntichain ({L} : Finset (Finset I)) := by
  intro X hX Y hY _
  rw [Finset.mem_singleton.mp hX, Finset.mem_singleton.mp hY]

theorem minAntichain_eq_self_of_isAntichain [DecidableEq I] {A : Finset (Finset I)}
    (hA : IsAntichain A) : minAntichain A = A := by
  ext L
  rw [mem_minAntichain_iff]
  exact ⟨And.left, fun hL => ⟨hL, fun T hT hTL => hA T hT L hL hTL⟩⟩

theorem minAntichain_idempotent [DecidableEq I] (A : Finset (Finset I)) :
    minAntichain (minAntichain A) = minAntichain A :=
  minAntichain_eq_self_of_isAntichain (isAntichain_minAntichain A)

theorem minAntichain_empty [DecidableEq I] :
    minAntichain (∅ : Finset (Finset I)) = ∅ :=
  minAntichain_eq_self_of_isAntichain isAntichain_empty

theorem minAntichain_singleton [DecidableEq I] (L : Finset I) :
    minAntichain ({L} : Finset (Finset I)) = {L} :=
  minAntichain_eq_self_of_isAntichain (isAntichain_singleton L)

theorem eq_singleton_empty_of_isAntichain {A : Finset (Finset I)}
    (hA : IsAntichain A) (h0 : ∅ ∈ A) : A = {∅} := by
  ext X
  simp only [Finset.mem_singleton]
  constructor
  · intro hX
    exact (hA ∅ h0 X hX (Finset.empty_subset X)).symm
  · rintro rfl
    exact h0

/-- Pruning supersets preserves existence of a member contained in any given set `R`. -/
theorem exists_subset_minAntichain_iff [DecidableEq I] (A : Finset (Finset I)) (R : Finset I) :
    (∃ L ∈ minAntichain A, L ⊆ R) ↔ ∃ L ∈ A, L ⊆ R := by
  constructor
  · rintro ⟨L, hL, hLR⟩
    exact ⟨L, minAntichain_subset A hL, hLR⟩
  · rintro ⟨L, hL, hLR⟩
    let B := A.filter fun T => T ⊆ R
    have hBne : B.Nonempty := ⟨L, Finset.mem_filter.mpr ⟨hL, hLR⟩⟩
    obtain ⟨L₀, hL₀B, hmin⟩ := Finset.exists_min_image B Finset.card hBne
    obtain ⟨hL₀A, hL₀R⟩ := Finset.mem_filter.mp hL₀B
    refine ⟨L₀, (mem_minAntichain_iff A L₀).mpr ⟨hL₀A, ?_⟩, hL₀R⟩
    intro T hTA hTL₀
    have hTB : T ∈ B := Finset.mem_filter.mpr ⟨hTA, hTL₀.trans hL₀R⟩
    exact Finset.eq_of_subset_of_card_le hTL₀ (hmin T hTB)

/-- Pairwise union followed by antichain pruning. -/
def combineAntichains [DecidableEq I] (A B : Finset (Finset I)) : Finset (Finset I) :=
  minAntichain (A.biUnion fun X => B.image fun Y => X ∪ Y)

theorem isAntichain_combineAntichains [DecidableEq I] (A B : Finset (Finset I)) :
    IsAntichain (combineAntichains A B) :=
  isAntichain_minAntichain _

theorem combineAntichains_mem_union [DecidableEq I] {A B : Finset (Finset I)} {Z : Finset I}
    (hZ : Z ∈ combineAntichains A B) :
    ∃ X ∈ A, ∃ Y ∈ B, Z = X ∪ Y := by
  have hmem := minAntichain_subset _ hZ
  rw [Finset.mem_biUnion] at hmem
  obtain ⟨X, hX, hmem'⟩ := hmem
  rw [Finset.mem_image] at hmem'
  obtain ⟨Y, hY, rfl⟩ := hmem'
  exact ⟨X, hX, Y, hY, rfl⟩

theorem combineAntichains_disjoint [DecidableEq I] {A B : Finset (Finset I)} {F : Finset I}
    (hA : ∀ X ∈ A, Disjoint X F) (hB : ∀ Y ∈ B, Disjoint Y F) :
    ∀ Z ∈ combineAntichains A B, Disjoint Z F := by
  intro Z hZ
  obtain ⟨X, hX, Y, hY, rfl⟩ := combineAntichains_mem_union hZ
  exact Finset.disjoint_union_left.mpr ⟨hA X hX, hB Y hY⟩

theorem exists_subset_combineAntichains_iff [DecidableEq I]
    (A B : Finset (Finset I)) (R : Finset I) :
    (∃ Z ∈ combineAntichains A B, Z ⊆ R) ↔
      (∃ X ∈ A, X ⊆ R) ∧ (∃ Y ∈ B, Y ⊆ R) := by
  rw [combineAntichains, exists_subset_minAntichain_iff]
  constructor
  · rintro ⟨Z, hZ, hZR⟩
    rw [Finset.mem_biUnion] at hZ
    obtain ⟨X, hX, hZ'⟩ := hZ
    rw [Finset.mem_image] at hZ'
    obtain ⟨Y, hY, rfl⟩ := hZ'
    rw [Finset.union_subset_iff] at hZR
    exact ⟨⟨X, hX, hZR.1⟩, ⟨Y, hY, hZR.2⟩⟩
  · rintro ⟨⟨X, hX, hXR⟩, ⟨Y, hY, hYR⟩⟩
    refine ⟨X ∪ Y, ?_, Finset.union_subset hXR hYR⟩
    rw [Finset.mem_biUnion]
    exact ⟨X, hX, Finset.mem_image.mpr ⟨Y, hY, rfl⟩⟩

theorem combineAntichains_singleton_empty_right [DecidableEq I] {A : Finset (Finset I)}
    (hA : IsAntichain A) :
    combineAntichains A {∅} = A := by
  have hraw : (A.biUnion fun X => ({∅} : Finset (Finset I)).image fun Y => X ∪ Y) = A := by
    ext Z
    simp
  rw [combineAntichains, hraw, minAntichain_eq_self_of_isAntichain hA]

/-- Fold `combineAntichains` across a list of antichains starting from `{∅}`. -/
def combineAll [DecidableEq I] (As : List (Finset (Finset I))) : Finset (Finset I) :=
  As.foldl combineAntichains {∅}

theorem isAntichain_foldl_combine [DecidableEq I] (As : List (Finset (Finset I)))
    (acc : Finset (Finset I)) (hacc : IsAntichain acc) :
    IsAntichain (As.foldl combineAntichains acc) := by
  induction As generalizing acc with
  | nil => exact hacc
  | cons A rest ih =>
    exact ih (combineAntichains acc A) (isAntichain_combineAntichains acc A)

theorem isAntichain_combineAll [DecidableEq I] (As : List (Finset (Finset I))) :
    IsAntichain (combineAll As) :=
  isAntichain_foldl_combine As {∅} (isAntichain_singleton ∅)

theorem foldl_combine_disjoint [DecidableEq I] (As : List (Finset (Finset I)))
    (acc : Finset (Finset I)) (F : Finset I)
    (hacc : ∀ X ∈ acc, Disjoint X F)
    (hAs : ∀ A ∈ As, ∀ X ∈ A, Disjoint X F) :
    ∀ Z ∈ As.foldl combineAntichains acc, Disjoint Z F := by
  induction As generalizing acc with
  | nil => exact hacc
  | cons A rest ih =>
    apply ih
    · exact combineAntichains_disjoint hacc (hAs A List.mem_cons_self)
    · intro B hB
      exact hAs B (List.mem_cons_of_mem A hB)

theorem combineAll_disjoint [DecidableEq I] (As : List (Finset (Finset I))) (F : Finset I)
    (hAs : ∀ A ∈ As, ∀ X ∈ A, Disjoint X F) :
    ∀ Z ∈ combineAll As, Disjoint Z F := by
  apply foldl_combine_disjoint As {∅} F _ hAs
  intro X hX
  rw [Finset.mem_singleton.mp hX]
  exact Finset.disjoint_empty_left F

theorem exists_subset_foldl_combine_iff [DecidableEq I] (As : List (Finset (Finset I)))
    (acc : Finset (Finset I)) (R : Finset I) :
    (∃ Z ∈ As.foldl combineAntichains acc, Z ⊆ R) ↔
      (∃ X ∈ acc, X ⊆ R) ∧ ∀ A ∈ As, ∃ X ∈ A, X ⊆ R := by
  induction As generalizing acc with
  | nil => simp
  | cons A rest ih =>
    simp only [List.foldl_cons, ih, exists_subset_combineAntichains_iff, List.mem_cons,
      forall_eq_or_imp]
    tauto

theorem exists_subset_combineAll_iff [DecidableEq I] (As : List (Finset (Finset I)))
    (R : Finset I) :
    (∃ Z ∈ combineAll As, Z ⊆ R) ↔ ∀ A ∈ As, ∃ X ∈ A, X ⊆ R := by
  rw [combineAll, exists_subset_foldl_combine_iff]
  simp

theorem foldl_combine_filter_not_empty_mem [DecidableEq I] (As : List (Finset (Finset I)))
    (acc : Finset (Finset I)) (hacc : IsAntichain acc)
    (hAs : ∀ A ∈ As, IsAntichain A) :
    (As.filter fun A => decide (∅ ∉ A)).foldl combineAntichains acc =
      As.foldl combineAntichains acc := by
  induction As generalizing acc with
  | nil => rfl
  | cons A rest ih =>
    have hA : IsAntichain A := hAs A List.mem_cons_self
    have hrest : ∀ B ∈ rest, IsAntichain B := fun B hB => hAs B (List.mem_cons_of_mem A hB)
    by_cases h0 : ∅ ∈ A
    · have hAeq : A = {∅} := eq_singleton_empty_of_isAntichain hA h0
      simp only [List.filter_cons, h0, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.foldl_cons]
      rw [hAeq, combineAntichains_singleton_empty_right hacc]
      exact ih acc hacc hrest
    · simp only [List.filter_cons, h0, not_false_eq_true, decide_true, ↓reduceIte, List.foldl_cons]
      exact ih (combineAntichains acc A) (isAntichain_combineAntichains acc A) hrest

/-- Dropping antichains that already contain `∅` does not change `combineAll`. -/
theorem combineAll_filter_not_empty_mem [DecidableEq I] (As : List (Finset (Finset I)))
    (hAs : ∀ A ∈ As, IsAntichain A) :
    combineAll (As.filter fun A => decide (∅ ∉ A)) = combineAll As :=
  foldl_combine_filter_not_empty_mem As {∅} (isAntichain_singleton ∅) hAs

end Antichain

/-! ## Section 2: Layered Directed Acyclic Graphs and Mandatory Layer Cuts -/

/-- A directed edge from `src` to `dst` carrying a helper index `helper : I`. -/
structure Edge (I : Type v) (V : Type w) where
  src : V
  helper : I
  dst : V
  deriving DecidableEq

/-- A layered DAG with start vertex in layer `0`, target vertex in layer `layers.length`,
and `layers[k]` holding the directed edges from layer `k` to layer `k + 1`. -/
structure LayeredDag (I : Type v) (V : Type w) where
  start : V
  target : V
  layers : List (List (Edge I V))

section SingleDag

variable {I : Type v} {V : Type w}

/-- The finite set of helper indices used along an edge sequence. -/
def pathHelpers [DecidableEq I] (p : List (Edge I V)) : Finset I :=
  (p.map Edge.helper).toFinset

theorem mem_pathHelpers_iff [DecidableEq I] (p : List (Edge I V)) (h : I) :
    h ∈ pathHelpers p ↔ ∃ e ∈ p, e.helper = h := by
  simp [pathHelpers]

theorem pathHelpers_subset_iff [DecidableEq I] (p : List (Edge I V)) (S : Finset I) :
    pathHelpers p ⊆ S ↔ ∀ e ∈ p, e.helper ∈ S := by
  simp [pathHelpers, Finset.subset_iff]

@[simp]
theorem pathHelpers_nil [DecidableEq I] : pathHelpers ([] : List (Edge I V)) = ∅ := by
  simp [pathHelpers]

@[simp]
theorem pathHelpers_cons [DecidableEq I] (e : Edge I V) (es : List (Edge I V)) :
    pathHelpers (e :: es) = insert e.helper (pathHelpers es) := by
  simp [pathHelpers]

/-- A valid layered walk starting at `u`, ending at `v`, taking one edge from each layer in order. -/
def ValidWalk : List (List (Edge I V)) → V → V → List (Edge I V) → Prop
  | [], u, v, [] => u = v
  | layer :: rest, u, v, e :: es =>
      e ∈ layer ∧ e.src = u ∧ ValidWalk rest e.dst v es
  | _, _, _, _ => False

theorem validWalk_length {layers : List (List (Edge I V))} {u v : V} {p : List (Edge I V)}
    (hp : ValidWalk layers u v p) : p.length = layers.length := by
  induction layers generalizing u p with
  | nil =>
    cases p with
    | nil => rfl
    | cons _ _ => exact False.elim hp
  | cons layer rest ih =>
    cases p with
    | nil => exact False.elim hp
    | cons e es =>
      simp only [List.length_cons, ih hp.2.2]

theorem exists_edge_mem_layer_of_validWalk {layers : List (List (Edge I V))} {u v : V}
    {p : List (Edge I V)} (hp : ValidWalk layers u v p) {layer : List (Edge I V)}
    (hlayer : layer ∈ layers) :
    ∃ e ∈ p, e ∈ layer := by
  induction layers generalizing u p with
  | nil => simp at hlayer
  | cons l rest ih =>
    cases p with
    | nil => exact False.elim hp
    | cons e es =>
      rcases List.mem_cons.mp hlayer with rfl | hmem
      · exact ⟨e, List.mem_cons_self, hp.1⟩
      · obtain ⟨e', he'p, he'l⟩ := ih hp.2.2 hmem
        exact ⟨e', List.mem_cons_of_mem e he'p, he'l⟩

/-- Existence of a valid layered walk from `u` to `v` using only helper indices in `S`. -/
def WalkInStock (layers : List (List (Edge I V))) (S : Finset I) (u v : V) : Prop :=
  ∃ p, ValidWalk layers u v p ∧ ∀ e ∈ p, e.helper ∈ S

/-- A valid path in `g` runs from `g.start` (layer `0`) to `g.target` (layer `g.layers.length`). -/
def LayeredDag.ValidPath (g : LayeredDag I V) (p : List (Edge I V)) : Prop :=
  ValidWalk g.layers g.start g.target p

/-- A stock `S : Finset I` enables `g` when some valid path in `g` uses only helpers in `S`. -/
def LayeredDag.Enabled (g : LayeredDag I V) (S : Finset I) : Prop :=
  WalkInStock g.layers S g.start g.target

theorem LayeredDag.enabled_iff_pathHelpers [DecidableEq I] (g : LayeredDag I V) (S : Finset I) :
    g.Enabled S ↔ ∃ p, g.ValidPath p ∧ pathHelpers p ⊆ S := by
  unfold LayeredDag.Enabled WalkInStock LayeredDag.ValidPath
  constructor
  · rintro ⟨p, hp, hS⟩
    exact ⟨p, hp, (pathHelpers_subset_iff p S).mpr hS⟩
  · rintro ⟨p, hp, hS⟩
    exact ⟨p, hp, (pathHelpers_subset_iff p S).mp hS⟩

theorem LayeredDag.enabled_mono {g : LayeredDag I V} {S T : Finset I}
    (hST : S ⊆ T) (hS : g.Enabled S) : g.Enabled T := by
  obtain ⟨p, hp, hmem⟩ := hS
  exact ⟨p, hp, fun e he => hST (hmem e he)⟩

/-- Empty-path behavior (`d = 0`): enabled iff `start = target`, regardless of `S`. -/
theorem LayeredDag.enabled_empty_layers_iff (g : LayeredDag I V) (h0 : g.layers = [])
    (S : Finset I) : g.Enabled S ↔ g.start = g.target := by
  unfold LayeredDag.Enabled WalkInStock
  rw [h0]
  constructor
  · rintro ⟨p, hp, _⟩
    cases p with
    | nil => exact hp
    | cons _ _ => exact False.elim hp
  · intro heq
    exact ⟨[], heq, by simp⟩

/-- Helper indices appearing in a layer cut. -/
def layerHelpers [DecidableEq I] (layer : List (Edge I V)) : Finset I :=
  (layer.map Edge.helper).toFinset

theorem mem_layerHelpers_iff [DecidableEq I] (layer : List (Edge I V)) (h : I) :
    h ∈ layerHelpers layer ↔ ∃ e ∈ layer, e.helper = h := by
  simp [layerHelpers]

/-- The helper index forced by a single layer cut, if one index occurs alone across the whole layer. -/
def layerCutForced [DecidableEq I] (layer : List (Edge I V)) : Finset I :=
  if (layerHelpers layer).card = 1 then layerHelpers layer else ∅

theorem mem_layerCutForced_iff [DecidableEq I] (layer : List (Edge I V)) (h : I) :
    h ∈ layerCutForced layer ↔ layerHelpers layer = {h} := by
  unfold layerCutForced
  split_ifs with hcard
  · constructor
    · intro hh
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
      rw [ha] at hh ⊢
      rw [Finset.mem_singleton.mp hh]
    · intro hEq
      rw [hEq]
      exact Finset.mem_singleton_self h
  · constructor
    · intro hh
      simp at hh
    · intro hEq
      exfalso
      apply hcard
      rw [hEq]
      exact Finset.card_singleton h

theorem mem_layerCutForced_iff_forall [DecidableEq I] (layer : List (Edge I V)) (h : I) :
    h ∈ layerCutForced layer ↔ layer ≠ [] ∧ ∀ e ∈ layer, e.helper = h := by
  rw [mem_layerCutForced_iff]
  constructor
  · intro hEq
    have hmem : h ∈ layerHelpers layer := by
      rw [hEq]
      exact Finset.mem_singleton_self h
    obtain ⟨e₀, he₀, _⟩ := (mem_layerHelpers_iff layer h).mp hmem
    refine ⟨?_, ?_⟩
    · intro hnil
      simp [hnil] at he₀
    · intro e he
      have : e.helper ∈ layerHelpers layer :=
        (mem_layerHelpers_iff layer e.helper).mpr ⟨e, he, rfl⟩
      rw [hEq] at this
      exact Finset.mem_singleton.mp this
  · rintro ⟨hne, hall⟩
    ext x
    simp only [mem_layerHelpers_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact hall e he
    · rintro rfl
      cases layer with
      | nil => exact False.elim (hne rfl)
      | cons e es => exact ⟨e, List.mem_cons_self, hall e List.mem_cons_self⟩

/-- In particular, a single-edge layer cut `[e]` forces `{e.helper}`. -/
theorem layerCutForced_singleton [DecidableEq I] (e : Edge I V) :
    layerCutForced [e] = {e.helper} := by
  ext h
  rw [mem_layerCutForced_iff_forall]
  simp [eq_comm]

/-- Union of all mandatory layer-cut indices of a single layered DAG. -/
def dagForced [DecidableEq I] (g : LayeredDag I V) : Finset I :=
  g.layers.foldr (fun layer acc => layerCutForced layer ∪ acc) ∅

theorem mem_foldr_layerCutForced_iff [DecidableEq I] (layers : List (List (Edge I V))) (h : I) :
    h ∈ layers.foldr (fun layer acc => layerCutForced layer ∪ acc) ∅ ↔
      ∃ layer ∈ layers, h ∈ layerCutForced layer := by
  induction layers with
  | nil => simp
  | cons l rest ih =>
    simp [ih]

theorem mem_dagForced_iff [DecidableEq I] (g : LayeredDag I V) (h : I) :
    h ∈ dagForced g ↔ ∃ layer ∈ g.layers, h ∈ layerCutForced layer :=
  mem_foldr_layerCutForced_iff g.layers h

theorem singleEdge_mem_dagForced [DecidableEq I] {g : LayeredDag I V} {e : Edge I V}
    (hlayer : [e] ∈ g.layers) : e.helper ∈ dagForced g := by
  rw [mem_dagForced_iff]
  exact ⟨[e], hlayer, by rw [layerCutForced_singleton]; exact Finset.mem_singleton_self _⟩

/-- Any stock enabling a layered DAG must contain all of its mandatory layer-cut indices. -/
theorem dagForced_subset_of_enabled [DecidableEq I] {g : LayeredDag I V} {S : Finset I}
    (hEn : g.Enabled S) : dagForced g ⊆ S := by
  obtain ⟨p, hp, hS⟩ := hEn
  intro h hh
  obtain ⟨layer, hlayer, hforced⟩ := (mem_dagForced_iff g h).mp hh
  obtain ⟨_, hall⟩ := (mem_layerCutForced_iff_forall layer h).mp hforced
  obtain ⟨e, hep, hel⟩ := exists_edge_mem_layer_of_validWalk hp hlayer
  rw [← hall e hel]
  exact hS e hep

/-! ## Section 3: Residual Label Propagation and Antichain Invariants -/

/-- Initial residual label map at layer `0`: `{∅}` at `start` and `∅` at every other vertex. -/
def initLabels [DecidableEq V] (start : V) (v : V) : Finset (Finset I) :=
  if v = start then {∅} else ∅

/-- Raw incoming residual labels at vertex `v` across one layer, adjoining incoming helper
indices outside `F`. -/
def rawNextLabels [DecidableEq I] [DecidableEq V] (F : Finset I)
    (layer : List (Edge I V)) (lbl : V → Finset (Finset I)) (v : V) : Finset (Finset I) :=
  ((layer.filter fun e => decide (e.dst = v)).toFinset).biUnion fun e =>
    (lbl e.src).image fun L => if e.helper ∈ F then L else insert e.helper L

/-- One-layer residual propagation: retain the subset-minimal incoming residual labels. -/
def stepLabels [DecidableEq I] [DecidableEq V] (F : Finset I)
    (layer : List (Edge I V)) (lbl : V → Finset (Finset I)) (v : V) : Finset (Finset I) :=
  minAntichain (rawNextLabels F layer lbl v)

/-- Forward residual label propagation across a list of layers. -/
def propagateLabels [DecidableEq I] [DecidableEq V] (F : Finset I) :
    List (List (Edge I V)) → (V → Finset (Finset I)) → (V → Finset (Finset I))
  | [], lbl => lbl
  | layer :: rest, lbl => propagateLabels F rest (stepLabels F layer lbl)

/-- Residual antichain at `g.target` relative to a forced set `F : Finset I`. -/
def LayeredDag.targetLabels [DecidableEq I] [DecidableEq V]
    (g : LayeredDag I V) (F : Finset I) : Finset (Finset I) :=
  propagateLabels F g.layers (initLabels g.start) g.target

theorem isAntichain_initLabels [DecidableEq V] (start v : V) :
    IsAntichain (initLabels (I := I) start v) := by
  unfold initLabels
  split_ifs
  · exact isAntichain_singleton ∅
  · exact isAntichain_empty

theorem isAntichain_stepLabels [DecidableEq I] [DecidableEq V] (F : Finset I)
    (layer : List (Edge I V)) (lbl : V → Finset (Finset I)) (v : V) :
    IsAntichain (stepLabels F layer lbl v) :=
  isAntichain_minAntichain _

theorem isAntichain_propagateLabels [DecidableEq I] [DecidableEq V] (F : Finset I)
    (layers : List (List (Edge I V))) (lbl : V → Finset (Finset I))
    (hlbl : ∀ u, IsAntichain (lbl u)) (v : V) :
    IsAntichain (propagateLabels F layers lbl v) := by
  induction layers generalizing lbl with
  | nil => exact hlbl v
  | cons layer rest ih =>
    exact ih (stepLabels F layer lbl) (fun u => isAntichain_stepLabels F layer lbl u)

theorem LayeredDag.targetLabels_isAntichain [DecidableEq I] [DecidableEq V]
    (g : LayeredDag I V) (F : Finset I) :
    IsAntichain (g.targetLabels F) :=
  isAntichain_propagateLabels F g.layers (initLabels g.start) (isAntichain_initLabels g.start)
    g.target

theorem mem_rawNextLabels_iff [DecidableEq I] [DecidableEq V] (F : Finset I)
    (layer : List (Edge I V)) (lbl : V → Finset (Finset I)) (v : V) (L' : Finset I) :
    L' ∈ rawNextLabels F layer lbl v ↔
      ∃ e ∈ layer, e.dst = v ∧ ∃ L ∈ lbl e.src,
        L' = if e.helper ∈ F then L else insert e.helper L := by
  unfold rawNextLabels
  simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
    Finset.mem_image]
  constructor
  · rintro ⟨e, ⟨hel, hdst⟩, L, hL, rfl⟩
    exact ⟨e, hel, hdst, L, hL, rfl⟩
  · rintro ⟨e, hel, hdst, L, hL, rfl⟩
    exact ⟨e, ⟨hel, hdst⟩, L, hL, rfl⟩

private theorem add_helper_subset_iff [DecidableEq I] (F L R : Finset I) (h : I) :
    (if h ∈ F then L else insert h L) ⊆ R ↔ h ∈ F ∪ R ∧ L ⊆ R := by
  by_cases hF : h ∈ F
  · simp [hF]
  · simp [hF, Finset.insert_subset_iff]

theorem exists_subset_stepLabels_iff [DecidableEq I] [DecidableEq V] (F : Finset I)
    (layer : List (Edge I V)) (lbl : V → Finset (Finset I)) (v : V) (R : Finset I) :
    (∃ L' ∈ stepLabels F layer lbl v, L' ⊆ R) ↔
      ∃ e ∈ layer, e.dst = v ∧ e.helper ∈ F ∪ R ∧ ∃ L ∈ lbl e.src, L ⊆ R := by
  rw [stepLabels, exists_subset_minAntichain_iff]
  constructor
  · rintro ⟨L', hL', hL'R⟩
    obtain ⟨e, hel, hdst, L, hL, rfl⟩ := (mem_rawNextLabels_iff F layer lbl v L').mp hL'
    obtain ⟨hh, hLR⟩ := (add_helper_subset_iff F L R e.helper).mp hL'R
    exact ⟨e, hel, hdst, hh, L, hL, hLR⟩
  · rintro ⟨e, hel, hdst, hh, L, hL, hLR⟩
    refine ⟨if e.helper ∈ F then L else insert e.helper L, ?_, ?_⟩
    · exact (mem_rawNextLabels_iff F layer lbl v _).mpr ⟨e, hel, hdst, L, hL, rfl⟩
    · exact (add_helper_subset_iff F L R e.helper).mpr ⟨hh, hLR⟩

/-- Main forward invariant: a propagated residual label at `v` is contained in `R` iff some
predecessor `u` already has a label `⊆ R` and reaches `v` using only helpers in `F ∪ R`. -/
theorem exists_subset_propagateLabels_iff [DecidableEq I] [DecidableEq V] (F : Finset I)
    (layers : List (List (Edge I V))) (lbl : V → Finset (Finset I)) (v : V) (R : Finset I) :
    (∃ L ∈ propagateLabels F layers lbl v, L ⊆ R) ↔
      ∃ u : V, (∃ L₀ ∈ lbl u, L₀ ⊆ R) ∧ WalkInStock layers (F ∪ R) u v := by
  induction layers generalizing lbl with
  | nil =>
    simp only [propagateLabels, WalkInStock]
    constructor
    · rintro ⟨L, hL, hLR⟩
      exact ⟨v, ⟨L, hL, hLR⟩, [], rfl, by simp⟩
    · rintro ⟨u, ⟨L₀, hL₀, hL₀R⟩, p, hp, _⟩
      cases p with
      | nil =>
        have huv : u = v := hp
        subst huv
        exact ⟨L₀, hL₀, hL₀R⟩
      | cons _ _ => exact False.elim hp
  | cons layer rest ih =>
    simp only [propagateLabels]
    rw [ih (stepLabels F layer lbl)]
    constructor
    · rintro ⟨w, hw, p, hp, hpS⟩
      obtain ⟨e, hel, hdst, hh, L₀, hL₀, hL₀R⟩ :=
        (exists_subset_stepLabels_iff F layer lbl w R).mp hw
      subst hdst
      refine ⟨e.src, ⟨L₀, hL₀, hL₀R⟩, e :: p, ⟨hel, rfl, hp⟩, ?_⟩
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'p
      · exact hh
      · exact hpS e' he'p
    · rintro ⟨u, ⟨L₀, hL₀, hL₀R⟩, p, hp, hpS⟩
      cases p with
      | nil => exact False.elim hp
      | cons e es =>
        obtain ⟨hel, rfl, hes⟩ := hp
        refine ⟨e.dst, ?_, es, hes, fun e' he' => hpS e' (List.mem_cons_of_mem e he')⟩
        exact (exists_subset_stepLabels_iff F layer lbl e.dst R).mpr
          ⟨e, hel, rfl, hpS e List.mem_cons_self, L₀, hL₀, hL₀R⟩

private theorem exists_subset_initLabels_iff [DecidableEq V] (start u : V) (R : Finset I) :
    (∃ L₀ ∈ initLabels start u, L₀ ⊆ R) ↔ u = start := by
  unfold initLabels
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Exact single-graph characterization for any forced set `F` and residual stock `R`. -/
theorem LayeredDag.exists_subset_targetLabels_iff [DecidableEq I] [DecidableEq V]
    (g : LayeredDag I V) (F R : Finset I) :
    (∃ L ∈ g.targetLabels F, L ⊆ R) ↔ g.Enabled (F ∪ R) := by
  unfold LayeredDag.targetLabels LayeredDag.Enabled
  rw [exists_subset_propagateLabels_iff]
  simp [exists_subset_initLabels_iff]

/-- Single-graph characterization when `F ⊆ S`: `g` is enabled by `S` iff `g.target` has
a residual label contained in `S \ F`. -/
theorem LayeredDag.enabled_iff_targetLabels [DecidableEq I] [DecidableEq V]
    (g : LayeredDag I V) {F S : Finset I} (hFS : F ⊆ S) :
    g.Enabled S ↔ ∃ L ∈ g.targetLabels F, L ⊆ S \ F := by
  rw [g.exists_subset_targetLabels_iff F (S \ F), Finset.union_sdiff_of_subset hFS]

/-- A graph is already enabled by `F` alone iff `∅` belongs to its target residual antichain. -/
theorem LayeredDag.enabled_forced_iff_empty_mem_targetLabels [DecidableEq I] [DecidableEq V]
    (g : LayeredDag I V) (F : Finset I) :
    g.Enabled F ↔ ∅ ∈ g.targetLabels F := by
  have h := g.exists_subset_targetLabels_iff F ∅
  simpa using h.symm

/-- Empty-path residual labels: `{∅}` if `start = target` and `∅` otherwise. -/
theorem LayeredDag.targetLabels_empty_layers [DecidableEq I] [DecidableEq V]
    (g : LayeredDag I V) (h0 : g.layers = []) (F : Finset I) :
    g.targetLabels F = if g.target = g.start then {∅} else ∅ := by
  simp [LayeredDag.targetLabels, h0, propagateLabels, initLabels]

private theorem union_sdiff_insert_eq [DecidableEq I] (F L₀ P : Finset I) (h : I) :
    (if h ∈ F then L₀ else insert h L₀) ∪ (P \ F) = L₀ ∪ (insert h P \ F) := by
  ext x
  by_cases hF : h ∈ F <;> simp only [hF, ↓reduceIte, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_insert]
  · constructor
    · rintro (hx | ⟨hxP, hxF⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨Or.inr hxP, hxF⟩
    · rintro (hx | ⟨rfl | hxP, hxF⟩)
      · exact Or.inl hx
      · exact False.elim (hxF hF)
      · exact Or.inr ⟨hxP, hxF⟩
  · constructor
    · rintro ((rfl | hx) | ⟨hxP, hxF⟩)
      · exact Or.inr ⟨Or.inl rfl, hF⟩
      · exact Or.inl hx
      · exact Or.inr ⟨Or.inr hxP, hxF⟩
    · rintro (hx | ⟨rfl | hxP, hxF⟩)
      · exact Or.inl (Or.inr hx)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨hxP, hxF⟩

/-- Every label surviving in `propagateLabels` is realized by an actual walk from some
predecessor vertex. -/
theorem mem_propagateLabels_realized [DecidableEq I] [DecidableEq V] (F : Finset I)
    (layers : List (List (Edge I V))) (lbl : V → Finset (Finset I)) (v : V) {L : Finset I}
    (hL : L ∈ propagateLabels F layers lbl v) :
    ∃ u L₀ p, L₀ ∈ lbl u ∧ ValidWalk layers u v p ∧ L = L₀ ∪ (pathHelpers p \ F) := by
  induction layers generalizing lbl with
  | nil =>
    exact ⟨v, L, [], hL, rfl, by simp⟩
  | cons layer rest ih =>
    simp only [propagateLabels] at hL
    obtain ⟨w, L₁, es, hL₁, hes, rfl⟩ := ih (stepLabels F layer lbl) hL
    have hraw : L₁ ∈ rawNextLabels F layer lbl w := minAntichain_subset _ hL₁
    obtain ⟨e, hel, hdst, L₀, hL₀, rfl⟩ := (mem_rawNextLabels_iff F layer lbl w L₁).mp hraw
    subst hdst
    refine ⟨e.src, L₀, e :: es, hL₀, ⟨hel, rfl, hes⟩, ?_⟩
    rw [pathHelpers_cons]
    exact union_sdiff_insert_eq F L₀ (pathHelpers es) e.helper

/-- Unreachable vertices always receive the empty residual label set `∅`. -/
theorem propagateLabels_eq_empty_of_unreachable [DecidableEq I] [DecidableEq V]
    (F : Finset I) (layers : List (List (Edge I V))) (start v : V)
    (hunreach : ¬ ∃ p, ValidWalk layers start v p) :
    propagateLabels F layers (initLabels start) v = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro L hL
  obtain ⟨u, L₀, p, hL₀, hp, _⟩ := mem_propagateLabels_realized F layers (initLabels start) v hL
  have hu : u = start := by
    unfold initLabels at hL₀
    split_ifs at hL₀ with h
    · exact h
    · simp at hL₀
  subst hu
  exact hunreach ⟨p, hp⟩

/-- Every target residual label is disjoint from `F` and realized as `pathHelpers p \ F`
for an actual valid path `p`. -/
theorem LayeredDag.mem_targetLabels_realized [DecidableEq I] [DecidableEq V]
    (g : LayeredDag I V) (F : Finset I) {L : Finset I} (hL : L ∈ g.targetLabels F) :
    Disjoint L F ∧ ∃ p, g.ValidPath p ∧ pathHelpers p \ F = L := by
  obtain ⟨u, L₀, p, hL₀, hp, hEq⟩ :=
    mem_propagateLabels_realized F g.layers (initLabels g.start) g.target hL
  have hu : u = g.start ∧ L₀ = ∅ := by
    unfold initLabels at hL₀
    split_ifs at hL₀ with h
    · exact ⟨h, Finset.mem_singleton.mp hL₀⟩
    · simp at hL₀
  rcases hu with ⟨rfl, rfl⟩
  rw [Finset.empty_union] at hEq
  subst hEq
  exact ⟨Finset.sdiff_disjoint, p, hp, rfl⟩

/-- If `g.target` is unreachable from `g.start`, its residual label set is `∅`. -/
theorem LayeredDag.targetLabels_eq_empty_of_no_validPath [DecidableEq I] [DecidableEq V]
    (g : LayeredDag I V) (F : Finset I) (hno : ¬ ∃ p, g.ValidPath p) :
    g.targetLabels F = ∅ :=
  propagateLabels_eq_empty_of_unreachable F g.layers g.start g.target hno

/-- Canonical characterization: `g.targetLabels F` consists precisely of the subset-minimal
residual helper sets `pathHelpers p \ F` realized by valid paths in `g`. -/
theorem LayeredDag.mem_targetLabels_iff [DecidableEq I] [DecidableEq V]
    (g : LayeredDag I V) (F L : Finset I) :
    L ∈ g.targetLabels F ↔
      (∃ p, g.ValidPath p ∧ pathHelpers p \ F = L) ∧
        ∀ p', g.ValidPath p' → pathHelpers p' \ F ⊆ L → pathHelpers p' \ F = L := by
  constructor
  · intro hL
    obtain ⟨_, hreal⟩ := g.mem_targetLabels_realized F hL
    refine ⟨hreal, ?_⟩
    intro p' hp' hsub
    have hEn : g.Enabled (F ∪ (pathHelpers p' \ F)) := by
      rw [g.enabled_iff_pathHelpers]
      refine ⟨p', hp', ?_⟩
      intro x hx
      by_cases hxF : x ∈ F
      · exact Finset.mem_union_left _ hxF
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxF⟩)
    obtain ⟨L', hL', hL'sub⟩ := (g.exists_subset_targetLabels_iff F (pathHelpers p' \ F)).mpr hEn
    have hEq : L' = L := g.targetLabels_isAntichain F L' hL' L hL (hL'sub.trans hsub)
    subst hEq
    exact Finset.Subset.antisymm hsub hL'sub
  · rintro ⟨⟨p, hp, rfl⟩, hmin⟩
    have hEn : g.Enabled (F ∪ (pathHelpers p \ F)) := by
      rw [g.enabled_iff_pathHelpers]
      refine ⟨p, hp, ?_⟩
      intro x hx
      by_cases hxF : x ∈ F
      · exact Finset.mem_union_left _ hxF
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxF⟩)
    obtain ⟨L', hL', hL'sub⟩ := (g.exists_subset_targetLabels_iff F (pathHelpers p \ F)).mpr hEn
    obtain ⟨_, p', hp', rfl⟩ := g.mem_targetLabels_realized F hL'
    rw [← hmin p' hp' hL'sub]
    exact hL'

end SingleDag

/-! ## Section 4: Finite Families of Layered DAGs and Exact Minimum Support -/

/-- A family of layered DAGs sharing a helper index type `I`, with per-graph vertex types `V j`. -/
structure LayeredFamily (J : Type u) (I : Type v) where
  V : J → Type w
  decV : ∀ j, DecidableEq (V j)
  dag : (j : J) → LayeredDag I (V j)

/-- Construct a `LayeredFamily` where all graphs share one vertex type `V`. -/
def LayeredFamily.homogeneous {J : Type u} {I : Type v} {V : Type w} [DecidableEq V]
    (dags : J → LayeredDag I V) : LayeredFamily J I where
  V := fun _ => V
  decV := fun _ => inferInstance
  dag := dags

namespace LayeredFamily

variable {J : Type u} {I : Type v}

/-- A stock `S : Finset I` enables the family when it realizes a valid path in every graph. -/
def EnablesAll (fam : LayeredFamily J I) (S : Finset I) : Prop :=
  ∀ j : J, (fam.dag j).Enabled S

theorem enablesAll_mono {fam : LayeredFamily J I} {S T : Finset I}
    (hST : S ⊆ T) (hS : fam.EnablesAll S) : fam.EnablesAll T :=
  fun j => (fam.dag j).enabled_mono hST (hS j)

/-- Residual target antichain of graph `j` relative to `F`. -/
def targetLabels [DecidableEq I] (fam : LayeredFamily J I) (j : J) (F : Finset I) :
    Finset (Finset I) :=
  letI := fam.decV j
  (fam.dag j).targetLabels F

theorem targetLabels_isAntichain [DecidableEq I] (fam : LayeredFamily J I) (j : J) (F : Finset I) :
    IsAntichain (fam.targetLabels j F) := by
  let _ := fam.decV j
  exact (fam.dag j).targetLabels_isAntichain F

theorem targetLabels_disjoint [DecidableEq I] (fam : LayeredFamily J I) (j : J) (F : Finset I) :
    ∀ L ∈ fam.targetLabels j F, Disjoint L F := by
  let _ := fam.decV j
  intro L hL
  exact ((fam.dag j).mem_targetLabels_realized F hL).1

/-- Union `F` of all helper indices occurring alone across some whole layer cut on some graph. -/
def forced [Fintype J] [DecidableEq I] (fam : LayeredFamily J I) : Finset I :=
  Finset.univ.biUnion fun j => dagForced (fam.dag j)

theorem mem_forced_iff [Fintype J] [DecidableEq I] (fam : LayeredFamily J I) (h : I) :
    h ∈ fam.forced ↔ ∃ j : J, ∃ layer ∈ (fam.dag j).layers, h ∈ layerCutForced layer := by
  simp [forced, mem_dagForced_iff]

theorem mem_forced_iff_forall [Fintype J] [DecidableEq I] (fam : LayeredFamily J I) (h : I) :
    h ∈ fam.forced ↔
      ∃ j : J, ∃ layer ∈ (fam.dag j).layers, layer ≠ [] ∧ ∀ e ∈ layer, e.helper = h := by
  simp only [mem_forced_iff, mem_layerCutForced_iff_forall]

theorem singleEdge_mem_forced [Fintype J] [DecidableEq I] (fam : LayeredFamily J I)
    (j : J) {e : Edge I (fam.V j)} (hlayer : [e] ∈ (fam.dag j).layers) :
    e.helper ∈ fam.forced := by
  rw [forced, Finset.mem_biUnion]
  exact ⟨j, Finset.mem_univ j, singleEdge_mem_dagForced hlayer⟩

/-- Any stock realizing a path on every graph in the family must contain `fam.forced`. -/
theorem forced_subset_of_enablesAll [Fintype J] [DecidableEq I] {fam : LayeredFamily J I}
    {S : Finset I} (hEn : fam.EnablesAll S) :
    fam.forced ⊆ S := by
  intro h hh
  rw [forced, Finset.mem_biUnion] at hh
  obtain ⟨j, _, hj⟩ := hh
  exact dagForced_subset_of_enabled (hEn j) hj

/-- Exact family characterization: `S` enables all graphs iff `F ⊆ S` and every graph's target
has a residual label contained in `S \ F`. -/
theorem enablesAll_iff [Fintype J] [DecidableEq I] (fam : LayeredFamily J I) (S : Finset I) :
    fam.EnablesAll S ↔
      fam.forced ⊆ S ∧ ∀ j : J, ∃ L ∈ fam.targetLabels j fam.forced, L ⊆ S \ fam.forced := by
  constructor
  · intro hEn
    have hFS : fam.forced ⊆ S := forced_subset_of_enablesAll hEn
    refine ⟨hFS, fun j => ?_⟩
    let _ := fam.decV j
    exact ((fam.dag j).enabled_iff_targetLabels hFS).mp (hEn j)
  · rintro ⟨hFS, hT⟩ j
    let _ := fam.decV j
    exact ((fam.dag j).enabled_iff_targetLabels hFS).mpr (hT j)

/-- Combined global residual antichain obtained by folding `combineAntichains` across a list
`js : List J` of graph indices. -/
def combinedResiduals [Fintype J] [DecidableEq I] (fam : LayeredFamily J I) (js : List J) :
    Finset (Finset I) :=
  combineAll (js.map fun j => fam.targetLabels j fam.forced)

/-- Combined residual antichain computed only over the graphs not already enabled by `fam.forced`. -/
def nontrivialResiduals [Fintype J] [DecidableEq I] (fam : LayeredFamily J I) (js : List J) :
    Finset (Finset I) :=
  combineAll ((js.map fun j => fam.targetLabels j fam.forced).filter fun A => decide (∅ ∉ A))

/-- Filtering out graphs already enabled by `fam.forced` produces the exact same residual antichain. -/
theorem nontrivialResiduals_eq_combinedResiduals [Fintype J] [DecidableEq I]
    (fam : LayeredFamily J I) (js : List J) :
    fam.nontrivialResiduals js = fam.combinedResiduals js := by
  unfold nontrivialResiduals combinedResiduals
  apply combineAll_filter_not_empty_mem
  intro A hA
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hA
  exact fam.targetLabels_isAntichain j fam.forced

theorem isAntichain_combinedResiduals [Fintype J] [DecidableEq I]
    (fam : LayeredFamily J I) (js : List J) :
    IsAntichain (fam.combinedResiduals js) :=
  isAntichain_combineAll _

theorem combinedResiduals_disjoint_forced [Fintype J] [DecidableEq I]
    (fam : LayeredFamily J I) (js : List J) :
    ∀ R ∈ fam.combinedResiduals js, Disjoint R fam.forced := by
  apply combineAll_disjoint
  intro A hA
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hA
  exact fam.targetLabels_disjoint j fam.forced

/-- Global antichain characterization over any complete listing `js` of `J`. -/
theorem enablesAll_iff_combined [Fintype J] [DecidableEq I] (fam : LayeredFamily J I)
    {js : List J} (hjs : ∀ j : J, j ∈ js) (S : Finset I) :
    fam.EnablesAll S ↔
      fam.forced ⊆ S ∧ ∃ R ∈ fam.combinedResiduals js, R ⊆ S \ fam.forced := by
  rw [fam.enablesAll_iff S]
  apply and_congr_right
  intro _
  rw [combinedResiduals, exists_subset_combineAll_iff]
  constructor
  · intro hA A hAmem
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hAmem
    exact hA j
  · intro hall j
    exact hall (fam.targetLabels j fam.forced) (List.mem_map.mpr ⟨j, hjs j, rfl⟩)

theorem enablesAll_union_of_mem_combined [Fintype J] [DecidableEq I] (fam : LayeredFamily J I)
    {js : List J} (hjs : ∀ j : J, j ∈ js) {R : Finset I} (hR : R ∈ fam.combinedResiduals js) :
    fam.EnablesAll (fam.forced ∪ R) := by
  rw [fam.enablesAll_iff_combined hjs]
  refine ⟨Finset.subset_union_left, R, hR, ?_⟩
  have hdisj : Disjoint R fam.forced := fam.combinedResiduals_disjoint_forced js R hR
  rw [Finset.union_sdiff_cancel_left hdisj.symm]

/-- Exact characterization of all inclusion-minimal enabling stocks. -/
theorem minimal_enabling_iff [Fintype J] [DecidableEq I] (fam : LayeredFamily J I)
    {js : List J} (hjs : ∀ j : J, j ∈ js) (S : Finset I) :
    (fam.EnablesAll S ∧ ∀ T, T ⊆ S → fam.EnablesAll T → T = S) ↔
      ∃ R ∈ fam.combinedResiduals js, S = fam.forced ∪ R := by
  constructor
  · rintro ⟨hEn, hmin⟩
    obtain ⟨hFS, R, hR, hRsub⟩ := (fam.enablesAll_iff_combined hjs S).mp hEn
    have hsub : fam.forced ∪ R ⊆ S :=
      Finset.union_subset hFS (hRsub.trans Finset.sdiff_subset)
    exact ⟨R, hR, (hmin (fam.forced ∪ R) hsub (fam.enablesAll_union_of_mem_combined hjs hR)).symm⟩
  · rintro ⟨R, hR, rfl⟩
    refine ⟨fam.enablesAll_union_of_mem_combined hjs hR, ?_⟩
    intro T hTS hTEn
    obtain ⟨hFT, R', hR', hR'sub⟩ := (fam.enablesAll_iff_combined hjs T).mp hTEn
    have hdisj : Disjoint R fam.forced := fam.combinedResiduals_disjoint_forced js R hR
    have hTsdiff : T \ fam.forced ⊆ R := by
      calc T \ fam.forced ⊆ (fam.forced ∪ R) \ fam.forced :=
          Finset.sdiff_subset_sdiff hTS Finset.Subset.rfl
        _ = R := Finset.union_sdiff_cancel_left hdisj.symm
    have hR'eq : R' = R :=
      fam.isAntichain_combinedResiduals js R' hR' R hR (hR'sub.trans hTsdiff)
    subst hR'eq
    apply Finset.Subset.antisymm hTS
    exact Finset.union_subset hFT (hR'sub.trans Finset.sdiff_subset)

/-- Exact characterization of all minimum-cardinality enabling stocks. -/
theorem minimum_card_enabling_iff [Fintype J] [DecidableEq I] (fam : LayeredFamily J I)
    {js : List J} (hjs : ∀ j : J, j ∈ js) (S : Finset I) :
    (fam.EnablesAll S ∧ ∀ T, fam.EnablesAll T → S.card ≤ T.card) ↔
      ∃ R ∈ fam.combinedResiduals js,
        S = fam.forced ∪ R ∧ ∀ R' ∈ fam.combinedResiduals js, R.card ≤ R'.card := by
  constructor
  · rintro ⟨hEn, hmin⟩
    have hinc : fam.EnablesAll S ∧ ∀ T, T ⊆ S → fam.EnablesAll T → T = S :=
      ⟨hEn, fun T hTS hTEn => Finset.eq_of_subset_of_card_le hTS (hmin T hTEn)⟩
    obtain ⟨R, hR, rfl⟩ := (fam.minimal_enabling_iff hjs S).mp hinc
    refine ⟨R, hR, rfl, ?_⟩
    intro R' hR'
    have hle := hmin (fam.forced ∪ R') (fam.enablesAll_union_of_mem_combined hjs hR')
    have hdisj : Disjoint fam.forced R := (fam.combinedResiduals_disjoint_forced js R hR).symm
    have hdisj' : Disjoint fam.forced R' := (fam.combinedResiduals_disjoint_forced js R' hR').symm
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hdisj'] at hle
    omega
  · rintro ⟨R, hR, rfl, hRmin⟩
    refine ⟨fam.enablesAll_union_of_mem_combined hjs hR, ?_⟩
    intro T hTEn
    obtain ⟨hFT, R', hR', hR'sub⟩ := (fam.enablesAll_iff_combined hjs T).mp hTEn
    have hsub : fam.forced ∪ R' ⊆ T :=
      Finset.union_subset hFT (hR'sub.trans Finset.sdiff_subset)
    have hdisj : Disjoint fam.forced R := (fam.combinedResiduals_disjoint_forced js R hR).symm
    have hdisj' : Disjoint fam.forced R' := (fam.combinedResiduals_disjoint_forced js R' hR').symm
    calc (fam.forced ∪ R).card = fam.forced.card + R.card := Finset.card_union_of_disjoint hdisj
      _ ≤ fam.forced.card + R'.card := Nat.add_le_add_left (hRmin R' hR') _
      _ = (fam.forced ∪ R').card := (Finset.card_union_of_disjoint hdisj').symm
      _ ≤ T.card := Finset.card_le_card hsub

end LayeredFamily

/-! ## Section 5: Shortest-Path DAGs and Simultaneous Distance Maintenance -/

section ShortestPathDag

variable {I : Type v} {V : Type w}

/-- A directed walk in a base helper-labeled graph with edge list `edges`. -/
def BaseWalk (edges : List (Edge I V)) : V → V → List (Edge I V) → Prop
  | u, v, [] => u = v
  | u, v, e :: es => e ∈ edges ∧ e.src = u ∧ BaseWalk edges e.dst v es

/-- A base walk whose edges all use helper indices in `S`. -/
def BaseWalkInStock (edges : List (Edge I V)) (S : Finset I) (u v : V) (p : List (Edge I V)) :
    Prop :=
  BaseWalk edges u v p ∧ ∀ e ∈ p, e.helper ∈ S

/-- A stock `S` preserves exact shortest-path distance `d` from `start` to `target` in `edges`. -/
def PreservesDistance (edges : List (Edge I V)) (S : Finset I) (start target : V) (d : ℕ) : Prop :=
  (∀ p, BaseWalkInStock edges S start target p → d ≤ p.length) ∧
    (∃ p, BaseWalkInStock edges S start target p ∧ p.length = d)

/-- Build directed edges in both directions from a finite undirected helper pool `pool`. -/
def undirectedEdges (pool : List I) (ep : I → Bool → V) : List (Edge I V) :=
  pool.flatMap fun i => [⟨ep i false, i, ep i true⟩, ⟨ep i true, i, ep i false⟩]

theorem mem_undirectedEdges_iff (pool : List I) (ep : I → Bool → V) (e : Edge I V) :
    e ∈ undirectedEdges pool ep ↔
      e.helper ∈ pool ∧ ∃ b : Bool, e.src = ep e.helper b ∧ e.dst = ep e.helper (!b) := by
  unfold undirectedEdges
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨i, hi, rfl | rfl⟩
    · exact ⟨hi, false, rfl, rfl⟩
    · exact ⟨hi, true, rfl, rfl⟩
  · rintro ⟨hi, b, hsrc, hdst⟩
    cases e with
    | mk src h dst =>
      simp only at hi hsrc hdst
      cases b
      · exact ⟨h, hi, Or.inl (by simp [hsrc, hdst])⟩
      · exact ⟨h, hi, Or.inr (by simp [hsrc, hdst])⟩

/-- Specification that `dag` is an exact shortest-path layered DAG of depth `d` for `edges`. -/
structure IsShortestPathDag (edges : List (Edge I V)) (d : ℕ) (dag : LayeredDag I V) : Prop where
  depth_eq : dag.layers.length = d
  edges_subset : ∀ layer ∈ dag.layers, ∀ e ∈ layer, e ∈ edges
  no_shorter : ∀ p, BaseWalk edges dag.start dag.target p → d ≤ p.length
  captures_shortest : ∀ p, BaseWalk edges dag.start dag.target p → p.length = d → dag.ValidPath p

theorem baseWalk_of_validWalk {edges : List (Edge I V)} {layers : List (List (Edge I V))}
    (hsub : ∀ layer ∈ layers, ∀ e ∈ layer, e ∈ edges) {u v : V} {p : List (Edge I V)}
    (hp : ValidWalk layers u v p) : BaseWalk edges u v p := by
  induction layers generalizing u p with
  | nil =>
    cases p with
    | nil => exact hp
    | cons _ _ => exact False.elim hp
  | cons layer rest ih =>
    cases p with
    | nil => exact False.elim hp
    | cons e es =>
      exact ⟨hsub layer List.mem_cons_self e hp.1, hp.2.1,
        ih (fun l hl => hsub l (List.mem_cons_of_mem layer hl)) hp.2.2⟩

/-- For a shortest-path layered DAG, a stock `S` preserves exact distance `d` iff it enables `dag`. -/
theorem preservesDistance_iff_enabled {edges : List (Edge I V)} {d : ℕ} {dag : LayeredDag I V}
    (hsp : IsShortestPathDag edges d dag) (S : Finset I) :
    PreservesDistance edges S dag.start dag.target d ↔ dag.Enabled S := by
  constructor
  · rintro ⟨_, p, ⟨hp, hS⟩, hlen⟩
    exact ⟨p, hsp.captures_shortest p hp hlen, hS⟩
  · rintro ⟨p, hp, hS⟩
    refine ⟨fun q hq => hsp.no_shorter q hq.1, ?_⟩
    refine ⟨p, ⟨baseWalk_of_validWalk hsp.edges_subset hp, hS⟩, ?_⟩
    rw [validWalk_length hp, hsp.depth_eq]

/-- Layer `i` of a BFS shortest-path DAG: edges moving from distance `i` to distance `i + 1`. -/
def bfsLayer (edges : List (Edge I V)) (dist : V → Option ℕ) (i : ℕ) : List (Edge I V) :=
  edges.filter fun e => decide (dist e.src = some i ∧ dist e.dst = some (i + 1))

/-- Forward BFS shortest-path layered DAG built from a distance map `dist : V → Option ℕ`. -/
def bfsShortestPathDag (edges : List (Edge I V)) (dist : V → Option ℕ)
    (start target : V) (d : ℕ) : LayeredDag I V where
  start := start
  target := target
  layers := (List.range d).map (bfsLayer edges dist)

theorem baseWalk_dist_le {edges : List (Edge I V)} {dist : V → Option ℕ}
    (hstep : ∀ e ∈ edges, ∀ k, dist e.src = some k → ∃ m ≤ k + 1, dist e.dst = some m)
    {u v : V} {p : List (Edge I V)} (hp : BaseWalk edges u v p) {k : ℕ}
    (hu : dist u = some k) :
    ∃ m ≤ k + p.length, dist v = some m := by
  induction p generalizing u k with
  | nil =>
    have huv : u = v := hp
    subst huv
    exact ⟨k, le_rfl, hu⟩
  | cons e es ih =>
    obtain ⟨he, rfl, hes⟩ := hp
    obtain ⟨m₁, hm₁, hdst⟩ := hstep e he k hu
    obtain ⟨m, hm, hv⟩ := ih hes hdst
    exact ⟨m, by simp only [List.length_cons]; omega, hv⟩

private theorem validWalk_bfs_of_baseWalk {edges : List (Edge I V)} {dist : V → Option ℕ}
    (hstep : ∀ e ∈ edges, ∀ k, dist e.src = some k → ∃ m ≤ k + 1, dist e.dst = some m)
    {u v : V} {p : List (Edge I V)} (hp : BaseWalk edges u v p) {i : ℕ}
    (hu : dist u = some i) (hv : dist v = some (i + p.length)) :
    ValidWalk ((List.range p.length).map fun j => bfsLayer edges dist (i + j)) u v p := by
  induction p generalizing u i with
  | nil => exact hp
  | cons e es ih =>
    obtain ⟨he, rfl, hes⟩ := hp
    obtain ⟨m₁, hm₁, hdst⟩ := hstep e he i hu
    obtain ⟨m, hm, hv'⟩ := baseWalk_dist_le hstep hes hdst
    have hm_eq : m = i + (es.length + 1) := Option.some.inj (hv'.symm.trans hv)
    have hm₁_eq : m₁ = i + 1 := by omega
    subst hm₁_eq
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine ⟨?_, rfl, ?_⟩
    · simp [bfsLayer, he, hu, hdst]
    · have hih := ih hes hdst (by simpa [Nat.add_assoc, Nat.add_comm] using hv)
      have hmap : ((fun j => bfsLayer edges dist (i + j)) ∘ (· + 1)) =
          (fun j => bfsLayer edges dist (i + 1 + j)) := by
        funext j
        dsimp only [Function.comp_apply]
        exact congrArg (bfsLayer edges dist) (by omega)
      rw [hmap]
      exact hih

/-- Any BFS distance map satisfying the triangle inequality induces an exact shortest-path DAG. -/
theorem isShortestPathDag_bfs {edges : List (Edge I V)} {dist : V → Option ℕ}
    {start target : V} {d : ℕ}
    (hstart : dist start = some 0)
    (htarget : dist target = some d)
    (hstep : ∀ e ∈ edges, ∀ k, dist e.src = some k → ∃ m ≤ k + 1, dist e.dst = some m) :
    IsShortestPathDag edges d (bfsShortestPathDag edges dist start target d) where
  depth_eq := by simp [bfsShortestPathDag]
  edges_subset := by
    intro layer hlayer e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hlayer
    exact (List.mem_filter.mp he).1
  no_shorter := by
    intro p hp
    obtain ⟨m, hm, hvm⟩ := baseWalk_dist_le hstep hp hstart
    have hmd : m = d := Option.some.inj (hvm.symm.trans htarget)
    omega
  captures_shortest := by
    intro p hp hlen
    subst hlen
    dsimp only [bfsShortestPathDag] at hp
    have h := validWalk_bfs_of_baseWalk hstep hp hstart (by simpa using htarget)
    simpa [LayeredDag.ValidPath, bfsShortestPathDag] using h

/-- Backward pruning of a layered DAG: remove every edge whose destination cannot reach `target`
in the remaining layers (matching the backward BFS pass of `n-aabce946e2`). -/
def pruneLayers [DecidableEq V] (target : V) :
    List (List (Edge I V)) → List (List (Edge I V)) × (V → Bool)
  | [] => ([], fun v => decide (v = target))
  | layer :: rest =>
      let res := pruneLayers target rest
      let layer' := layer.filter fun e => res.2 e.dst
      (layer' :: res.1, fun u => layer'.any fun e => decide (e.src = u))

/-- Backward-pruned layered DAG retaining precisely the edges on walks reaching `g.target`. -/
def backwardPrune [DecidableEq V] (g : LayeredDag I V) : LayeredDag I V where
  start := g.start
  target := g.target
  layers := (pruneLayers g.target g.layers).1

theorem pruneLayers_length [DecidableEq V] (target : V) (layers : List (List (Edge I V))) :
    (pruneLayers target layers).1.length = layers.length := by
  induction layers with
  | nil => rfl
  | cons layer rest ih =>
    simp [pruneLayers, ih]

theorem pruneLayers_subset [DecidableEq V] (target : V) (layers : List (List (Edge I V))) :
    ∀ layer' ∈ (pruneLayers target layers).1, ∃ layer ∈ layers, ∀ e ∈ layer', e ∈ layer := by
  induction layers with
  | nil => simp [pruneLayers]
  | cons layer rest ih =>
    intro l hl
    simp only [pruneLayers, List.mem_cons] at hl
    rcases hl with rfl | hmem
    · exact ⟨layer, List.mem_cons_self, fun e he => (List.mem_filter.mp he).1⟩
    · obtain ⟨orig, horig, hsub⟩ := ih l hmem
      exact ⟨orig, List.mem_cons_of_mem layer horig, hsub⟩

theorem pruneLayers_spec [DecidableEq V] (target : V) (layers : List (List (Edge I V))) :
    (∀ u, (pruneLayers target layers).2 u = true ↔ ∃ p, ValidWalk layers u target p) ∧
      (∀ u p, ValidWalk (pruneLayers target layers).1 u target p ↔ ValidWalk layers u target p) := by
  induction layers with
  | nil =>
    constructor
    · intro u
      simp only [pruneLayers, decide_eq_true_eq]
      constructor
      · intro h
        exact ⟨[], h⟩
      · rintro ⟨p, hp⟩
        cases p with
        | nil => exact hp
        | cons _ _ => exact False.elim hp
    · intro u p
      rfl
  | cons layer rest ih =>
    rcases ih with ⟨ihReach, ihWalk⟩
    constructor
    · intro u
      simp only [pruneLayers, List.any_eq_true, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨e, ⟨he, hreach⟩, rfl⟩
        obtain ⟨es, hes⟩ := (ihReach e.dst).mp hreach
        exact ⟨e :: es, he, rfl, hes⟩
      · rintro ⟨p, hp⟩
        cases p with
        | nil => exact False.elim hp
        | cons e es =>
          obtain ⟨he, rfl, hes⟩ := hp
          exact ⟨e, ⟨he, (ihReach e.dst).mpr ⟨es, hes⟩⟩, rfl⟩
    · intro u p
      cases p with
      | nil => rfl
      | cons e es =>
        simp only [pruneLayers, ValidWalk, List.mem_filter, ihWalk]
        constructor
        · rintro ⟨⟨he, _⟩, hsrc, hes⟩
          exact ⟨he, hsrc, hes⟩
        · rintro ⟨he, hsrc, hes⟩
          exact ⟨⟨he, (ihReach e.dst).mpr ⟨es, hes⟩⟩, hsrc, hes⟩

theorem validPath_backwardPrune_iff [DecidableEq V] (g : LayeredDag I V) (p : List (Edge I V)) :
    (backwardPrune g).ValidPath p ↔ g.ValidPath p :=
  (pruneLayers_spec g.target g.layers).2 g.start p

theorem enabled_backwardPrune_iff [DecidableEq V] (g : LayeredDag I V) (S : Finset I) :
    (backwardPrune g).Enabled S ↔ g.Enabled S := by
  unfold LayeredDag.Enabled WalkInStock
  constructor
  · rintro ⟨p, hp, hS⟩
    exact ⟨p, (validPath_backwardPrune_iff g p).mp hp, hS⟩
  · rintro ⟨p, hp, hS⟩
    exact ⟨p, (validPath_backwardPrune_iff g p).mpr hp, hS⟩

/-- Backward pruning preserves the shortest-path DAG specification while removing dead-end edges. -/
theorem isShortestPathDag_backwardPrune [DecidableEq V] {edges : List (Edge I V)} {d : ℕ}
    {dag : LayeredDag I V} (hsp : IsShortestPathDag edges d dag) :
    IsShortestPathDag edges d (backwardPrune dag) where
  depth_eq := by
    simp only [backwardPrune, pruneLayers_length, hsp.depth_eq]
  edges_subset := by
    intro layer' hl' e he
    obtain ⟨layer, hl, hsub⟩ := pruneLayers_subset dag.target dag.layers layer' hl'
    exact hsp.edges_subset layer hl e (hsub e he)
  no_shorter := hsp.no_shorter
  captures_shortest := fun p hp hlen =>
    (validPath_backwardPrune_iff dag p).mpr (hsp.captures_shortest p hp hlen)

private theorem pruneLayers_getElem_subset [DecidableEq V] (target : V)
    (layers : List (List (Edge I V))) (k : ℕ) (hk : k < layers.length) :
    ∀ e ∈ (pruneLayers target layers).1[k]'(by rw [pruneLayers_length]; exact hk),
      e ∈ layers[k] := by
  induction layers generalizing k with
  | nil => simp at hk
  | cons l rest ih =>
    cases k with
    | zero =>
      intro e he
      exact (List.mem_filter.mp he).1
    | succ k' =>
      exact ih k' (Nat.lt_of_succ_lt_succ hk)

/-- On a satisfiable layered DAG, backward pruning can only strengthen the mandatory cut set `F`. -/
theorem dagForced_subset_backwardPrune [DecidableEq I] [DecidableEq V] {g : LayeredDag I V}
    (hsat : ∃ p, g.ValidPath p) :
    dagForced g ⊆ dagForced (backwardPrune g) := by
  intro h hh
  obtain ⟨layer, hlayer, hforced⟩ := (mem_dagForced_iff g h).mp hh
  obtain ⟨_, hall⟩ := (mem_layerCutForced_iff_forall layer h).mp hforced
  obtain ⟨p, hp⟩ := hsat
  have hp' : (backwardPrune g).ValidPath p := (validPath_backwardPrune_iff g p).mpr hp
  obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hlayer
  have hk' : k < (backwardPrune g).layers.length := by
    simpa [backwardPrune, pruneLayers_length] using hk
  rw [mem_dagForced_iff]
  refine ⟨(backwardPrune g).layers[k], List.getElem_mem hk', ?_⟩
  rw [mem_layerCutForced_iff_forall]
  refine ⟨?_, ?_⟩
  · intro hnil
    obtain ⟨e, _, hel⟩ := exists_edge_mem_layer_of_validWalk hp' (List.getElem_mem hk')
    rw [hnil] at hel
    simp at hel
  · intro e he
    exact hall e (hEq ▸ pruneLayers_getElem_subset g.target g.layers k hk e he)

/-- Simultaneous distance-maintenance theorem: for a finite family of shortest-path layered DAGs,
a stock `S` preserves every exact shortest-path distance iff `F ⊆ S` and every target has a
residual label contained in `S \ F`. -/
theorem preservesAllDistances_iff {J : Type u} [Fintype J] [DecidableEq I]
    (fam : LayeredFamily J I)
    (edges : (j : J) → List (Edge I (fam.V j)))
    (d : J → ℕ)
    (hsp : ∀ j, IsShortestPathDag (edges j) (d j) (fam.dag j))
    (S : Finset I) :
    (∀ j, PreservesDistance (edges j) S (fam.dag j).start (fam.dag j).target (d j)) ↔
      fam.forced ⊆ S ∧ ∀ j, ∃ L ∈ fam.targetLabels j fam.forced, L ⊆ S \ fam.forced := by
  have hEq : (∀ j, PreservesDistance (edges j) S (fam.dag j).start (fam.dag j).target (d j)) ↔
      fam.EnablesAll S :=
    forall_congr' fun j => preservesDistance_iff_enabled (hsp j) S
  rw [hEq, fam.enablesAll_iff S]

/-- Combined residual-antichain characterization of simultaneous distance maintenance. -/
theorem preservesAllDistances_iff_combined {J : Type u} [Fintype J] [DecidableEq I]
    (fam : LayeredFamily J I)
    (edges : (j : J) → List (Edge I (fam.V j)))
    (d : J → ℕ)
    (hsp : ∀ j, IsShortestPathDag (edges j) (d j) (fam.dag j))
    {js : List J} (hjs : ∀ j : J, j ∈ js)
    (S : Finset I) :
    (∀ j, PreservesDistance (edges j) S (fam.dag j).start (fam.dag j).target (d j)) ↔
      fam.forced ⊆ S ∧ ∃ R ∈ fam.combinedResiduals js, R ⊆ S \ fam.forced := by
  have hEq : (∀ j, PreservesDistance (edges j) S (fam.dag j).start (fam.dag j).target (d j)) ↔
      fam.EnablesAll S :=
    forall_congr' fun j => preservesDistance_iff_enabled (hsp j) S
  rw [hEq, fam.enablesAll_iff_combined hjs S]

end ShortestPathDag

/-! ## Section 6: Small Self-Contained Sanity Checks -/

section SanityCheck

private def toyDagEmpty : LayeredDag ℕ ℕ where
  start := 0
  target := 0
  layers := []

private def toyDagForcedAndUnreach : LayeredDag ℕ ℕ where
  start := 0
  target := 2
  layers :=
    [ [⟨0, 0, 1⟩],
      [⟨1, 1, 2⟩, ⟨99, 1, 2⟩] ]

private def toyDagCoveredByForced : LayeredDag ℕ ℕ where
  start := 0
  target := 2
  layers :=
    [ [⟨0, 0, 1⟩, ⟨0, 7, 3⟩],
      [⟨1, 1, 2⟩, ⟨3, 8, 2⟩] ]

private def toyDagResidualChoice : LayeredDag ℕ ℕ where
  start := 0
  target := 3
  layers :=
    [ [⟨0, 0, 1⟩],
      [⟨1, 2, 2⟩, ⟨1, 3, 4⟩],
      [⟨2, 1, 3⟩, ⟨2, 3, 3⟩, ⟨4, 4, 3⟩] ]

private def toyFamily : LayeredFamily (Fin 4) ℕ :=
  LayeredFamily.homogeneous fun
    | 0 => toyDagEmpty
    | 1 => toyDagForcedAndUnreach
    | 2 => toyDagCoveredByForced
    | 3 => toyDagResidualChoice

/-- Sanity check exercising empty path (`d = 0`), unreachable vertex `99`, singleton-index
multi-edge layer cut, trivial graph covered by `F`, dominated label pruning `{2, 3}`, and
exact combined residual antichain `{{2}, {3, 4}}`. -/
theorem toyFamily_sanity :
    toyFamily.forced = {0, 1} ∧
    toyFamily.targetLabels 0 toyFamily.forced = {∅} ∧
    toyFamily.targetLabels 2 toyFamily.forced = {∅} ∧
    toyFamily.targetLabels 3 toyFamily.forced = {{2}, {3, 4}} ∧
    toyFamily.combinedResiduals (List.finRange 4) = {{2}, {3, 4}} ∧
    toyFamily.nontrivialResiduals (List.finRange 4) = {{2}, {3, 4}} := by
  decide

private def toyDiamondEdges : List (Edge ℕ ℕ) :=
  [ ⟨0, 10, 1⟩, ⟨0, 11, 2⟩, ⟨1, 12, 3⟩, ⟨2, 13, 3⟩, ⟨1, 14, 4⟩ ]

private def toyDiamondDist : ℕ → Option ℕ
  | 0 => some 0
  | 1 => some 1
  | 2 => some 1
  | 3 => some 2
  | 4 => some 2
  | _ => none

/-- Backward pruning removes the dead-end edge `⟨1, 14, 4⟩` from the BFS shortest-path DAG
while retaining both shortest paths `0 → 1 → 3` and `0 → 2 → 3`. -/
theorem toyDiamond_backwardPrune_sanity :
    (backwardPrune (bfsShortestPathDag toyDiamondEdges toyDiamondDist 0 3 2)).layers =
      [[⟨0, 10, 1⟩, ⟨0, 11, 2⟩], [⟨1, 12, 3⟩, ⟨2, 13, 3⟩]] := by
  decide

end SanityCheck

#print axioms LayeredFamily.forced_subset_of_enablesAll
#print axioms LayeredFamily.enablesAll_iff
#print axioms LayeredFamily.nontrivialResiduals_eq_combinedResiduals
#print axioms LayeredFamily.minimal_enabling_iff
#print axioms LayeredFamily.minimum_card_enabling_iff
#print axioms isShortestPathDag_bfs
#print axioms isShortestPathDag_backwardPrune
#print axioms preservesAllDistances_iff
#print axioms preservesAllDistances_iff_combined

end CollatzConjecture.LayeredDagResidualAntichain
