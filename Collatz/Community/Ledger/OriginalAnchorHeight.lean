import Collatz.Community.Ledger.OriginalFinitePathCompleteness
import Collatz.Ledger.LastExit
import Collatz.Community.Ledger.TriplingOrbitComponentResidual

/-!
A finite forward-closed set containing the original wallet graph's marked
vertices yields an exact height for the comparison at an individual parent.
The bound can be obtained from separate bounded-orbit receipts for the anchors.
-/

namespace CollatzConjecture.OriginalAnchorHeight

open Function TriplingOrbitComponentResidual
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd

/-- The two queried vertices and the endpoints of all nonordinary edges. -/
inductive Anchor (B : ℕ) : ℕ → Prop
  | parent : Anchor B B
  | top : Anchor B (upper B)
  | one : Anchor B 1
  | earlier_left {c : ℕ} : 0 < c → TriplingMersenneSupport.S c → c < B → Anchor B c
  | earlier_right {c : ℕ} :
      0 < c → TriplingMersenneSupport.S c → c < B → Anchor B (upper c)
  | paid {y : ℕ} : 0 < y → 196609 * y ≤ B → Anchor B y

/-- The ambient band contains a forward-closed set covering the anchors. -/
structure ClosedAnchors (B M : ℕ) (C : ℕ → Prop) : Prop where
  bounds : ∀ {x}, C x → 0 < x ∧ x ≤ M
  advance : ∀ {x}, C x → C (shortcutStep x)
  contains : ∀ {x}, Anchor B x → C x

private def point {B M : ℕ} {C : ℕ → Prop} (h : ClosedAnchors B M C)
    {x : ℕ} (hx : C x) : Fin M :=
  vertex x (h.bounds hx).1 (h.bounds hx).2

private theorem point_value {B M : ℕ} {C : ℕ → Prop} (h : ClosedAnchors B M C)
    {x : ℕ} (hx : C x) : value (point h hx) = x :=
  value_vertex _ _

private def ClosedEdge {B M : ℕ} {C : ℕ → Prop} (h : ClosedAnchors B M C)
    (x y : {x // C x}) : Prop :=
  Ordinary (point h x.property) (point h y.property) ∨
    Special B (point h x.property) (point h y.property)

private instance {B M : ℕ} {C : ℕ → Prop} (h : ClosedAnchors B M C) :
    DecidableRel (ClosedEdge h) := by
  intro x y
  unfold ClosedEdge
  infer_instance

/-- The original edges on the vertices of the supplied closed set. -/
def closedGraph {B M : ℕ} {C : ℕ → Prop} (h : ClosedAnchors B M C) :
    SimpleGraph {x // C x} :=
  graphOf (ClosedEdge h)

instance {B M : ℕ} {C : ℕ → Prop} (h : ClosedAnchors B M C) :
    DecidableRel (closedGraph h).Adj := by
  unfold closedGraph
  infer_instance

private theorem ordinary_reaches {B M : ℕ} {C : ℕ → Prop} (h : ClosedAnchors B M C)
    {x : ℕ} (hx : C x) :
    (closedGraph h).Reachable ⟨x, hx⟩ ⟨shortcutStep x, h.advance hx⟩ := by
  apply reaches_edge (E := ClosedEdge h)
  left
  change shortcutStep (value (point h hx)) = value (point h (h.advance hx))
  rw [point_value, point_value]

private theorem iterate_reaches {B M : ℕ} {C : ℕ → Prop} (h : ClosedAnchors B M C)
    {x : ℕ} (hx : C x) (j : ℕ) :
    ∃ hj : C (shortcutStep^[j] x),
      (closedGraph h).Reachable ⟨x, hx⟩ ⟨shortcutStep^[j] x, hj⟩ := by
  induction j with
  | zero => exact ⟨hx, SimpleGraph.Reachable.refl _⟩
  | succ j ih =>
    rw [iterate_succ_apply']
    obtain ⟨hj, reach⟩ := ih
    exact ⟨h.advance hj, reach.trans (ordinary_reaches h hj)⟩

/-- Extend the bounded component label along every incoming ordinary orbit. -/
private def Label {B M : ℕ} {C : ℕ → Prop} (h : ClosedAnchors B M C)
    (a : {x // C x}) (x : ℕ) : Prop :=
  ∃ j, ∃ hx : C (shortcutStep^[j] x),
    (closedGraph h).Reachable a ⟨shortcutStep^[j] x, hx⟩

private theorem label_at {B M : ℕ} {C : ℕ → Prop} (h : ClosedAnchors B M C)
    {a : {x // C x}} {x : ℕ} (hx : C x) :
    Label h a x ↔ (closedGraph h).Reachable a ⟨x, hx⟩ := by
  constructor
  · rintro ⟨j, _, reach⟩
    obtain ⟨_, path⟩ := iterate_reaches h hx j
    exact reach.trans path.symm
  · intro reach
    exact ⟨0, hx, reach⟩

private theorem label_invariant {B M : ℕ} {C : ℕ → Prop} (h : ClosedAnchors B M C)
    (a : {x // C x}) (x : ℕ) : Label h a x ↔ Label h a (shortcutStep x) := by
  constructor
  · rintro ⟨j, hj, reach⟩
    cases j with
    | zero => exact ⟨0, h.advance hj, reach.trans (ordinary_reaches h hj)⟩
    | succ j =>
      rw [iterate_succ_apply] at hj
      exact ⟨j, hj, reach⟩
  · rintro ⟨j, hj, reach⟩
    have hk : C (shortcutStep^[j + 1] x) := by rwa [iterate_succ_apply]
    exact ⟨j + 1, hk, reach⟩

private theorem label_edge {B M : ℕ} {C : ℕ → Prop} (h : ClosedAnchors B M C)
    {a : {x // C x}} {x y : ℕ} (hx : C x) (hy : C y)
    (edge : Special B (point h hx) (point h hy)) : Label h a x ↔ Label h a y := by
  rw [label_at h hx, label_at h hy]
  have path : (closedGraph h).Reachable ⟨x, hx⟩ ⟨y, hy⟩ :=
    reaches_edge (E := ClosedEdge h) (Or.inr edge)
  exact ⟨fun start => start.trans path, fun finish => finish.trans path.symm⟩

private theorem path_preserves_label {B M N : ℕ} {C : ℕ → Prop}
    (h : ClosedAnchors B M C) (a : {x // C x}) {x y : ℕ}
    (path : OriginalFinitePathCompleteness.Path B N x y) : Label h a x ↔ Label h a y := by
  induction path with
  | refl => exact Iff.rfl
  | ordinary x _ _ _ => exact label_invariant h a x
  | earlier c hs hc cheap _ _ =>
    apply label_edge h (h.contains (.earlier_left hc hs cheap))
      (h.contains (.earlier_right hc hs cheap))
    unfold Special
    rw [point_value, point_value]
    exact Or.inl ⟨hs, cheap, rfl⟩
  | wallet y hy fee _ _ =>
    apply label_edge h (h.contains .one) (h.contains (.paid hy fee))
    unfold Special
    rw [point_value, point_value]
    exact Or.inr ⟨rfl, fee⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Any unrestricted derivation between vertices of the closed set can be
replaced by a path contained in the set. -/
theorem compress_connected {B M : ℕ} {C : ℕ → Prop} (h : ClosedAnchors B M C)
    {x y : ℕ} (hx : C x) (hy : C y)
    (path : OriginalFinitePathCompleteness.Connected B x y) :
    (closedGraph h).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  obtain ⟨_, path⟩ := path
  apply (label_at h hy).mp
  exact (path_preserves_label h _ path).mp
    ((label_at h hx).mpr (SimpleGraph.Reachable.refl _))

private theorem lift_reachable {B M : ℕ} {C : ℕ → Prop}
    (h : ClosedAnchors B M C) {x y : {x // C x}}
    (path : (closedGraph h).Reachable x y) :
    (boundedGraph B M).Reachable (point h x.property) (point h y.property) := by
  apply map_reachable (fun z : {x // C x} => point h z.property) _ path
  intro a b edge
  change a ≠ b ∧ (ClosedEdge h a b ∨ ClosedEdge h b a) at edge
  rcases edge.2 with forward | backward
  · exact reaches_edge (E := fun a b => Ordinary a b ∨ Special B a b) forward
  · exact (reaches_edge (E := fun a b => Ordinary a b ∨ Special B a b) backward).symm

/-- The two queried anchors lie in the same component of the closed set. -/
def ClosedJoin {B M : ℕ} {C : ℕ → Prop} (h : ClosedAnchors B M C) : Prop :=
  (closedGraph h).Reachable ⟨B, h.contains .parent⟩ ⟨upper B, h.contains .top⟩

instance {B M : ℕ} (s : Finset ℕ) (h : ClosedAnchors B M (· ∈ s)) :
    Decidable (ClosedJoin h) := by
  unfold ClosedJoin
  infer_instance

/-- Reachability inside the closed set decides the literal callback with the
original Below. For a listed finite set, this needs only its listed vertices. -/
theorem callback_iff_closed_join {B M : ℕ} {C : ℕ → Prop} (h : ClosedAnchors B M C)
    (sB : TriplingMersenneSupport.S B) :
    (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      TriplingAgreementBelowWith V P B → Q P B) ↔ ClosedJoin h := by
  constructor
  · intro callback
    have hB := h.contains (.parent : Anchor B B)
    have path := (OriginalFinitePathCompleteness.callback_iff_finite_path (h.bounds hB).1 sB).mp
      callback
    exact compress_connected h hB (h.contains .top) path
  · intro joined P hp below
    apply join_implies_comparison hp sB below
    have hB := h.contains (.parent : Anchor B B)
    have hU := h.contains (.top : Anchor B (upper B))
    exact ⟨point h hB, point h hU, point_value h hB, point_value h hU,
      lift_reachable h joined⟩

/-- The maximum of the closed set also gives an exact height for the original
bounded graph if that graph is preferred. -/
theorem callback_iff_join {B M : ℕ} {C : ℕ → Prop} (h : ClosedAnchors B M C)
    (sB : TriplingMersenneSupport.S B) :
    (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      TriplingAgreementBelowWith V P B → Q P B) ↔ Join B M := by
  constructor
  · intro callback
    have hB := h.contains (.parent : Anchor B B)
    have hU := h.contains (.top : Anchor B (upper B))
    exact ⟨point h hB, point h hU, point_value h hB, point_value h hU,
      lift_reachable h ((callback_iff_closed_join h sB).mp callback)⟩
  · intro joined P hp below
    exact join_implies_comparison hp sB below joined

private theorem anchor_pos {B x : ℕ} (hB : 0 < B) (hx : Anchor B x) : 0 < x := by
  cases hx <;> (try dsimp only [upper] at *) <;> omega

private theorem anchor_bound {B x : ℕ} (hx : Anchor B x) : x ≤ 9 * B + 1 := by
  cases hx <;> (try dsimp only [upper] at *) <;> omega

private theorem shortcut_pos {x : ℕ} (hx : 0 < x) : 0 < shortcutStep x := by
  change 0 < if Even x then x / 2 else (3 * x + 1) / 2
  split
  · rename_i he
    have h := Nat.even_iff.mp he
    omega
  · omega

private theorem iterate_pos {x : ℕ} (hx : 0 < x) (j : ℕ) : 0 < shortcutStep^[j] x := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [iterate_succ_apply']
    exact shortcut_pos ih

/-- Separate orbit bounds on a finite set of anchors combine into one cap. -/
private theorem uniform_bound {A : ℕ → Prop}
    (receipt : ∀ x, A x → ∃ m, ∀ j, shortcutStep^[j] x ≤ m) (limit : ℕ) :
    ∃ M, ∀ x, x < limit → A x → ∀ j, shortcutStep^[j] x ≤ M := by
  classical
  induction limit with
  | zero => exact ⟨0, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ limit ih =>
    obtain ⟨M, bound⟩ := ih
    by_cases at_end : A limit
    · obtain ⟨m, local_bound⟩ := receipt limit at_end
      refine ⟨max M m, fun x hx ha j => ?_⟩
      by_cases eq : x = limit
      · subst x
        exact (local_bound j).trans (Nat.le_max_right _ _)
      · exact (bound x (by omega) ha j).trans (Nat.le_max_left _ _)
    · exact ⟨M, fun x hx ha j =>
        bound x (by have ne : x ≠ limit := fun eq => at_end (eq ▸ ha); omega) ha j⟩

/-- Bounded forward orbits of the anchors suffice to produce a closed set. Its
members are exactly the points reached by advancing some anchor. -/
theorem closed_of_orbit_bounds {B : ℕ} (hB : 0 < B)
    (receipt : ∀ x, Anchor B x → ∃ m, ∀ j, shortcutStep^[j] x ≤ m) :
    ∃ M, ClosedAnchors B M (fun n => ∃ x, Anchor B x ∧ ∃ j, shortcutStep^[j] x = n) := by
  obtain ⟨M, bound⟩ := uniform_bound receipt (9 * B + 2)
  refine ⟨M, ?_⟩
  constructor
  · rintro n ⟨x, hx, j, rfl⟩
    have cap := anchor_bound hx
    exact ⟨iterate_pos (anchor_pos hB hx) j, bound x (by omega) hx j⟩
  · rintro n ⟨x, hx, j, rfl⟩
    exact ⟨x, hx, j + 1, iterate_succ_apply' _ _ _⟩
  · intro x hx
    exact ⟨x, hx, 0, rfl⟩

/-- One parent-specific height obtained from the anchor receipts suffices for
every predicate in the original callback at that parent. -/
theorem callback_iff_join_of_orbit_bounds {B : ℕ} (hB : 0 < B)
    (sB : TriplingMersenneSupport.S B)
    (receipt : ∀ x, Anchor B x → ∃ m, ∀ j, shortcutStep^[j] x ≤ m) :
    ∃ M, ((∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      TriplingAgreementBelowWith V P B → Q P B) ↔ Join B M) := by
  obtain ⟨M, closed⟩ := closed_of_orbit_bounds hB receipt
  exact ⟨M, callback_iff_join closed sB⟩

/-- A finite repeat receipt at each anchor suffices to obtain the exact
height. The repeat may occur in any cycle. -/
theorem callback_iff_join_of_repeats {B : ℕ} (hB : 0 < B)
    (sB : TriplingMersenneSupport.S B)
    (receipt : ∀ x, Anchor B x → ∃ i j : ℕ, i < j ∧ shortcutStep^[i] x = shortcutStep^[j] x) :
    ∃ M, ((∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      TriplingAgreementBelowWith V P B → Q P B) ↔ Join B M) := by
  apply callback_iff_join_of_orbit_bounds hB sB
  intro x hx
  obtain ⟨i, j, before, same⟩ := receipt x hx
  exact orbit_bounded_of_repeat before same

#print axioms compress_connected
#print axioms callback_iff_closed_join
#print axioms callback_iff_join
#print axioms closed_of_orbit_bounds
#print axioms callback_iff_join_of_orbit_bounds
#print axioms callback_iff_join_of_repeats

end CollatzConjecture.OriginalAnchorHeight
