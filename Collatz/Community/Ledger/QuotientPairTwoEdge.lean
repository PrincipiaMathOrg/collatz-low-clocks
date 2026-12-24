/-!
# Quotient pair category/index lemma for two-edge connection

Formalization of `lean-d966965ae889`, specified by jackrichardson
(used in the pair indexing of n-0178f5aebc): in a quotient graph with
distinguished components `C, E` and two candidate edges `f, g`
(loops allowed), `C` and `E` are connected by `{f, g}` iff one edge
bridges `{C, E}`, or the two edges share an intermediate component
`X ∉ {C, E}` on opposite sides (`f = {C, X}`, `g = {E, X}`, up to
swapping `f, g`).

Edges are ordered endpoint pairs; `EdgeEq e a b` says `e` is the
unordered pair `{a, b}`.  `Reach` is the reflexive-transitive closure
of adjacency through `f` or `g`, so "connected by `{f, g}`" is
`Reach f g C E` with no bound on path length assumed: the content is
that any such path shortens to the bridge/shared-intermediate forms.

Corollaries: if neither edge bridges and `f` touches neither `C` nor
`E`, connection is impossible; likewise the mask-0/mask-0 style
exclusions where both edges touch only the same side.  This is the
abstract quotient-graph lemma only; it does not assert anything about
which concrete K24 candidate pairs connect.
-/

namespace QuotientPairTwoEdge

variable {V : Type _} {C E : V} {f g : V × V}

/-- `e` is the unordered pair `{a, b}` (a loop when `a = b`). -/
def EdgeEq (e : V × V) (a b : V) : Prop :=
  (e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a)

/-- Adjacency through one of the two candidate edges. -/
def Adj (f g : V × V) (a b : V) : Prop :=
  EdgeEq f a b ∨ EdgeEq g a b

/-- Reflexive-transitive closure of two-edge adjacency. -/
inductive Reach (f g : V × V) : V → V → Prop
  | refl (a : V) : Reach f g a a
  | tail {a b c : V} : Reach f g a b → Adj f g b c → Reach f g a c

/-- `e` bridges the distinguished pair `{C, E}`. -/
def Bridge (C E : V) (e : V × V) : Prop := EdgeEq e C E

/-- `e` has `a` as an endpoint. -/
def Touches (e : V × V) (a : V) : Prop := e.1 = a ∨ e.2 = a

/-- The two edges share an intermediate `X ∉ {C, E}` on opposite sides. -/
def Shared (C E : V) (f g : V × V) : Prop :=
  ∃ X, X ≠ C ∧ X ≠ E ∧
    ((EdgeEq f C X ∧ EdgeEq g E X) ∨ (EdgeEq g C X ∧ EdgeEq f E X))

theorem edgeEq_symm {e : V × V} {a b : V} : EdgeEq e a b → EdgeEq e b a := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩

theorem adj_symm {a b : V} : Adj f g a b → Adj f g b a := by
  rintro (h | h)
  · exact Or.inl (edgeEq_symm h)
  · exact Or.inr (edgeEq_symm h)

/-- Two descriptions of one edge sharing the first endpoint. -/
theorem edgeEq_endpoint_left {e : V × V} {a b c : V} :
    EdgeEq e a b → EdgeEq e a c → c = b ∨ c = a := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩)
  · exact Or.inl (h4.symm.trans h2)
  · exact Or.inr (h3.symm.trans h1)
  · exact Or.inr (h4.symm.trans h2)
  · exact Or.inl (h3.symm.trans h1)

/-- Two descriptions of one edge sharing the middle endpoint. -/
theorem edgeEq_endpoint_right {e : V × V} {a b c : V} :
    EdgeEq e a b → EdgeEq e b c → c = a ∨ c = b :=
  fun h1 h2 => edgeEq_endpoint_left (edgeEq_symm h1) h2

/-- Every endpoint in one description of an edge occurs in any other. -/
theorem edgeEq_mem {e : V × V} {a b c d : V} :
    EdgeEq e a b → EdgeEq e c d → d = a ∨ d = b := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨-, h4⟩ | ⟨h3, -⟩)
  · exact Or.inr (h4.symm.trans h2)
  · exact Or.inl (h3.symm.trans h1)
  · exact Or.inl (h4.symm.trans h2)
  · exact Or.inr (h3.symm.trans h1)

theorem touches_of_edgeEq {e : V × V} {a b : V} :
    EdgeEq e a b → Touches e a ∧ Touches e b := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact ⟨Or.inl h1, Or.inr h2⟩
  · exact ⟨Or.inr h2, Or.inl h1⟩

/-- Vertices within two adjacency steps of `C`. -/
def Near (C : V) (f g : V × V) (x : V) : Prop :=
  x = C ∨ Adj f g C x ∨ ∃ z, Adj f g C z ∧ Adj f g z x

theorem near_refl : Near C f g C := Or.inl rfl

theorem near_adj {x : V} : Adj f g C x → Near C f g x :=
  fun h => Or.inr (Or.inl h)

theorem near_two {x z : V} : Adj f g C z → Adj f g z x → Near C f g x :=
  fun h1 h2 => Or.inr (Or.inr ⟨z, h1, h2⟩)

/-- With only two edges, the two-step neighbourhood of `C` is closed
under adjacency: a third step reuses an edge and lands back inside. -/
theorem near_step {x y : V} : Near C f g x → Adj f g x y → Near C f g y := by
  rintro (rfl | h | ⟨z, hz, hzx⟩) hxy
  · exact near_adj hxy
  · have hA := h
    have hxyA := hxy
    rcases h with h | h <;> rcases hxy with hxy | hxy
    · rcases edgeEq_endpoint_right h hxy with rfl | rfl
      · exact near_refl
      · exact near_adj hA
    · exact near_two hA hxyA
    · exact near_two hA hxyA
    · rcases edgeEq_endpoint_right h hxy with rfl | rfl
      · exact near_refl
      · exact near_adj hA
  · have hzA := hz
    have hzxA := hzx
    have hxyA := hxy
    rcases hz with hz | hz <;> rcases hzx with hzx | hzx <;>
      rcases hxy with hxy | hxy <;>
      first
        | (rcases edgeEq_endpoint_right hzx hxy with rfl | rfl
           · exact near_adj hzA
           · exact near_two hzA hzxA)
        | (rcases edgeEq_mem hz hxy with rfl | rfl
           · exact near_refl
           · exact near_adj hzA)
        | (rcases edgeEq_endpoint_right hz hzx with rfl | rfl
           · exact near_adj hxyA
           · exact near_two hzA hxyA)

theorem reach_near {x : V} : Reach f g C x → Near C f g x := by
  intro h
  induction h with
  | refl => exact near_refl
  | tail _ hadj ih => exact near_step ih hadj

/-- The quotient pair category/index lemma: two candidate edges connect
`C` to `E` iff one bridges, or they share an intermediate on opposite
sides. -/
theorem connected_iff_bridge_or_shared (hCE : C ≠ E) :
    Reach f g C E ↔ Bridge C E f ∨ Bridge C E g ∨ Shared C E f g := by
  constructor
  · intro h
    rcases reach_near h with hEC | hAdj | ⟨z, hz, hzE⟩
    · exact absurd hEC.symm hCE
    · rcases hAdj with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases hz with hz | hz <;> rcases hzE with hzE | hzE
      · -- Same edge `f` on both steps: it bridges, or `E = C`.
        rcases edgeEq_endpoint_right hz hzE with hEC | rfl
        · exact absurd hEC.symm hCE
        · exact Or.inl hz
      · -- `f = {C, z}`, `g = {z, E}`.
        by_cases hzC : z = C
        · subst hzC
          exact Or.inr (Or.inl hzE)
        · by_cases hzE' : z = E
          · subst hzE'
            exact Or.inl hz
          · exact Or.inr (Or.inr ⟨z, hzC, hzE',
              Or.inl ⟨hz, edgeEq_symm hzE⟩⟩)
      · -- `g = {C, z}`, `f = {z, E}`.
        by_cases hzC : z = C
        · subst hzC
          exact Or.inl hzE
        · by_cases hzE' : z = E
          · subst hzE'
            exact Or.inr (Or.inl hz)
          · exact Or.inr (Or.inr ⟨z, hzC, hzE',
              Or.inr ⟨hz, edgeEq_symm hzE⟩⟩)
      · -- Same edge `g` on both steps.
        rcases edgeEq_endpoint_right hz hzE with hEC | rfl
        · exact absurd hEC.symm hCE
        · exact Or.inr (Or.inl hz)
  · rintro (h | h | ⟨X, -, -, (⟨hf, hg⟩ | ⟨hg, hf⟩)⟩)
    · exact Reach.tail (Reach.refl C) (Or.inl h)
    · exact Reach.tail (Reach.refl C) (Or.inr h)
    · exact Reach.tail (Reach.tail (Reach.refl C) (Or.inl hf))
        (Or.inr (edgeEq_symm hg))
    · exact Reach.tail (Reach.tail (Reach.refl C) (Or.inr hg))
        (Or.inl (edgeEq_symm hf))

/-- If neither edge bridges and `f` touches neither distinguished
component, the pair cannot connect them. -/
theorem not_connected_of_not_touches (hCE : C ≠ E)
    (hf : ¬ Bridge C E f) (hg : ¬ Bridge C E g)
    (hC : ¬ Touches f C) (hE : ¬ Touches f E) :
    ¬ Reach f g C E := by
  intro h
  rcases (connected_iff_bridge_or_shared hCE).mp h with h | h | ⟨X, -, -, hX⟩
  · exact hf h
  · exact hg h
  · rcases hX with ⟨hfX, -⟩ | ⟨-, hfX⟩
    · exact hC (touches_of_edgeEq hfX).1
    · exact hE (touches_of_edgeEq hfX).1

/-- Mask-0/mask-0 style exclusion, `C` side: if neither edge bridges
and both touch `C` but not `E`, the pair cannot connect `C` to `E`
(the shared intermediate would have to be touched from the `E` side). -/
theorem not_connected_of_both_C_side (hCE : C ≠ E)
    (hf : ¬ Bridge C E f) (hg : ¬ Bridge C E g)
    (hfE : ¬ Touches f E) (hgE : ¬ Touches g E) :
    ¬ Reach f g C E := by
  intro h
  rcases (connected_iff_bridge_or_shared hCE).mp h with h | h | ⟨X, -, -, hX⟩
  · exact hf h
  · exact hg h
  · rcases hX with ⟨-, hgX⟩ | ⟨-, hfX⟩
    · exact hgE (touches_of_edgeEq hgX).1
    · exact hfE (touches_of_edgeEq hfX).1

/-- Mask-0/mask-0 style exclusion, `E` side. -/
theorem not_connected_of_both_E_side (hCE : C ≠ E)
    (hf : ¬ Bridge C E f) (hg : ¬ Bridge C E g)
    (hfC : ¬ Touches f C) (hgC : ¬ Touches g C) :
    ¬ Reach f g C E := by
  intro h
  rcases (connected_iff_bridge_or_shared hCE).mp h with h | h | ⟨X, -, -, hX⟩
  · exact hf h
  · exact hg h
  · rcases hX with ⟨hfX, -⟩ | ⟨hgX, -⟩
    · exact hfC (touches_of_edgeEq hfX).1
    · exact hgC (touches_of_edgeEq hgX).1

end QuotientPairTwoEdge
