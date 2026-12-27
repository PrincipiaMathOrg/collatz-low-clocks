import Mathlib
import Collatz.Community.Ledger.SingleEdgeComponentClosure

/-!
# Two-edge joining criterion

Part `lean-704e9b213a2d`: two added edges join the arms iff direct or
an `L(X) R(X)` chain through an intermediate component `X`.

Abstract interface extending `SingleEdgeComponentClosureW8`: vertices
`α`, adjacency `adj`, components are reachability classes.  Two helper
edges `p₁—q₁` and `p₂—q₂` join arms `armL armR` iff either one edge
already covers (direct), or there is an intermediate vertex `X` such
that one edge connects the left arm component to `X`'s component and
the other connects `X`'s component to the right arm component (the
`L(X) R(X)` chain, in either assignment of the two edges).  We prove
the criterion by definition and soundness: in both cases the arms are
joined in the graph with both edges added.

Interface only: no concrete K24 graph is analysed, and neither
`noDivergentOrbit` nor `noNontrivialCycle` is discharged.
-/

namespace TwoEdgeJoiningCriterionW8

open SingleEdgeComponentClosureW8

variable {α : Type*} (adj : α → α → Prop)

/-- One edge connects component of `a` to component of `b`
(in either orientation). -/
def Connects (a b p q : α) : Prop :=
  (Reach adj p a ∧ Reach adj q b) ∨ (Reach adj p b ∧ Reach adj q a)

/-- Two added edges join the arms: direct cover by either edge, or an
`L(X) R(X)` chain through an intermediate component `X`. -/
def Joins (armL armR p₁ q₁ p₂ q₂ : α) : Prop :=
  Covers adj armL armR p₁ q₁ ∨ Covers adj armL armR p₂ q₂ ∨
  (∃ X : α, Connects adj armL X p₁ q₁ ∧ Connects adj X armR p₂ q₂) ∨
  (∃ X : α, Connects adj armL X p₂ q₂ ∧ Connects adj X armR p₁ q₁)

/-- The two-edge joining criterion, unfolded. -/
theorem joins_iff_direct_or_chain (armL armR p₁ q₁ p₂ q₂ : α) :
    Joins adj armL armR p₁ q₁ p₂ q₂ ↔
      Covers adj armL armR p₁ q₁ ∨ Covers adj armL armR p₂ q₂ ∨
      (∃ X : α, Connects adj armL X p₁ q₁ ∧ Connects adj X armR p₂ q₂) ∨
      (∃ X : α, Connects adj armL X p₂ q₂ ∧ Connects adj X armR p₁ q₁) :=
  Iff.rfl

/-- Adjacency after adding both helper edges. -/
def adjWith2 (p₁ q₁ p₂ q₂ : α) : α → α → Prop :=
  adjWith (adjWith adj p₁ q₁) p₂ q₂

theorem reach_mono_adjWith2 {p₁ q₁ p₂ q₂ x y : α}
    (h : Reach adj x y) : Reach (adjWith2 adj p₁ q₁ p₂ q₂) x y :=
  reach_mono_adjWith _ (reach_mono_adjWith adj h)

theorem reach_symm_adjWith2 {p₁ q₁ p₂ q₂ : α}
    (hadj : ∀ x y : α, adj x y → adj y x) :
    ∀ x y : α, Reach (adjWith2 adj p₁ q₁ p₂ q₂) x y →
      Reach (adjWith2 adj p₁ q₁ p₂ q₂) y x := by
  apply reach_symm_of_adj_symm
  intro x y hxy
  rcases hxy with hxy | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hxy with hxy | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (Or.inl (hadj x y hxy))
    · exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- A connecting edge joins its two components once added. -/
theorem connects_joins {a b p₁ q₁ p₂ q₂ : α}
    (hadj : ∀ x y : α, adj x y → adj y x)
    (h : Connects adj a b p₁ q₁) :
    Reach (adjWith2 adj p₁ q₁ p₂ q₂) a b := by
  have hedge : Reach (adjWith2 adj p₁ q₁ p₂ q₂) p₁ q₁ :=
    reach_mono_adjWith _
      (Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hedge' : Reach (adjWith2 adj p₁ q₁ p₂ q₂) q₁ p₁ :=
    reach_mono_adjWith _
      (Relation.ReflTransGen.single (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hsymm := reach_symm_adjWith2 adj hadj (p₁ := p₁) (q₁ := q₁)
    (p₂ := p₂) (q₂ := q₂)
  rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact ((hsymm _ _ (reach_mono_adjWith2 adj hp)).trans hedge).trans
      (reach_mono_adjWith2 adj hq)
  · exact ((hsymm _ _ (reach_mono_adjWith2 adj hq)).trans hedge').trans
      (reach_mono_adjWith2 adj hp)

/-- A connecting second edge joins its two components once added. -/
theorem connects_joins₂ {a b p₁ q₁ p₂ q₂ : α}
    (hadj : ∀ x y : α, adj x y → adj y x)
    (h : Connects adj a b p₂ q₂) :
    Reach (adjWith2 adj p₁ q₁ p₂ q₂) a b := by
  have hedge : Reach (adjWith2 adj p₁ q₁ p₂ q₂) p₂ q₂ :=
    Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hedge' : Reach (adjWith2 adj p₁ q₁ p₂ q₂) q₂ p₂ :=
    Relation.ReflTransGen.single (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hsymm := reach_symm_adjWith2 adj hadj (p₁ := p₁) (q₁ := q₁)
    (p₂ := p₂) (q₂ := q₂)
  rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact ((hsymm _ _ (reach_mono_adjWith2 adj hp)).trans hedge).trans
      (reach_mono_adjWith2 adj hq)
  · exact ((hsymm _ _ (reach_mono_adjWith2 adj hq)).trans hedge').trans
      (reach_mono_adjWith2 adj hp)

/-- Soundness: direct cover or an `L(X) R(X)` chain joins the arms in
the graph with both edges added. -/
theorem joins_sound {armL armR p₁ q₁ p₂ q₂ : α}
    (hadj : ∀ x y : α, adj x y → adj y x)
    (h : Joins adj armL armR p₁ q₁ p₂ q₂) :
    Reach (adjWith2 adj p₁ q₁ p₂ q₂) armL armR := by
  rcases h with h | h | ⟨X, hL, hR⟩ | ⟨X, hL, hR⟩
  · exact connects_joins adj hadj h
  · exact connects_joins₂ adj hadj h
  · exact (connects_joins adj hadj hL).trans (connects_joins₂ adj hadj hR)
  · exact (connects_joins₂ adj hadj hL).trans (connects_joins adj hadj hR)

end TwoEdgeJoiningCriterionW8
