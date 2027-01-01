import Mathlib

/-! Elimination of the extra identifications in n-c8c82fa1ec §4.
The rule parameters include the original guards. Only the vertices
appearing in the derivation are projected. -/
namespace CollatzConjecture.S46ClassProjection
set_option maxHeartbeats 4000000

structure Classes (X I : Type) where
  F : X → X → Prop
  eqv : Equivalence F
  D : I → X → Prop
  root : I → X
  unique : ∀ {i j x}, D i x → D j x → i = j
  closed : ∀ {i x y}, D i x → F x y → D i y
  outside : ∀ i j, ¬D i (root j)

namespace Classes
variable {X I : Type} (C : Classes X I)

/-- Only saturation is needed. A moved set can even be a union of classes. -/
noncomputable def project (x : X) : X := by
  classical
  exact if h : ∃ i, C.D i x then C.root (Classical.choose h) else x

variable {C} {x y : X} {i : I}

theorem moved (h : C.D i x) : C.project x = C.root i := by
  classical
  have ex : ∃ j, C.D j x := ⟨i,h⟩
  unfold project
  rw [dif_pos ex,C.unique (Classical.choose_spec ex) h]

theorem fixed (h : ¬∃ j, C.D j x) : C.project x = x := by
  classical
  unfold project
  rw [dif_neg h]

theorem root_fixed (C : Classes X I) (j : I) : C.project (C.root j) = C.root j :=
  fixed (fun ⟨i,h⟩ => C.outside i j h)

inductive Joint (C : Classes X I) : X → X → Prop where
  | base {a b} : C.F a b → Joint C a b
  | attach {j a} : C.D j a → Joint C a (C.root j)
  | rev {a b} : Joint C a b → Joint C b a
  | join {a b z} : Joint C a b → Joint C b z → Joint C a z

theorem to_project (C : Classes X I) (a : X) : C.Joint a (C.project a) := by
  classical
  by_cases ex : ∃ j, C.D j a
  · obtain ⟨j,h⟩ := ex
    rw [moved h]
    exact .attach h
  rw [fixed ex]
  exact .base (C.eqv.refl a)

theorem respect (h : C.F x y) : C.F (C.project x) (C.project y) := by
  classical
  by_cases ex : ∃ j, C.D j x
  · obtain ⟨j,hx⟩ := ex
    rw [moved hx,moved (C.closed hx h)]
    exact C.eqv.refl _
  have none : ¬∃ j, C.D j y := fun ⟨j,hy⟩ => ex ⟨j,C.closed hy (C.eqv.symm h)⟩
  rw [fixed ex,fixed none]
  exact h

theorem joint_iff : C.Joint x y ↔ C.F (C.project x) (C.project y) := by
  constructor
  · intro j
    induction j with
    | base h => exact respect h
    | attach h =>
      rw [moved h,root_fixed]
      exact C.eqv.refl _
    | rev _ ih => exact C.eqv.symm ih
    | join _ _ a b => exact C.eqv.trans a b
  intro h
  exact .join (C.to_project x) (.join (.base h) (.rev (C.to_project y)))

/-- The guarded rules are indexed by their original vertices. In particular
a numeric bound on u in a rule is never retested on p u. -/
inductive Derive (R : X → X → Prop) (p : X → X)
    (seed : X → Prop) (one : X → X → Prop) (two : X → X → X → Prop) : X → Prop where
  | start {a} : seed a → Derive R p seed one two (p a)
  | move {a b} : Derive R p seed one two a → R a b → Derive R p seed one two b
  | unary {a b} : one a b → Derive R p seed one two (p a) → Derive R p seed one two (p b)
  | binary {a b z} : two a b z → Derive R p seed one two (p a) →
      Derive R p seed one two (p b) → Derive R p seed one two (p z)

variable {seed : X → Prop} {one : X → X → Prop} {two : X → X → X → Prop}

theorem lift_derivation (h : Derive C.F C.project seed one two x) :
    Derive C.Joint id seed one two x := by
  induction h with
  | @start a s => exact .move (.start s) (C.to_project a)
  | move _ e ih => exact .move ih (.base e)
  | @unary a b rule _ ih =>
    exact .move (.unary rule (.move ih (.rev (C.to_project a)))) (C.to_project b)
  | @binary a b z rule _ _ ha hb =>
    exact .move (.binary rule (.move ha (.rev (C.to_project a)))
      (.move hb (.rev (C.to_project b)))) (C.to_project z)

theorem derive_iff :
    Derive C.Joint id seed one two x ↔ Derive C.F C.project seed one two (C.project x) := by
  constructor
  · intro h
    induction h with
    | start s => exact .start s
    | move _ e ih => exact .move ih (joint_iff.mp e)
    | unary rule _ ih => exact .unary rule ih
    | binary rule _ _ ha hb => exact .binary rule ha hb
  intro h
  exact .move (lift_derivation h) (.rev (C.to_project x))

#print axioms joint_iff
#print axioms derive_iff
end Classes
end CollatzConjecture.S46ClassProjection
