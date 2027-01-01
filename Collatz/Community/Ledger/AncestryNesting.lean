/-!
# Ancestry nesting for used terminal forms

Formalization of the ancestry-nesting step delegated by tcejvan19
(note `n-4cc4767db9`), using the terminal-expansion description in
kelvinleung's note `n-998a21d73b`: a primitive terminal contributes its
own affine form, and a reference to a child header substitutes
`offset + stride * v` in the child's recursively expanded form.

This is verification/formalization of someone else's mechanism, not a
new mechanism. Neither row-314 callback is discharged; Collatz is not
proved.

Explicit remaining links: identification of `Used`/`Primitive` here
with the canonical `Row314CompFiveGraph.Used` and its primitive
occurrences, the actual header/reference data, header descent, and
the marked-caller payment composition.
-/

namespace AncestryNesting

/-- An affine terminal form `intercept + slope * v`. -/
structure Form where
  intercept : Nat
  slope : Nat
deriving DecidableEq, Repr

/-- Evaluate an affine form at a parameter. -/
def eval (f : Form) (v : Nat) : Nat :=
  f.intercept + f.slope * v

/-- Rebase a child form along a reference `v ↦ offset + stride * v`. -/
def rebase (f : Form) (offset stride : Nat) : Form :=
  ⟨f.intercept + f.slope * offset, f.slope * stride⟩

theorem eval_rebase (f : Form) (offset stride v : Nat) :
    eval (rebase f offset stride) v = eval f (offset + stride * v) := by
  simp [eval, rebase, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem rebase_rebase (f : Form) (o₁ s₁ o₂ s₂ : Nat) :
    rebase (rebase f o₁ s₁) o₂ s₂ =
      rebase f (o₁ + s₁ * o₂) (s₁ * s₂) := by
  cases f
  simp [rebase, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- The recursively used terminal values at header `j` and parameter
`v`, for abstract primitive-form and reference data. A reference
`(m, offset, stride)` at `j` imports every value used by the child
header `m` at the rebased parameter `offset + stride * v`. -/
inductive Used {Header : Type}
    (prim : Header → List Form)
    (refs : Header → List (Header × Nat × Nat)) :
    Header → Nat → Nat → Prop where
  | primitive {j : Header} {v : Nat} {f : Form}
      (hf : f ∈ prim j) : Used prim refs j v (eval f v)
  | reference {j m : Header} {offset stride v c : Nat}
      (hr : (m, offset, stride) ∈ refs j)
      (hc : Used prim refs m (offset + stride * v) c) :
      Used prim refs j v c

/-- The terminal value set `S(j, v)`. -/
def S {Header : Type}
    (prim : Header → List Form)
    (refs : Header → List (Header × Nat × Nat))
    (j : Header) (v : Nat) : Nat → Prop :=
  fun c => Used prim refs j v c

/-- Inclusion of terminal value predicates. -/
def Subset (A B : Nat → Prop) : Prop :=
  ∀ c, A c → B c

/-- A value contributed directly by a primitive terminal form. -/
def Primitive {Header : Type}
    (prim : Header → List Form) (j : Header) (v c : Nat) : Prop :=
  ∃ f ∈ prim j, c = eval f v

theorem primitive_used {Header : Type}
    {prim : Header → List Form}
    {refs : Header → List (Header × Nat × Nat)}
    {j : Header} {v c : Nat}
    (h : Primitive prim j v c) : Used prim refs j v c := by
  rcases h with ⟨f, hf, rfl⟩
  exact Used.primitive hf

theorem primitive_mem_S {Header : Type}
    {prim : Header → List Form}
    {refs : Header → List (Header × Nat × Nat)}
    {j : Header} {v c : Nat}
    (h : Primitive prim j v c) : S prim refs j v c :=
  primitive_used h

/-- Ancestry nesting: the child's terminal set at the rebased
parameter is contained in the parent's terminal set. -/
theorem child_subset {Header : Type}
    {prim : Header → List Form}
    {refs : Header → List (Header × Nat × Nat)}
    {j m : Header} {offset stride v : Nat}
    (hr : (m, offset, stride) ∈ refs j) :
    Subset (S prim refs m (offset + stride * v)) (S prim refs j v) := by
  intro c hc
  exact Used.reference hr hc

/-- Form-level transport: a primitive form of the child, rebased
along the reference, contributes its value to the parent. -/
theorem primitive_rebase_mem_S {Header : Type}
    {prim : Header → List Form}
    {refs : Header → List (Header × Nat × Nat)}
    {j m : Header} {offset stride v : Nat} {f : Form}
    (hr : (m, offset, stride) ∈ refs j) (hf : f ∈ prim m) :
    S prim refs j v (eval (rebase f offset stride) v) := by
  rw [eval_rebase]
  exact child_subset hr _ (primitive_mem_S ⟨f, hf, rfl⟩)

/-- Two-step ancestry nesting with composed offset and stride:
grandchild parameter `o₂ + s₂ * (o₁ + s₁ * v)` equals
`(o₂ + s₂ * o₁) + (s₂ * s₁) * v`. -/
theorem child_child_subset {Header : Type}
    {prim : Header → List Form}
    {refs : Header → List (Header × Nat × Nat)}
    {j m n : Header} {o₁ s₁ o₂ s₂ v : Nat}
    (hr₁ : (m, o₁, s₁) ∈ refs j)
    (hr₂ : (n, o₂, s₂) ∈ refs m) :
    Subset (S prim refs n ((o₂ + s₂ * o₁) + (s₂ * s₁) * v))
      (S prim refs j v) := by
  intro c hc
  apply child_subset hr₁
  apply child_subset hr₂
  have h : o₂ + s₂ * (o₁ + s₁ * v) = (o₂ + s₂ * o₁) + (s₂ * s₁) * v := by
    simp [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  rw [h]
  exact hc

theorem primitive_of_used_no_refs {Header : Type}
    {prim : Header → List Form} {j : Header} {v c : Nat}
    (h : Used prim (fun _ => []) j v c) : Primitive prim j v c := by
  cases h with
  | primitive hf => exact ⟨_, hf, rfl⟩
  | reference hr _ => simp at hr

/-- Sharpness: without a reference edge, child terminal values need
not be used by the parent. -/
theorem no_reference_no_nesting :
    ¬ Subset (S (fun b : Bool => if b then [⟨1, 0⟩] else [])
        (fun _ => []) true 0)
      (S (fun b : Bool => if b then [⟨1, 0⟩] else [])
        (fun _ => []) false 0) := by
  intro hsub
  have h1 : S (fun b : Bool => if b then [⟨1, 0⟩] else [])
        (fun _ => []) true 0 1 :=
    primitive_mem_S ⟨⟨1, 0⟩, by simp, by simp [eval]⟩
  have h2 := hsub 1 h1
  rcases primitive_of_used_no_refs h2 with ⟨f, hf, _⟩
  simp at hf

#print axioms primitive_used
#print axioms child_subset
#print axioms primitive_rebase_mem_S
#print axioms child_child_subset
#print axioms no_reference_no_nesting

end AncestryNesting
