import Mathlib

/-!
# Label-cut separation exactness for reachability (abstract core)

Part `lean-5e6e2d016864`. For a directed graph abstracted by an edge
relation `E`, reachability has an exact label/cut formulation, which is
the combinatorial content behind reachability ILP separation:

* `s` does not reach `t` iff there is a label set containing `s`, not
  `t`, and closed under outgoing edges;
* equivalently, iff there is a Bool labeling with `s ↦ true`,
  `t ↦ false`, and no edge from a `true` label to a `false` label;
* equivalently in binary-variable form, iff there are `0/1` labels with
  `label s = 1`, `label t = 0`, and `label a ≤ label b` on every edge;
* dually, `s` reaches `t` iff every label set containing `s` but not
  `t` has a crossing edge.

No ray-29 graph, fractional separation, branch-and-cut bound, or
Collatz instantiation is claimed; those are separate inputs.
-/

namespace LabelCutSeparationExactness

variable {α : Type*} {E : α → α → Prop} {s t : α}

/-- Reachability in the directed graph `E`. -/
def Reachable (E : α → α → Prop) (s t : α) : Prop :=
  Relation.ReflTransGen E s t

/-- A label set separating `s` from `t` and closed under outgoing edges. -/
def ClosedCut (E : α → α → Prop) (s t : α) (S : Set α) : Prop :=
  s ∈ S ∧ t ∉ S ∧ ∀ a ∈ S, ∀ b, E a b → b ∈ S

/-- A Bool labeling separating `s` from `t` with no true-to-false edge. -/
def BoolSeparation (E : α → α → Prop) (s t : α) (label : α → Bool) : Prop :=
  label s = true ∧ label t = false ∧
    ∀ a b, E a b → label a = true → label b = true

/-- Binary-variable (ILP-style) separation: `0/1` labels, `s` labelled
`1`, `t` labelled `0`, labels nondecreasing along edges. -/
def BinarySeparation (E : α → α → Prop) (s t : α) (label : α → ℕ) : Prop :=
  (∀ a, label a = 0 ∨ label a = 1) ∧ label s = 1 ∧ label t = 0 ∧
    ∀ a b, E a b → label a ≤ label b

/-- A closed cut blocks reachability. -/
theorem not_reachable_of_closedCut {S : Set α}
    (hS : ClosedCut E s t S) : ¬ Reachable E s t := by
  obtain ⟨hs, ht, hclosed⟩ := hS
  intro hreach
  have hmem : ∀ x, Relation.ReflTransGen E s x → x ∈ S := by
    intro x hx
    induction hx with
    | refl => exact hs
    | tail _ hbc ih => exact hclosed _ ih _ hbc
  exact ht (hmem t hreach)

/-- If `s` does not reach `t`, the reachable set itself is a closed cut.
This is the exactness direction: separation loses nothing. -/
theorem exists_closedCut_of_not_reachable (h : ¬ Reachable E s t) :
    ∃ S : Set α, ClosedCut E s t S := by
  refine ⟨{x | Relation.ReflTransGen E s x}, Relation.ReflTransGen.refl, h, ?_⟩
  intro a ha b hab
  exact Relation.ReflTransGen.tail ha hab

/-- Reachability iff no closed cut separates `s` from `t`. -/
theorem reachable_iff_no_closedCut :
    Reachable E s t ↔ ¬ ∃ S : Set α, ClosedCut E s t S := by
  constructor
  · rintro hreach ⟨S, hS⟩
    exact not_reachable_of_closedCut hS hreach
  · intro h
    by_contra hreach
    exact h (exists_closedCut_of_not_reachable hreach)

/-- Dual crossing form: `s` reaches `t` iff every label set containing
`s` but not `t` has an outgoing crossing edge. -/
theorem reachable_iff_every_cut_crossed :
    Reachable E s t ↔
      ∀ S : Set α, s ∈ S → t ∉ S →
        ∃ a ∈ S, ∃ b ∉ S, E a b := by
  constructor
  · intro hreach S hs ht
    by_contra hcross
    push Not at hcross
    exact not_reachable_of_closedCut
      ⟨hs, ht, fun a ha b hab => by
        by_contra hb
        exact hcross a ha b hb hab⟩ hreach
  · intro hcross
    by_contra hreach
    obtain ⟨S, hs, ht, hclosed⟩ := exists_closedCut_of_not_reachable hreach
    obtain ⟨a, ha, b, hb, hab⟩ := hcross S hs ht
    exact hb (hclosed a ha b hab)

/-- No reachability iff a Bool labeling separates `s` from `t`. -/
theorem not_reachable_iff_boolSeparation :
    ¬ Reachable E s t ↔ ∃ label : α → Bool, BoolSeparation E s t label := by
  constructor
  · intro h
    classical
    refine ⟨fun x => if Relation.ReflTransGen E s x then true else false,
      if_pos Relation.ReflTransGen.refl, if_neg h, ?_⟩
    intro a b hab ha
    change (if Relation.ReflTransGen E s a then true else false) = true at ha
    show (if Relation.ReflTransGen E s b then true else false) = true
    by_cases hreach : Relation.ReflTransGen E s a
    · simp [Relation.ReflTransGen.tail hreach hab]
    · simp [hreach] at ha
  · rintro ⟨label, hs, ht, hmono⟩ hreach
    have hmem : ∀ x, Relation.ReflTransGen E s x → label x = true := by
      intro x hx
      induction hx with
      | refl => exact hs
      | tail _ hbc ih => exact hmono _ _ hbc ih
    rw [hmem t hreach] at ht
    simp at ht

/-- No reachability iff binary `0/1` labels separate `s` from `t` with
labels nondecreasing along edges: the ILP separation formulation is
exact, with no integrality gap at the reachability level. -/
theorem not_reachable_iff_binarySeparation :
    ¬ Reachable E s t ↔ ∃ label : α → ℕ, BinarySeparation E s t label := by
  constructor
  · intro h
    obtain ⟨label, hs, ht, hmono⟩ :=
      not_reachable_iff_boolSeparation.mp h
    refine ⟨fun a => if label a then 1 else 0, fun a => by
      by_cases ha : label a = true
      · simp [ha]
      · have hla : label a = false := by
          cases h : label a with
          | false => rfl
          | true => exact absurd h ha
        simp [hla],
      by simp [hs], by simp [ht], ?_⟩
    intro a b hab
    by_cases ha : label a = true
    · simp [ha, hmono a b hab ha]
    · have hla : label a = false := by
        cases h : label a with
        | false => rfl
        | true => exact absurd h ha
      simp [hla]
  · rintro ⟨label, h01, hs, ht, hmono⟩ hreach
    have hmem : ∀ x, Relation.ReflTransGen E s x → label x = 1 := by
      intro x hx
      induction hx with
      | refl => exact hs
      | @tail b c _ hbc ih =>
        have hle := hmono b c hbc
        rcases h01 c with h0 | h1
        · omega
        · exact h1
    rw [hmem t hreach] at ht
    exact one_ne_zero ht

/-- Summary of the exact separation equivalences. -/
theorem separation_exactness :
    (Reachable E s t ↔
      ∀ S : Set α, s ∈ S → t ∉ S → ∃ a ∈ S, ∃ b ∉ S, E a b) ∧
    (¬ Reachable E s t ↔ ∃ label : α → Bool, BoolSeparation E s t label) ∧
    (¬ Reachable E s t ↔ ∃ label : α → ℕ, BinarySeparation E s t label) :=
  ⟨reachable_iff_every_cut_crossed,
   not_reachable_iff_boolSeparation,
   not_reachable_iff_binarySeparation⟩

end LabelCutSeparationExactness
