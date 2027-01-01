/-!
# Induction on a measure and descent over families, with no imports

This file imports nothing, not even Mathlib, so a file that avoids Mathlib can import it and
still avoid Mathlib.

Use it when a proof has the shape "every parameter is paid outright, or its goal follows from
the goal at a parameter of strictly smaller measure". That shape is strong induction on the
measure; no base case has to be named, because a parameter of minimal measure cannot reduce.

| situation | lemma |
| --- | --- |
| goal at `b` from the goal at every point of smaller rank, on a domain `D` | `rank_induction` |
| the same on the whole type | `measure_induction` |
| one family: paid, or reduces to a smaller parameter | `all_of_measure_descent` |
| one family that may also reduce into a family already settled, with no measure condition | `all_of_cross_descent` |
| two families with reductions inside a family or across, at one common measure | `all_of_joint_descent` |
| any number of families, indexed by a type | `all_of_indexed_descent` |

The index types are arbitrary, so a family need not be indexed by `Nat`, and the two-family and
many-family statements are the one-family statement at a sum type and at a sigma type.

The principle is not new: it is well-founded induction on `measure W`, which Lean core has as
`WellFounded.induction` and `Nat.strongRecOn`. This file states it in the shapes that descent
arguments use, so that such an argument is one application and not a fresh induction on a bound.

Relation to the ledger. `rank_induction` is `RankCriterion.all_of_step` with `Below` and
`StepOn` unfolded (that module needs Mathlib). `all_of_measure_descent`, `all_of_cross_descent`
and `all_of_joint_descent` have the shape of `DescentBridge.q_of_measure_descent`,
`CommonRankBridge.q_both_of_catalogue_and_cross_descent` and
`CommonRankBridge.q_both_of_joint_descent`, with the comparison `Q P (f u)` replaced by an
arbitrary goal and `Paid (f u)` by an arbitrary payment predicate.
-/

namespace CollatzConjecture.MeasureDescent

universe u v

section Induction

/-- **Strong induction on a rank, on a domain.** If the goal at each point `b` of the domain
follows from the goal at every domain point of strictly smaller rank, the goal holds on the
domain. -/
theorem rank_induction {α : Sort u} {D : α → Prop} {W : α → Nat} {Q : α → Prop}
    (step : ∀ b, D b → (∀ c, D c → W c < W b → Q c) → Q b) : ∀ b, D b → Q b := by
  have key : ∀ k b, W b < k → D b → Q b := by
    intro k
    induction k with
    | zero => exact fun b lt _ => absurd lt (Nat.not_lt_zero _)
    | succ k ih =>
      intro b lt hb
      exact step b hb fun c hc lt' => ih c (Nat.lt_of_lt_of_le lt' (Nat.le_of_lt_succ lt)) hc
  exact fun b hb => key (W b + 1) b (Nat.lt_succ_self _) hb

/-- **Strong induction on a measure.** If the goal at each `b` follows from the goal at every
point of strictly smaller measure, the goal holds everywhere. -/
theorem measure_induction {α : Sort u} {W : α → Nat} {Q : α → Prop}
    (step : ∀ b, (∀ c, W c < W b → Q c) → Q b) : ∀ b, Q b :=
  fun b => rank_induction (D := fun _ => True) (W := W)
    (fun b _ below => step b fun c lt => below c trivial lt) b trivial

end Induction

section Families

/-- **One family.** Every parameter is paid, or its goal follows from the goal at a parameter
of strictly smaller measure. Then the goal holds at every parameter. -/
theorem all_of_measure_descent {ι : Sort u} {G paid : ι → Prop} (mu : ι → Nat)
    (pay : ∀ i, paid i → G i)
    (h : ∀ i, paid i ∨ ∃ j, mu j < mu i ∧ (G j → G i)) : ∀ i, G i :=
  measure_induction (W := mu) fun i below =>
    match h i with
    | Or.inl hp => pay i hp
    | Or.inr ⟨j, lt, imp⟩ => imp (below j lt)

/-- **One family beside a settled one.** As `all_of_measure_descent`, and a parameter may also
reduce to any parameter of a second family whose goals all hold. Such a cross reduction needs
no measure condition. -/
theorem all_of_cross_descent {ι : Sort u} {κ : Sort v} {F paid : ι → Prop} {G : κ → Prop}
    (mu : ι → Nat) (settled : ∀ k, G k) (pay : ∀ i, paid i → F i)
    (h : ∀ i, paid i ∨ (∃ j, mu j < mu i ∧ (F j → F i)) ∨ (∃ k, G k → F i)) : ∀ i, F i :=
  measure_induction (W := mu) fun i below =>
    match h i with
    | Or.inl hp => pay i hp
    | Or.inr (Or.inl ⟨j, lt, imp⟩) => imp (below j lt)
    | Or.inr (Or.inr ⟨k, imp⟩) => imp (settled k)

/-- **Two families at one common measure.** Each parameter of either family is paid, or reduces
inside its family or across to the other family, to a parameter of strictly smaller measure.
Then both families hold. This is `all_of_measure_descent` at the index type `ι ⊕ κ`. -/
theorem all_of_joint_descent {ι : Type u} {κ : Type v} {F pf : ι → Prop} {G pg : κ → Prop}
    (muf : ι → Nat) (mug : κ → Nat) (payf : ∀ i, pf i → F i) (payg : ∀ k, pg k → G k)
    (hf : ∀ i, pf i ∨ (∃ j, muf j < muf i ∧ (F j → F i)) ∨ (∃ k, mug k < muf i ∧ (G k → F i)))
    (hg : ∀ k, pg k ∨ (∃ l, mug l < mug k ∧ (G l → G k)) ∨ (∃ i, muf i < mug k ∧ (F i → G k))) :
    (∀ i, F i) ∧ (∀ k, G k) := by
  have all : ∀ x : Sum ι κ, Sum.rec (motive := fun _ => Prop) F G x := by
    refine all_of_measure_descent (paid := fun x => Sum.rec (motive := fun _ => Prop) pf pg x)
      (fun x => Sum.rec (motive := fun _ => Nat) muf mug x) ?_ ?_
    · intro x
      cases x with
      | inl i => exact payf i
      | inr k => exact payg k
    · intro x
      cases x with
      | inl i =>
        match hf i with
        | Or.inl hp => exact Or.inl hp
        | Or.inr (Or.inl ⟨j, lt, imp⟩) => exact Or.inr ⟨Sum.inl j, lt, imp⟩
        | Or.inr (Or.inr ⟨k, lt, imp⟩) => exact Or.inr ⟨Sum.inr k, lt, imp⟩
      | inr k =>
        match hg k with
        | Or.inl hp => exact Or.inl hp
        | Or.inr (Or.inl ⟨l, lt, imp⟩) => exact Or.inr ⟨Sum.inr l, lt, imp⟩
        | Or.inr (Or.inr ⟨i, lt, imp⟩) => exact Or.inr ⟨Sum.inl i, lt, imp⟩
  exact ⟨fun i => all (Sum.inl i), fun k => all (Sum.inr k)⟩

/-- **Any number of families**, indexed by `κ`, at one common measure: a parameter of family
`k` is paid, or reduces to a parameter of some family of strictly smaller measure. This is
`all_of_measure_descent` at a sigma type, so a third family needs no new induction. -/
theorem all_of_indexed_descent {κ : Type u} {ι : κ → Type v} {G paid : ∀ k, ι k → Prop}
    (mu : ∀ k, ι k → Nat) (pay : ∀ k i, paid k i → G k i)
    (h : ∀ k i, paid k i ∨ ∃ k' j, mu k' j < mu k i ∧ (G k' j → G k i)) : ∀ k i, G k i := by
  have all : ∀ x : Sigma ι, G x.1 x.2 :=
    all_of_measure_descent (paid := fun x => paid x.1 x.2) (fun x => mu x.1 x.2)
      (fun x hp => pay x.1 x.2 hp)
      (fun x =>
        match h x.1 x.2 with
        | Or.inl hp => Or.inl hp
        | Or.inr ⟨k', j, lt, imp⟩ => Or.inr ⟨⟨k', j⟩, lt, imp⟩)
  exact fun k i => all ⟨k, i⟩

end Families

#print axioms rank_induction
#print axioms measure_induction
#print axioms all_of_measure_descent
#print axioms all_of_cross_descent
#print axioms all_of_joint_descent
#print axioms all_of_indexed_descent

end CollatzConjecture.MeasureDescent
