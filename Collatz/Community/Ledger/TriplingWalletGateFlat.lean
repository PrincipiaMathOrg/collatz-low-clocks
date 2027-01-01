import Collatz.Community.Ledger.OriginalWalletGraph

/-! # Gate removal: StepOnS without the earlier gates (tripling-step swarm note, Layer 1)

In `OriginalWalletGraph`, StepOnS is equivalent to reachability `B ⟶ 9B-1` in `G_B`, whose edges are
orbit meetings, the earlier sparse gates `c — 9c-1` (`c ∈ S`, `0 < c < B`) and `1 — x` for funded `x`.
Here: under strong induction every gate edge is eliminable, so StepOnS is equivalent to the gate-free
statement `Flat B` at every sparse `B`:

  `Meet B (9B-1) ∨ (One B B ∧ One B (9B-1))`, `One B x := Meet x 1 ∨ Funded B x`.

So the induction hypothesis on earlier gates adds no truth; only the funded comparison
(`P y ↔ P 1` for `196609*y ≤ B`) carries content. The same proof, with the map, the sparse set and
the fee abstracted, is checked against Mathlib alone in `GateRemovalAbstract.lean`. -/

namespace CollatzConjecture.TriplingWalletGateFlat

open OriginalWalletGraph TriplingOneFamilySparseRequests

def One (B x : ℕ) : Prop := Meet x 1 ∨ Funded B x

def R (B x y : ℕ) : Prop := Meet x y ∨ (One B x ∧ One B y)

/-- The gate-free statement at `B`. -/
def Flat (B : ℕ) : Prop := R B B (9*B-1)

theorem one_of_meet {B x y : ℕ} (m : Meet x y) (h : One B y) : One B x := by
  rcases h with h | h
  · exact Or.inl (meet_trans m h)
  · exact Or.inr (funded_of_meet m h)

theorem one_mono {B B' x : ℕ} (le : B ≤ B') (h : One B x) : One B' x := by
  rcases h with h | ⟨z, pz, cz, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨z, pz, le_trans cz le, h⟩

theorem R_symm {B x y : ℕ} (h : R B x y) : R B y x := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl (meet_symm h)
  · exact Or.inr ⟨h2, h1⟩

theorem R_trans {B x y z : ℕ} (h1 : R B x y) (h2 : R B y z) : R B x z := by
  rcases h1 with m1 | ⟨ox, oy⟩ <;> rcases h2 with m2 | ⟨oy', oz⟩
  · exact Or.inl (meet_trans m1 m2)
  · exact Or.inr ⟨one_of_meet m1 oy', oz⟩
  · exact Or.inr ⟨ox, one_of_meet (meet_symm m2) oy⟩
  · exact Or.inr ⟨ox, oz⟩

theorem R_mono {B B' x y : ℕ} (le : B ≤ B') (h : R B x y) : R B' x y := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨one_mono le h1, one_mono le h2⟩

theorem R_of_edge {B : ℕ} (ih : ∀ c, E B c → Flat c) {a b : Vtx B}
    (h : Edge B a b) : R B a.1 b.1 := by
  rcases h with h | ⟨c, ec, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ | ⟨e1, fb⟩ | ⟨e1, fa⟩
  · exact Or.inl h
  · rw [e1, e2]; exact R_mono (le_of_lt ec.2.2) (ih c ec)
  · rw [e1, e2]; exact R_symm (R_mono (le_of_lt ec.2.2) (ih c ec))
  · rw [e1]; exact Or.inr ⟨Or.inl (meet_refl 1), Or.inr fb⟩
  · rw [e1]; exact Or.inr ⟨Or.inr fa, Or.inl (meet_refl 1)⟩

theorem R_of_reach {B : ℕ} (ih : ∀ c, E B c → Flat c) {a b : Vtx B}
    (h : Reach B a b) : R B a.1 b.1 := by
  induction h with
  | refl => exact Or.inl (meet_refl _)
  | tail _ e ihr => exact R_trans ihr (R_of_edge ih e)

theorem reach_of_flat {B : ℕ} (h : Flat B) : Reach B (vB B) (vU B) := by
  rcases h with m | ⟨o1, o2⟩
  · exact Relation.ReflTransGen.single (Or.inl m)
  · have r1 : Reach B (vB B) (vOne B) := by
      rcases o1 with m | fd
      · exact Relation.ReflTransGen.single (Or.inl m)
      · exact Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inr ⟨rfl, fd⟩)))
    have r2 : Reach B (vOne B) (vU B) := by
      rcases o2 with m | fd
      · exact Relation.ReflTransGen.single (Or.inl (meet_symm m))
      · exact Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl ⟨rfl, fd⟩)))
    exact r1.trans r2

/-- Under flatness of the earlier gates, reachability at `B` is exactly `Flat B`. -/
theorem reach_iff_flat_of_below {B : ℕ} (ih : ∀ c, E B c → Flat c) :
    Reach B (vB B) (vU B) ↔ Flat B :=
  ⟨fun r => R_of_reach ih r, reach_of_flat⟩

theorem reach_all_iff_flat_all :
    (∀ B, 0 < B → TriplingMersenneSupport.S B → Reach B (vB B) (vU B)) ↔
      (∀ B, 0 < B → TriplingMersenneSupport.S B → Flat B) := by
  constructor
  · intro h B
    induction B using Nat.strong_induction_on with
    | _ B ihB =>
      intro pB hB
      exact R_of_reach (fun c ec => ihB c ec.2.2 ec.1 ec.2.1) (h B pB hB)
  · intro h B pB hB
    exact reach_of_flat (h B pB hB)

/-- **Gate removal.** StepOnS is equivalent to the gate-free `Flat` at every sparse parent. -/
theorem stepOnS_iff_flat (raw : SourceRule TriplingMersenneSupport.paperRequests) :
    OneFamilyChainEndToEnd.StepOnS ↔
      ∀ B, 0 < B → TriplingMersenneSupport.S B → Flat B :=
  (stepOnS_iff_reach raw).trans reach_all_iff_flat_all

#print axioms stepOnS_iff_flat
#print axioms reach_iff_flat_of_below

end CollatzConjecture.TriplingWalletGateFlat
