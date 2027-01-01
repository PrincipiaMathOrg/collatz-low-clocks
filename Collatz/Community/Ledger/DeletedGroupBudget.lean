import Collatz.Community.Ledger.RaySharedCut

/-!
# Disjoint groups of deleted helpers as a simultaneous budget lower bound

Setting of `RaySharedCut` / `RayWalletDistance` (n-362e01aec4): requests `j : J` share helper
indices `I`; `Supports j S` means the common set `S` admits a legal word for request `j`
(any length limit may be built into `Supports`). A finite family `G` of pairwise disjoint
groups of helpers is given, and for each group `f` an address `addr f` (addresses may repeat)
at which deleting all of `f` forces failure, i.e. every `S` supporting `addr f` meets `f`.

* `budget_lower`: every common supporting set has `|G| ≤ |S|`.
* `budget_equality`: if `|S| = |G|`, then `S` has exactly one element in each group and no
  element outside the groups.
* `cut_forces` / `cut_budget`: the unrestricted specialization: if in pool `A` deleting `f`
  disconnects `src j` from `dst j` (`¬same (F.edges j) (A \ f) …`), then every
  `S ⊆ A` that keeps that request live meets `f`; hence `|G| ≤ |S|` for every live `S ⊆ A`.

The 791 groups on 751 addresses of n-362e01aec4 are not kernel-evaluated here.
-/

namespace CollatzConjecture.DeletedGroupBudget

open RaySharedCut (same)

variable {I J : Type} [DecidableEq I]

/-- Simultaneous budget lower bound from disjoint forcing groups. -/
theorem budget_lower (Supports : J → Finset I → Prop) (G : Finset (Finset I))
    (disj : (G : Set (Finset I)).PairwiseDisjoint id) (addr : Finset I → J)
    (force : ∀ f ∈ G, ∀ S, Supports (addr f) S → (S ∩ f).Nonempty)
    (S : Finset I) (common : ∀ j, Supports j S) : G.card ≤ S.card := by
  classical
  have hit : ∀ f ∈ G, (S ∩ f).Nonempty := fun f hf => force f hf S (common _)
  calc G.card = ∑ _f ∈ G, 1 := by simp
    _ ≤ ∑ f ∈ G, (S ∩ f).card := Finset.sum_le_sum fun f hf => (hit f hf).card_pos
    _ = (G.biUnion fun f => S ∩ f).card := by
        rw [Finset.card_biUnion]
        intro f hf g hg ne
        exact Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right (disj hf hg ne))
    _ ≤ S.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun f _ => Finset.inter_subset_left)

/-- At equality: exactly one chosen helper per group and no extras. -/
theorem budget_equality (Supports : J → Finset I → Prop) (G : Finset (Finset I))
    (disj : (G : Set (Finset I)).PairwiseDisjoint id) (addr : Finset I → J)
    (force : ∀ f ∈ G, ∀ S, Supports (addr f) S → (S ∩ f).Nonempty)
    (S : Finset I) (common : ∀ j, Supports j S) (tight : S.card = G.card) :
    (∀ f ∈ G, (S ∩ f).card = 1) ∧ S ⊆ G.biUnion id := by
  classical
  have hit : ∀ f ∈ G, 1 ≤ (S ∩ f).card := fun f hf => (force f hf S (common _)).card_pos
  have dU : (G.biUnion fun f => S ∩ f).card = ∑ f ∈ G, (S ∩ f).card := by
    rw [Finset.card_biUnion]
    intro f hf g hg ne
    exact Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right (disj hf hg ne))
  have sub : (G.biUnion fun f => S ∩ f) ⊆ S :=
    Finset.biUnion_subset.mpr fun f _ => Finset.inter_subset_left
  have le1 : ∑ f ∈ G, (S ∩ f).card ≤ ∑ _f ∈ G, 1 := by
    have := Finset.card_le_card sub
    rw [dU, tight] at this
    simpa using this
  have each : ∀ f ∈ G, (S ∩ f).card = 1 := by
    have eq := le_antisymm le1 (Finset.sum_le_sum hit)
    intro f hf
    by_contra ne
    have lt : 1 < (S ∩ f).card := lt_of_le_of_ne (hit f hf) (Ne.symm ne)
    have := Finset.sum_lt_sum hit ⟨f, hf, lt⟩
    omega
  refine ⟨each, ?_⟩
  have cardEq : (G.biUnion fun f => S ∩ f).card = S.card := by
    rw [dU, Finset.sum_congr rfl each, tight]
    simp
  have eqS := Finset.eq_of_subset_of_card_le sub cardEq.ge
  intro x hx
  rw [← eqS] at hx
  obtain ⟨f, hf, hxf⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨f, hf, (Finset.mem_inter.mp hxf).2⟩

/-- Unrestricted cut specialization: a disconnecting deletion forces every live `S ⊆ A` to
meet the deleted group. -/
theorem cut_forces (F : RaySharedCut.Family J I) {A f S : Finset I} {j : J}
    (cut : ¬same (F.edges j) (A \ f) (F.src j) (F.dst j)) (sub : S ⊆ A)
    (live : same (F.edges j) S (F.src j) (F.dst j)) : (S ∩ f).Nonempty := by
  by_contra empty
  rw [Finset.not_nonempty_iff_eq_empty] at empty
  apply cut
  refine RaySharedCut.more (fun x hx => ?_) live
  refine Finset.mem_sdiff.mpr ⟨sub hx, fun hf => ?_⟩
  have : x ∈ S ∩ f := Finset.mem_inter.mpr ⟨hx, hf⟩
  rw [empty] at this
  simp at this

/-- Budget bound for the unrestricted disconnected-cut certificates. -/
theorem cut_budget (F : RaySharedCut.Family J I) (A : Finset I) (G : Finset (Finset I))
    (disj : (G : Set (Finset I)).PairwiseDisjoint id) (addr : Finset I → J)
    (cut : ∀ f ∈ G, ¬same (F.edges (addr f)) (A \ f) (F.src (addr f)) (F.dst (addr f)))
    (S : Finset I) (sub : S ⊆ A) (live : F.live S) : G.card ≤ S.card :=
  budget_lower (fun j T => T ⊆ A ∧ same (F.edges j) T (F.src j) (F.dst j)) G disj addr
    (fun f hf _ h => cut_forces F (cut f hf) h.1 h.2) S (fun j => ⟨sub, live j⟩)

#print axioms budget_lower
#print axioms budget_equality
#print axioms cut_forces
#print axioms cut_budget

end CollatzConjecture.DeletedGroupBudget
