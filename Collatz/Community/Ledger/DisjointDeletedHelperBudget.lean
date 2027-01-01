import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- Disjoint groups of deleted helpers as a simultaneous budget lower bound
   (lean-499ca86c12cc).

   Formalization of kelvinleung's packing certificate in findings note
   n-362e01aec4 (791 pairwise disjoint groups on 751 signed ray-29
   addresses, each group deletion-forcing at its address, giving the
   sharp 791-helper lower bound for preserving shortest lengths).
   The mechanism is kelvinleung's; this file only formalizes the
   abstract interface, it does not originate it and it does not
   kernel-evaluate the 791 groups.

   Abstract statement: requests `j` share helper indices `I`;
   `Legal j S` says the common supporting set `S` admits a legal word
   for request `j` (e.g. a word of length at most the limit `L j`).
   A group `f` is deletion-forcing at its address `addr f` if no
   supporting set disjoint from `f` is legal there: deleting every
   member of `f` forces the length over the limit (or disconnects).
   Then every common supporting set meets every group; for pairwise
   disjoint groups `card F ≤ card S`; at equality `S` contains
   exactly one element of each group and no extras.  Repeated
   addresses are allowed: `addr` need not be injective.

   Explicit remaining links, not proved here: that the 791 concrete
   groups of n-362e01aec4 are pairwise disjoint and deletion-forcing
   at their signed addresses in `RayWalletDistance`/`RaySharedCut`,
   identification of `Legal` with shortest-length words at the
   original ray-29 price, and any complete proof tree.  A finite
   suite of directions alone does not prove Q(B) for every ray-29
   buyer, and no callback is discharged. -/

namespace DisjointDeletedHelperBudget

open Finset

variable {I J : Type*} [DecidableEq I]

/-- `S` meets every group in `F`. -/
def Hits (S : Finset I) (F : Finset (Finset I)) : Prop :=
  ∀ f ∈ F, (S ∩ f).Nonempty

/-- Each group `f ∈ F` is deletion-forcing at its address `addr f`:
no supporting set disjoint from `f` is legal at that address. -/
def DeletionForces (Legal : J → Finset I → Prop) (addr : Finset I → J)
    (F : Finset (Finset I)) : Prop :=
  ∀ f ∈ F, ∀ S : Finset I, Disjoint S f → ¬ Legal (addr f) S

/-- A common supporting set meets every deletion-forcing group. -/
theorem hits_of_supporting {Legal : J → Finset I → Prop}
    {addr : Finset I → J} {F : Finset (Finset I)} {S : Finset I}
    (hforce : DeletionForces Legal addr F)
    (hS : ∀ j, Legal j S) : Hits S F := by
  intro f hf
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  exact hforce f hf S (Finset.disjoint_iff_inter_eq_empty.mpr h) (hS (addr f))

/-- Pairwise disjoint groups that are all met give the budget bound. -/
theorem card_le_of_hits {F : Finset (Finset I)} {S : Finset I}
    (hdisj : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → Disjoint f g)
    (hhits : Hits S F) : F.card ≤ S.card := by
  have hpair : (F : Set (Finset I)).PairwiseDisjoint (fun f => S ∩ f) := by
    intro f hf g hg hfg
    exact (hdisj f hf g hg hfg).mono inter_subset_right inter_subset_right
  have hsum : ∑ f ∈ F, (1 : ℕ) ≤ ∑ f ∈ F, (S ∩ f).card :=
    Finset.sum_le_sum fun f hf => Finset.card_pos.mpr (hhits f hf)
  rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_one, ← Finset.card_biUnion hpair] at hsum
  exact le_trans hsum (Finset.card_le_card (Finset.biUnion_subset.mpr
    fun f _ => inter_subset_left))

/-- Main bound: pairwise disjoint deletion-forcing groups lower-bound
every common supporting set, with repeated addresses allowed. -/
theorem card_le_of_deletion_forces {Legal : J → Finset I → Prop}
    {addr : Finset I → J} {F : Finset (Finset I)} {S : Finset I}
    (hdisj : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → Disjoint f g)
    (hforce : DeletionForces Legal addr F)
    (hS : ∀ j, Legal j S) : F.card ≤ S.card :=
  card_le_of_hits hdisj (hits_of_supporting hforce hS)

/-- Length-limit specialization: `Legal j S` is `len j S ≤ L j`, and
deleting a group forces the length strictly over its address's limit.
The disconnected case is included by any `len` value above the limit. -/
theorem card_le_of_length_forces {len : J → Finset I → ℕ} {L : J → ℕ}
    {addr : Finset I → J} {F : Finset (Finset I)} {S : Finset I}
    (hdisj : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → Disjoint f g)
    (hforce : ∀ f ∈ F, ∀ T : Finset I, Disjoint T f → L (addr f) < len (addr f) T)
    (hS : ∀ j, len j S ≤ L j) : F.card ≤ S.card :=
  card_le_of_deletion_forces (Legal := fun j T => len j T ≤ L j) hdisj
    (fun f hf T hT hle => absurd hle (not_le.mpr (hforce f hf T hT))) hS

/-- Equality case: a supporting set meeting pairwise disjoint groups
with `card S = card F` contains exactly one element of each group
and no extras. -/
theorem eq_one_of_card_eq {F : Finset (Finset I)} {S : Finset I}
    (hdisj : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → Disjoint f g)
    (hhits : Hits S F) (hcard : S.card = F.card) :
    (∀ f ∈ F, (S ∩ f).card = 1) ∧ ∀ x ∈ S, ∃ f ∈ F, x ∈ f := by
  have hpair : (F : Set (Finset I)).PairwiseDisjoint (fun f => S ∩ f) := by
    intro f hf g hg hfg
    exact (hdisj f hf g hg hfg).mono inter_subset_right inter_subset_right
  have hsum_eq : ∑ f ∈ F, (S ∩ f).card = F.card := by
    have h1 : F.card ≤ ∑ f ∈ F, (S ∩ f).card := by
      have h := Finset.sum_le_sum (s := F)
        (f := fun _ => (1 : ℕ)) (g := fun f => (S ∩ f).card)
        fun f hf => Finset.card_pos.mpr (hhits f hf)
      rwa [Finset.sum_const, Nat.nsmul_eq_mul, mul_one] at h
    have h2 : ∑ f ∈ F, (S ∩ f).card ≤ S.card := by
      rw [← Finset.card_biUnion hpair]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr
        fun f _ => inter_subset_left)
    omega
  constructor
  · intro f hf
    have hge : 1 ≤ (S ∩ f).card := Finset.card_pos.mpr (hhits f hf)
    have hsplit := Finset.add_sum_erase F (fun g => (S ∩ g).card) hf
    have herase : (F.erase f).card ≤ ∑ g ∈ F.erase f, (S ∩ g).card := by
      have h := Finset.sum_le_sum (s := F.erase f)
        (f := fun _ => (1 : ℕ)) (g := fun g => (S ∩ g).card)
        fun g hg => Finset.card_pos.mpr (hhits g (Finset.mem_of_mem_erase hg))
      rwa [Finset.sum_const, Nat.nsmul_eq_mul, mul_one] at h
    have hcard_erase : (F.erase f).card = F.card - 1 := Finset.card_erase_of_mem hf
    have hFpos : 0 < F.card := Finset.card_pos.mpr ⟨f, hf⟩
    omega
  · intro x hx
    by_contra h
    push Not at h
    -- `S.erase x` still meets every group, contradicting the bound.
    have hhits' : Hits (S.erase x) F := by
      intro f hf
      obtain ⟨y, hy⟩ := hhits f hf
      rw [Finset.mem_inter] at hy
      have hyx : y ≠ x := fun e => h f hf (e ▸ hy.2)
      exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hyx, hy.1⟩, hy.2⟩⟩
    have hle := card_le_of_hits hdisj hhits'
    rw [Finset.card_erase_of_mem hx] at hle
    have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨x, hx⟩
    omega

/-- Equality case, supporting-set form. -/
theorem eq_one_of_supporting_card_eq {Legal : J → Finset I → Prop}
    {addr : Finset I → J} {F : Finset (Finset I)} {S : Finset I}
    (hdisj : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → Disjoint f g)
    (hforce : DeletionForces Legal addr F)
    (hS : ∀ j, Legal j S) (hcard : S.card = F.card) :
    (∀ f ∈ F, (S ∩ f).card = 1) ∧ ∀ x ∈ S, ∃ f ∈ F, x ∈ f :=
  eq_one_of_card_eq hdisj (hits_of_supporting hforce hS) hcard

#print axioms hits_of_supporting
#print axioms card_le_of_hits
#print axioms card_le_of_deletion_forces
#print axioms card_le_of_length_forces
#print axioms eq_one_of_card_eq
#print axioms eq_one_of_supporting_card_eq

end DisjointDeletedHelperBudget
