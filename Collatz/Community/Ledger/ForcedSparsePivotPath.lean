import Collatz.Community.Ledger.PivotPathExpansion
import Mathlib.Data.ZMod.Basic

namespace CollatzConjecture.ForcedSparsePivotPath

open Relation TriplingRankedPivotCore TriplingSparseRankedPivots
open TriplingMersenneSupport PivotPathExpansion

/-- Path steps with comparison labels j and physical parents cost j. -/
def Move (cost : ℕ → ℕ) (ok : ℕ → Prop) (x y : ℕ) : Prop :=
  y = shortcutStep x ∨ ∃ j, ok j ∧ x = cost j ∧ y = 9 * cost j - 1

/-- Endpoint identity before grounding, tested against every invariant bit. -/
def Boundary (cost : ℕ → ℕ) (s : Finset ℕ) (x y : ℕ) : Prop :=
  ∀ F : ℕ → ZMod 2, (∀ a, F a = F (shortcutStep a)) →
    F x + F y = ∑ j ∈ s, (F (cost j) + F (9 * cost j - 1))

private def xorSet (s t : Finset ℕ) := (s ∪ t) \ (s ∩ t)

private theorem xor_sum (s t : Finset ℕ) (f : ℕ → ZMod 2) :
    ∑ j ∈ xorSet s t, f j = (∑ j ∈ s, f j) + ∑ j ∈ t, f j := by
  have sub : s ∩ t ⊆ s ∪ t := fun _ h =>
    Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp h).1)
  have h := Finset.sum_sdiff (f := f) sub
  unfold xorSet
  rw [← Finset.sum_union_inter, ← h, add_assoc, CharTwo.add_self_eq_zero, add_zero]

private theorem splice {cost : ℕ → ℕ} {s t : Finset ℕ} {x y z : ℕ}
    (a : Boundary cost s x y) (b : Boundary cost t y z) :
    Boundary cost (xorSet s t) x z := by
  intro F hf
  rw [xor_sum, ← a F hf, ← b F hf, add_assoc, ← add_assoc (F y),
    CharTwo.add_self_eq_zero, zero_add]

/-- Keep exactly the comparisons traversed an odd number of times. -/
theorem support {cost : ℕ → ℕ} {ok : ℕ → Prop} {x y : ℕ}
    (path : EqvGen (Move cost ok) x y) :
    ∃ s : Finset ℕ, (∀ j ∈ s, ok j) ∧ Boundary cost s x y := by
  induction path with
  | rel x y e =>
    rcases e with rfl | ⟨j, hj, rfl, rfl⟩
    · refine ⟨∅, by simp, fun F hf => ?_⟩
      rw [Finset.sum_empty, ← hf x, CharTwo.add_self_eq_zero]
    · exact ⟨{j}, by simpa using hj, fun _ _ => by rw [Finset.sum_singleton]⟩
  | refl x =>
    exact ⟨∅, by simp, fun _ _ => by rw [Finset.sum_empty, CharTwo.add_self_eq_zero]⟩
  | symm x y _ ih =>
    obtain ⟨s, hs, h⟩ := ih
    exact ⟨s, hs, fun F hf => (add_comm _ _).trans (h F hf)⟩
  | trans x y z _ _ ih jh =>
    obtain ⟨s, hs, h⟩ := ih
    obtain ⟨t, ht, g⟩ := jh
    refine ⟨xorSet s t, ?_, splice h g⟩
    intro i hi
    exact (Finset.mem_union.mp (Finset.mem_sdiff.mp hi).1).elim (hs i) (ht i)

private theorem carry {k a b : ℕ} (e : SparseEdge k a b) :
    SparseJoined k (B k) a ↔ SparseJoined k (B k) b := by
  have ev : Equivalence (SparseJoined k) := EqvGen.is_equivalence _
  have ab : SparseJoined k a b := .rel _ _ e
  exact ⟨fun h => ev.trans h ab, fun h => ev.trans h (ev.symm ab)⟩

/-- The last pivot in a putative finite circuit separates its two endpoints
by an invariant bit on which every earlier pivot has zero boundary. -/
theorem no_circuit {s : Finset ℕ} {x : ℕ}
    (hp : ∀ j ∈ s, SparsePivot j) (h : Boundary B s x x) : s = ∅ := by
  classical
  by_contra ne
  have hn := Finset.nonempty_iff_ne_empty.mpr ne
  let k := s.max' hn
  have hk : k ∈ s := s.max'_mem hn
  let F : ℕ → ZMod 2 := fun a => if SparseJoined k (B k) a then 1 else 0
  have fixF {a b : ℕ} (e : SparseEdge k a b) : F a = F b := by
    simp only [F, carry e]
  have eq := h F (fun _ => fixF (Or.inl rfl))
  rw [CharTwo.add_self_eq_zero, Finset.sum_eq_single_of_mem k hk] at eq
  · have self : SparseJoined k (B k) (B k) := .refl _
    change 0 = F (B k) + F (U k) at eq
    simp [F, self, (hp k hk).2] at eq
  · intro j hj jne
    have lt : j < k := lt_of_le_of_ne (s.le_max' j hj) jne
    have same : F (B j) = F (U j) := fixF (Or.inr ⟨j, lt, (hp j hj).1, rfl, rfl⟩)
    change F (B j) + F (U j) = 0
    rw [same, CharTwo.add_self_eq_zero]

theorem unique_support {s t : Finset ℕ} {x y : ℕ}
    (hs : ∀ j ∈ s, SparsePivot j) (ht : ∀ j ∈ t, SparsePivot j)
    (a : Boundary B s x y) (b : Boundary B t x y) : s = t := by
  have rev : Boundary B t y x := fun F hf => (add_comm _ _).trans (b F hf)
  have eq : xorSet s t = ∅ := no_circuit (fun j h =>
    (Finset.mem_union.mp (Finset.mem_sdiff.mp h).1).elim (hs j) (ht j)) (splice a rev)
  ext i
  have h : i ∉ xorSet s t := by rw [eq]; simp
  simp only [xorSet, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at h
  tauto

/-- Deleting this pivot cuts the endpoints apart even if arbitrarily late
true pivots are allowed. The price condition uses physical parents. -/
def OnPath (c j : ℕ) : Prop :=
  SparsePivot j ∧ B j ≤ c ∧
    ¬EqvGen (Move B (fun i => SparsePivot i ∧ i ≠ j)) c (9 * c - 1)

theorem forced_expansion {c : ℕ} (sp : S c) :
    ∃ s : Finset ℕ, (∀ j ∈ s, OnPath c j) ∧ Boundary B s c (9 * c - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, c = B k := ⟨_, TriplingSparsePivotWallet.sparse_index sp⟩
  have path : EqvGen (Move B (fun j => j ≤ k ∧ SparsePivot j)) (B k) (U k) := by
    apply EqvGen.mono (r := PivotEdge k) _ _ _ (expand_sparse k sp)
    intro x y e
    rcases e with ord | ⟨j, hj, piv, rfl, rfl⟩
    · exact Or.inl ord
    · exact Or.inr ⟨j, ⟨hj, piv⟩, rfl, rfl⟩
  obtain ⟨s, hs, a⟩ := support path
  refine ⟨s, ?_, a⟩
  intro j hj
  obtain ⟨le, piv⟩ := hs j hj
  refine ⟨piv, by unfold B; omega, ?_⟩
  intro bypass
  obtain ⟨t, ht, b⟩ := support bypass
  have eq := unique_support (fun i hi => (hs i hi).2) (fun i hi => (ht i hi).1) a b
  exact (ht j (eq ▸ hj)).2 rfl

/-- A pivot request can only be assigned its own pivot. -/
theorem self_only {k j : ℕ} (p : SparsePivot k) (h : OnPath (B k) j) : k = j := by
  by_contra ne
  exact h.2.2 (.rel _ _ (Or.inr ⟨k, ⟨p, ne⟩, rfl, rfl⟩))

end CollatzConjecture.ForcedSparsePivotPath
