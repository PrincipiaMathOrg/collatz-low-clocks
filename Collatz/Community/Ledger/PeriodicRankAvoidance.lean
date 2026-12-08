import Collatz.Community.Ledger.PeriodicRankSupportCount
import Collatz.Community.Ledger.PeriodicRankStencil

namespace CollatzConjecture.PeriodicRank

open RankLift
open Fin.CommRing

/-- A modular cover by labelled d-site arcs; arcs may cross the seam or overlap. -/
def ArcCover {ι : Type*} (k d : ℕ) (a : ι → Fin (k + 1))
    (V : Fin (k + 1) → ℤ) : Prop :=
  ∀ r, V r ≠ 0 → ∃ i, ∃ t : Fin d, r = a i + (t.val : Fin (k + 1))

def arcDifferences {ι : Type*} [Fintype ι] (k d : ℕ) (a : ι → Fin (k + 1)) :
    Finset (Fin (k + 1)) :=
  Finset.univ.image (fun z : ι × ι × Fin (2 * d - 1) =>
    a z.1 - a z.2.1 + (z.2.2.val : Fin (k + 1)) - ((d - 1 : ℕ) : Fin (k + 1)))

theorem arcDifferences_card_le {ι : Type*} [Fintype ι] (k d : ℕ)
    (a : ι → Fin (k + 1)) :
    (arcDifferences k d a).card ≤ Fintype.card ι ^ 2 * (2 * d - 1) := by
  classical
  exact (Finset.card_image_le).trans_eq (by simp [Fintype.card_prod]; ring)

theorem overlap_mem_arcDifferences {ι : Type*} [Fintype ι] {k d u : ℕ}
    (a : ι → Fin (k + 1)) (V : Fin (k + 1) → ℤ)
    (hcover : ArcCover k d a V) {r : Fin (k + 1)}
    (hr : V r ≠ 0) (hp : V (predecessor k u r) ≠ 0) :
    (u : Fin (k + 1)) ∈ arcDifferences k d a := by
  obtain ⟨i, t, ht⟩ := hcover r hr
  obtain ⟨j, v, hv⟩ := hcover (predecessor k u r) hp
  have htv := t.isLt
  have hvv := v.isLt
  have hvle : v.val ≤ d - 1 := by omega
  let b : Fin (2 * d - 1) := ⟨t.val + (d - 1 - v.val), by omega⟩
  apply Finset.mem_image.mpr
  refine ⟨(i, j, b), Finset.mem_univ _, ?_⟩
  change a i - a j + ((t.val + (d - 1 - v.val) : ℕ) : Fin (k + 1)) -
    ((d - 1 : ℕ) : Fin (k + 1)) = (u : Fin (k + 1))
  rw [Nat.cast_add, Nat.cast_sub hvle]
  rw [predecessor_apply] at hv
  linear_combination hv - ht

theorem exists_small_natCast_outside {k : ℕ} (S : Finset (Fin (k + 1)))
    (hbudget : S.card + 1 < k + 1) :
    ∃ u : ℕ, 0 < u ∧ u ≤ S.card + 1 ∧ (u : Fin (k + 1)) ∉ S := by
  classical
  by_contra! hnone
  let candidates := Finset.Icc 1 (S.card + 1)
  have hinj : Set.InjOn (fun u : ℕ => (u : Fin (k + 1))) candidates := by
    intro x hx y hy he
    have hx' : x < k + 1 := lt_of_le_of_lt (Finset.mem_Icc.mp hx).2 hbudget
    have hy' : y < k + 1 := lt_of_le_of_lt (Finset.mem_Icc.mp hy).2 hbudget
    have := congrArg Fin.val he
    simpa [Fin.val_natCast, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] using this
  have hsub : candidates.image (fun u : ℕ => (u : Fin (k + 1))) ⊆ S := by
    intro r hr
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
    exact hnone u (by have := (Finset.mem_Icc.mp hu).1; omega)
      (Finset.mem_Icc.mp hu).2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hc
  have he : candidates.card = S.card + 1 := by simp [candidates, Nat.card_Icc]
  omega

/-- The small missing shift is derived from the interval cover, including empty supports. -/
theorem exists_disjoint_shift {ι : Type*} [Fintype ι] {k d : ℕ}
    (a : ι → Fin (k + 1)) (V : Fin (k + 1) → ℤ)
    (hcover : ArcCover k d a V)
    (hbudget : Fintype.card ι ^ 2 * (2 * d - 1) + 1 < k + 1) :
    ∃ u : ℕ, 0 < u ∧ u ≤ Fintype.card ι ^ 2 * (2 * d - 1) + 1 ∧
      DisjointCopy k u V := by
  have hc := arcDifferences_card_le k d a
  obtain ⟨u, hu, hub, hout⟩ := exists_small_natCast_outside (arcDifferences k d a)
    (by omega)
  refine ⟨u, hu, le_trans hub (by omega), ?_⟩
  intro r
  by_cases hr : V r = 0
  · exact Or.inl hr
  · right
    by_contra hp
    exact hout (overlap_mem_arcDifferences a V hcover hr hp)

def doubledStarts {ι : Type*} {k : ℕ} (a : ι → Fin (k + 1)) (u : ℕ) :
    ι ⊕ ι → Fin (k + 1)
  | Sum.inl i => a i
  | Sum.inr i => a i + (u : Fin (k + 1))

theorem ArcCover.shiftDifference {ι : Type*} {k d : ℕ}
    {a : ι → Fin (k + 1)} {V : Fin (k + 1) → ℤ}
    (hc : ArcCover k d a V) (u : ℕ) :
    ArcCover k d (doubledStarts a u) (shiftDifference k u V) := by
  intro r hr
  by_cases hzero : V r = 0
  · have hp : V (predecessor k u r) ≠ 0 := by
      intro hz
      simp [shiftDifference_apply, hzero, hz] at hr
    obtain ⟨i, t, ht⟩ := hc (predecessor k u r) hp
    refine ⟨Sum.inr i, t, ?_⟩
    simp only [doubledStarts, predecessor_apply] at ht ⊢
    linear_combination ht
  · obtain ⟨i, t, ht⟩ := hc r hzero
    exact ⟨Sum.inl i, t, ht⟩

#print axioms arcDifferences_card_le
#print axioms overlap_mem_arcDifferences
#print axioms exists_small_natCast_outside
#print axioms exists_disjoint_shift
#print axioms ArcCover.shiftDifference

end CollatzConjecture.PeriodicRank
