import Collatz.Community.Ledger.Row314SparseActivePriority
import Collatz.Community.Ledger.Row314BoardPublishedPartition

namespace CollatzConjecture.OneFamilyGuardedBoundaryLocation

open Row314CriticalTransfer (Valid Inv Active)
open Row314CriticalOriginal (old)
open Row314CommonRank (Below parent)
open ThreeLowPairRank (Q)
open Row314BoardChargePartition (cell Member)
open Row314BoardOriginalRemaining (Required Family)
open Row314BoardPublishedPartition (Outstanding)
open private first_disagreement from Collatz.Community.Ledger.Row314SparseActivePriority

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

private theorem closed_family {P : ℕ → Prop} (inv : Inv P) (i : Fin 34)
    (other : ¬ Outstanding i) : Family P i := by
  have cases : i.val = 15 ∨ i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨
      i.val = 22 ∨ i.val = 23 ∨ i.val = 24 ∨ i.val = 25 ∨ i.val = 26 ∨
      i.val = 27 ∨ i.val = 29 ∨ i.val = 30 ∨ i.val = 31 ∨ i.val = 32 ∨ i.val = 33 := by
    unfold Outstanding at other
    have hi := i.isLt
    omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · obtain rfl : i = 15 := Fin.ext h
    exact Row314BoardB16Family.b16 P
  · obtain rfl : i = 19 := Fin.ext h
    exact Row314BoardGate20Family.family20 inv
  · obtain rfl : i = 20 := Fin.ext h
    exact Row314BoardGate21Family.family21 inv
  · obtain rfl : i = 21 := Fin.ext h
    exact Row314BoardGate22Family.family22 inv
  · obtain rfl : i = 22 := Fin.ext h
    exact Row314BoardGateFamilies.family23 inv
  · obtain rfl : i = 23 := Fin.ext h
    exact Row314BoardGateFamilies.family24 inv
  · obtain rfl : i = 24 := Fin.ext h
    exact Row314BoardTernaryIssuerFamilies.t11 P
  · obtain rfl : i = 25 := Fin.ext h
    exact Row314BoardT12Family.t12 P
  · obtain rfl : i = 26 := Fin.ext h
    exact Row314BoardTernaryIssuerFamilies.t21 P
  · obtain rfl : i = 27 := Fin.ext h
    exact Row314BoardT22Family.t22 P
  · obtain rfl : i = 29 := Fin.ext h
    exact Row314BoardTernaryIssuerFamilies.t32 P
  · obtain rfl : i = 30 := Fin.ext h
    exact Row314BoardTernaryFamilies.t41 P
  · obtain rfl : i = 31 := Fin.ext h
    exact Row314BoardTernaryFamilies.t42 P
  · obtain rfl : i = 32 := Fin.ext h
    exact Row314BoardTernaryFamilies.t51 P
  · obtain rfl : i = 33 := Fin.ext h
    exact Row314BoardTernaryIssuerFamilies.t52 P

/-- Locate this same failing buyer, retaining the original Below at B for P. -/
theorem locate {P : ℕ → Prop} (inv : Inv P) {B : ℕ} (valid : Valid B)
    (below : Below old P B) (fail : ¬ Q P B) :
    ∃ (i : Fin 34) (j : ℕ), Outstanding i ∧
      B = 82 + 576 * ((cell i.castSucc).residue + (cell i.castSucc).stride*j) := by
  have active : Active old B := ⟨valid,P,inv,below,fail⟩
  have shape := (Row314CriticalOriginal.two_original active).1
  obtain ⟨h, rfl, guard, cb, crossed, seed⟩ := Row314CriticalOriginal.critical active
  obtain ⟨u, rfl⟩ : ∃ u : ℕ, h = 2*u := ⟨h/2, by change (82+288*h)%576=82 at shape; omega⟩
  have unpaid : ¬ Required P u := fun pay => fail (pay guard cb crossed seed below)
  obtain ⟨s,member,_⟩ := Row314BoardChargePartition.total u
  have axis : s ≠ 34 := by
    intro eq
    subst s
    exact unpaid (Row314BoardOriginalRemaining.axis inv member)
  have small : s.val < 34 := by
    have ne : s.val ≠ 34 := fun eq => axis (Fin.ext eq)
    have bound := s.isLt
    omega
  let i : Fin 34 := ⟨s.val,small⟩
  have ext : i.castSucc = s := Fin.ext rfl
  have mem : Member i.castSucc u := ext.symm ▸ member
  change u % (cell i.castSucc).stride = (cell i.castSucc).residue at mem
  have index := Nat.mod_add_div u (cell i.castSucc).stride
  rw [mem] at index
  have outstanding : Outstanding i := by
    by_contra other
    have pay := closed_family inv i other (u / (cell i.castSucc).stride)
    rw [index] at pay
    exact unpaid pay
  refine ⟨i, u / (cell i.castSucc).stride, outstanding, ?_⟩
  rw [index]
  change 82 + 288*(2*u) = 82 + 576*u
  omega

/-- A Sparse-shaped failing door locates the fixed predicate's unique first Guarded
    failure. All comparisons use the original Guarded weight. -/
theorem first_guarded {P : ℕ → Prop} (inv : Inv P) {b : ℕ} (profile : b%144=10)
    (failure : ¬ Q P b) :
    ∃ B : ℕ, Valid B ∧ Below old P B ∧ ¬ Q P B ∧
      old B < Row314SharperInterval.A*b ∧
      (∀ d, Valid d → ¬ Q P d → old B ≤ old d) ∧
      (∀ d, Valid d → ¬ Q P d → old d = old B → d = B) ∧ B%576=82 ∧
      ∃ (i : Fin 34) (j : ℕ), Outstanding i ∧
        B = 82 + 576 * ((cell i.castSucc).residue + (cell i.castSucc).stride*j) := by
  classical
  have vb : Valid b := ⟨by omega, by omega⟩
  obtain ⟨B,activeB,earlier,fail,_⟩ :=
    first_disagreement (U := old) inv vb failure
  have valid : Valid B := activeB.1
  have minimum (d : ℕ) (vd : Valid d) (fd : ¬ Q P d) : old B ≤ old d := by
    by_contra smaller
    exact fd (earlier d vd.1 vd.2 (lt_of_not_ge smaller))
  have atEqual (d : ℕ) (eq : old d = old B) : Below old P d := by
    intro x xp xr lt
    exact earlier x xp xr (lt_of_lt_of_eq lt eq)
  have unique (d : ℕ) (vd : Valid d) (fd : ¬ Q P d) (eq : old d = old B) : d = B :=
    Row314CriticalOriginal.original_distinct ⟨vd,P,inv,atEqual d eq,fd⟩ activeB eq
  have strict : old B < old b := by
    apply lt_of_le_of_ne (minimum b vb failure)
    intro eq
    have activeb : Active old b := ⟨vb,P,inv,atEqual b eq.symm,failure⟩
    have shape := (Row314CriticalOriginal.two_original activeb).1
    omega
  refine ⟨B,valid,earlier,fail,?_,minimum,unique,(Row314CriticalOriginal.two_original activeB).1,
    locate inv valid earlier fail⟩
  rwa [← Row314SparseActivePriority.sparse_price profile]

#print axioms locate
#print axioms first_guarded

end CollatzConjecture.OneFamilyGuardedBoundaryLocation
