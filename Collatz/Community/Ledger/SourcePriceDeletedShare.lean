import Collatz.Community.Ledger.SourcePriceFamilySupport
import Collatz.Community.Ledger.SymmetricShare

/-! A positive relative lower bound for the genuine sparse parents omitted
    by the source-price filter. The denominator counts the original paper
    support at the same physical cutoff. -/

namespace CollatzConjecture.SourcePriceDeletedShare

open Finset FullHorizonOccupancy FullHorizonShare
open SourcePriceDeletionFamily SourcePriceFamilySupport

noncomputable def removedUpTo (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter fun B =>
    TriplingMersenneSupport.S B ∧ ¬ SourcePriceReduction.Support B

private noncomputable def window (m : ℕ) : Finset ℕ := by
  classical
  exact (Ico (815151+2^23*(243*2^(m+15+1)))
             (815151+2^23*(243*(2*2^(m+15+1))))).filter
    (fun n => Nat.ModEq (2^23*243) n 815151 ∧ Live n)

private theorem slopes : ∀ i, i ≤ 23 → 2^i ≤ shortcutSlope i 815151 := by
  have finite : ∀ i : Fin 24, 2^i.val ≤ shortcutSlope i.val 815151 := by decide +kernel
  intro i hi
  exact finite ⟨i, by omega⟩

private theorem window_lower (m : ℕ) : tot dyadicBarrier m ≤ 4*(window m).card := by
  classical
  exact class_window_lower 815151 23 243 9 15 m ⟨121, by decide⟩ slopes
    (by decide +kernel) (by decide +kernel)

private theorem source_shape {m n : ℕ} (h : n ∈ window m) : n = sourceAt (n/2038431744) := by
  classical
  have res := (mem_filter.mp h).2.1
  change n % 2038431744 = 815151 % 2038431744 at res
  have modn : n % 2038431744 = 815151 := res
  calc
    n = n % 2038431744 + 2038431744*(n/2038431744) := (Nat.mod_add_div ..).symm
    _ = sourceAt (n/2038431744) := by rw [modn]; rfl

private theorem count (isolated : Isolated) {m X : ℕ} (bound : 2^(m+46) ≤ X) :
    tot dyadicBarrier m ≤ 4*(removedUpTo X).card := by
  classical
  apply (window_lower m).trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun n => parentAt (n/2038431744))
  · intro n hn
    have en := source_shape hn
    let s := n/2038431744
    have shape : n = 815151+2038431744*s := en
    have pos : 0 < n := by omega
    have hw := mem_filter.mp hn
    have high := (mem_Ico.mp hw.1).2
    have small : parentAt s ≤ X := by
      have exp : (2:ℕ)^(m+15+1) = 2^m*65536 := by
        rw [show m+15+1=m+16 by omega, pow_add]
        rfl
      have cap : (2:ℕ)^(m+46) = 2^m*70368744177664 := by rw [pow_add]; rfl
      rw [exp] at high
      norm_num at high
      rw [cap] at bound
      unfold parentAt
      omega
    have size : n.size = n.log2+1 :=
      Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le pos.ne'))
    have live : TriplingOneFamilySparseRequests.drops n n.size n = false := by
      rw [size]
      exact (live_iff_drops pos).mp hw.2.2
    have sourceLive : TriplingOneFamilySparseRequests.drops (sourceAt s)
        (sourceAt s).size (sourceAt s) = false := by
      change n = sourceAt s at en
      rwa [← en]
    exact mem_filter.mpr ⟨mem_range.mpr (by change parentAt s < X+1; omega),
      old_of_survival s sourceLive, absent_of_isolation isolated s⟩
  · intro a ha b hb eq
    have ea := source_shape ha
    have eb := source_shape hb
    change 171946+429981696*(a/2038431744) = 171946+429981696*(b/2038431744) at eq
    unfold sourceAt at ea eb
    omega

/-- Specialization of the project's window and sparse upper counts.
    This fraction is relative to S, including recipients of older Step tests. -/
theorem positive_share_of_isolation (isolated : Isolated) (X : ℕ) (large : 2^46 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^51*(removedUpTo X).card := by
  classical
  have nx : X ≠ 0 := by omega
  have lx : 46 ≤ X.log2 := (Nat.le_log2 nx).mpr large
  let m := X.log2-46
  have em : m+46=X.log2 := by dsimp only [m]; omega
  have bound : 2^(m+46) ≤ X := em ▸ Nat.log2_self_le nx
  have w := count isolated bound
  have allS := SymmetricShare.sparse_le_tot X ((by decide +kernel : 51208120046 ≤ 2^46).trans large)
  have grow := tot_add_le dyadicBarrier m 51
  rw [show m+51=X.log2+5 by omega] at grow
  calc
    _ ≤ 18822*(6*(2^51*(4*(removedUpTo X).card))) :=
      allS.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (grow.trans (Nat.mul_le_mul_left _ w))))
    _ = _ := by ring

#print axioms positive_share_of_isolation
end CollatzConjecture.SourcePriceDeletedShare
