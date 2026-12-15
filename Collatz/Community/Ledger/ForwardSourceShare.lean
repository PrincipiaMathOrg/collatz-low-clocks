import Collatz.Community.Ledger.ForwardSourceCofinal
import Collatz.Community.Ledger.SymmetricShare

/-! The row-326 progression accounts for a positive fraction of the parents
in the first retained support at every sufficiently large physical cutoff. -/

namespace CollatzConjecture.ForwardSourceShare

open Finset FullHorizonOccupancy FullHorizonShare ForwardSourceCofinal
open TriplingOneFamilySparseRequests

/-- Parents up to the physical cutoff in the support left by the first filter. -/
abbrev priorUpTo (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter (fun B => sparse Nat.size SourcePriceReduction.retained B = true)

/-- Members of the first support on the row-326 progression deleted by the second filter. -/
abbrev removed326UpTo (X : ℕ) : Finset ℕ :=
  (priorUpTo X).filter (fun B => B % 1528823808 = 20375434 ∧ sparse Nat.size remaining B = false)

private noncomputable def window (m : ℕ) : Finset ℕ := by
  classical
  exact (Ico (537243+2^11*(19683*2^(m+27+1)))
             (537243+2^11*(19683*(2*2^(m+27+1))))).filter
    (fun n => Nat.ModEq (2^11*19683) n 537243 ∧ Live n)

private theorem window_lower (m : ℕ) : tot dyadicBarrier m ≤ 4*(window m).card := by
  classical
  have order : (40310784 : ℕ).factorization 2 = 11 := by decide +kernel
  have pre : ∀ i, i ≤ 11 → 2^i ≤ shortcutSlope i 537243 := by
    simpa only [order] using row326_forced
  exact class_window_lower 537243 11 19683 16 27 m ⟨9841, by decide⟩ pre
    (by decide +kernel) (by decide +kernel)

private theorem source_shape {m n : ℕ} (mem : n ∈ window m) : n = origin (n/40310784) := by
  classical
  have res := (mem_filter.mp mem).2.1
  change n % 40310784 = 537243 % 40310784 at res
  calc
    n = n % 40310784 + 40310784*(n/40310784) := (Nat.mod_add_div ..).symm
    _ = origin (n/40310784) := by rw [res]

private theorem count_window (inc : Incidence) {m X : ℕ} (bound : 2^(m+60) ≤ X) :
    tot dyadicBarrier m ≤ 4*(removed326UpTo X).card := by
  classical
  apply (window_lower m).trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun n => parentAt (n/40310784))
  · intro n mem
    let s := n/40310784
    have shape : n = origin s := source_shape mem
    obtain ⟨interval, _, live⟩ := mem_filter.mp mem
    have high := (mem_Ico.mp interval).2
    have limit : parentAt s ≤ X := by
      have exp : (2:ℕ)^(m+27+1) = 2^m*268435456 := by
        rw [show m+27+1=m+28 by omega, pow_add]; rfl
      have cap : (2:ℕ)^(m+60) = 2^m*1152921504606846976 := by rw [pow_add]; rfl
      rw [exp] at high
      norm_num at high
      rw [cap] at bound
      unfold origin at shape
      unfold parentAt
      omega
    have here : Nat.ModEq 1528823808 (parentAt s) 20375434 := by
      unfold parentAt
      exact Nat.add_mul_mod_self_left ..
    rw [shape] at live
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, limit⟩,
      prior_support live⟩, ?_, removed_at inc s⟩
    · change 1 ≤ parentAt s
      unfold parentAt
      omega
    · exact here
  · intro a ha b hb eq
    have ea := source_shape ha
    have eb := source_shape hb
    change 20375434+1528823808*(a/40310784) = 20375434+1528823808*(b/40310784) at eq
    unfold origin at ea eb
    omega

/-- The denominator counts all parents in the original paper support at the same cutoff. -/
theorem original_positive_share (inc : Incidence) (X : ℕ) (large : 2^60 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^65*(removed326UpTo X).card := by
  classical
  have nx : X ≠ 0 := by omega
  have lx : 60 ≤ X.log2 := (Nat.le_log2 nx).mpr large
  let m := X.log2-60
  have em : m+60=X.log2 := by dsimp only [m]; omega
  have bound : 2^(m+60) ≤ X := em ▸ Nat.log2_self_le nx
  have w := count_window inc bound
  have allS := SymmetricShare.sparse_le_tot X ((by decide +kernel : 51208120046 ≤ 2^60).trans large)
  have growth := tot_add_le dyadicBarrier m 65
  rw [show m+65=X.log2+5 by omega] at growth
  calc
    _ ≤ 18822*(6*(2^65*(4*(removed326UpTo X).card))) :=
      allS.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (growth.trans (Nat.mul_le_mul_left _ w))))
    _ = _ := by ring

/-- The same fraction of the actual support remaining after the nineteen deletions. -/
theorem prior_positive_share (inc : Incidence) (X : ℕ) (large : 2^60 ≤ X) :
    (priorUpTo X).card ≤ 18822*24*2^65*(removed326UpTo X).card := by
  apply (Finset.card_le_card ?_).trans (original_positive_share inc X large)
  intro B mem
  obtain ⟨range, hit⟩ := mem_filter.mp mem
  exact mem_filter.mpr ⟨range, SourcePriceReduction.support_sub hit⟩

#print axioms original_positive_share
#print axioms prior_positive_share
end CollatzConjecture.ForwardSourceShare
