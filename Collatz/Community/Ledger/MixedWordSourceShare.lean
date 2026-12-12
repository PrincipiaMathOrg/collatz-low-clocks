import Collatz.Community.Ledger.MixedWordSourceFamily
import Collatz.Community.Ledger.SymmetricShare

/-! The row-5755 progression accounts for a positive fraction of the parents
in the support retained by the first two filters at every sufficiently large physical cutoff. -/

namespace CollatzConjecture.MixedWordSourceShare

open Finset FullHorizonOccupancy FullHorizonShare MixedWordSourceFamily
open TriplingOneFamilySparseRequests

/-- Parents up to the physical cutoff in the support left by the first two filters. -/
abbrev priorUpTo (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter (fun B => sparse Nat.size ForwardSourceCofinal.remaining B = true)

/-- Members of the preceding support on the row-5755 progression deleted by the mixed filter. -/
abbrev removed5755UpTo (X : ℕ) : Finset ℕ :=
  (priorUpTo X).filter (fun B => B % 7962624 = 3304810 ∧ sparse Nat.size MixedAffineSourceRule.remaining B = false)

private noncomputable def window (m : ℕ) : Finset ℕ := by
  classical
  exact (Ico (4957215+2^14*(729*2^(m+18+1)))
             (4957215+2^14*(729*(2*2^(m+18+1))))).filter
    (fun n => Nat.ModEq (2^14*729) n 4957215 ∧ Live n)

private theorem window_lower (m : ℕ) : tot dyadicBarrier m ≤ 4*(window m).card := by
  classical
  exact class_window_lower 4957215 14 729 11 18 m ⟨364, by decide⟩ forced
    (by decide +kernel) (by decide +kernel)

private theorem source_shape {m n : ℕ} (mem : n ∈ window m) : n = origin (n/11943936) := by
  classical
  have res := (mem_filter.mp mem).2.1
  change n % 11943936 = 4957215 % 11943936 at res
  calc
    n = n % 11943936 + 11943936*(n/11943936) := (Nat.mod_add_div ..).symm
    _ = origin (n/11943936) := by rw [res]

private theorem count_window (inc : Incidence 3304810 7962624) {m X : ℕ} (bound : 2^(m+43) ≤ X) :
    tot dyadicBarrier m ≤ 4*(removed5755UpTo X).card := by
  classical
  apply (window_lower m).trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun n => parentAt (n/11943936))
  · intro n mem
    let s := n/11943936
    have shape : n = origin s := source_shape mem
    obtain ⟨interval, _, live⟩ := mem_filter.mp mem
    have high := (mem_Ico.mp interval).2
    have limit : parentAt s ≤ X := by
      have exp : (2:ℕ)^(m+18+1) = 2^m*524288 := by
        rw [show m+18+1=m+19 by omega, pow_add]; rfl
      have cap : (2:ℕ)^(m+43) = 2^m*8796093022208 := by rw [pow_add]; rfl
      rw [exp] at high
      norm_num at high
      rw [cap] at bound
      unfold origin at shape
      unfold parentAt
      omega
    have here : Nat.ModEq 7962624 (parentAt s) 3304810 := by
      unfold parentAt
      exact Nat.add_mul_mod_self_left ..
    rw [shape] at live
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, limit⟩,
      earlier_of_live live⟩, ?_, removed_at inc s⟩
    · change 1 ≤ parentAt s
      unfold parentAt
      omega
    · exact here
  · intro a ha b hb eq
    have ea := source_shape ha
    have eb := source_shape hb
    change 3304810+7962624*(a/11943936) = 3304810+7962624*(b/11943936) at eq
    unfold origin at ea eb
    omega

/-- The denominator counts all parents in the original paper support at the same cutoff. -/
theorem original_positive_share (inc : Incidence 3304810 7962624) (X : ℕ) (large : 2^43 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^48*(removed5755UpTo X).card := by
  classical
  have nx : X ≠ 0 := by omega
  have lx : 43 ≤ X.log2 := (Nat.le_log2 nx).mpr large
  let m := X.log2-43
  have em : m+43=X.log2 := by dsimp only [m]; omega
  have bound : 2^(m+43) ≤ X := em ▸ Nat.log2_self_le nx
  have w := count_window inc bound
  have allS := SymmetricShare.sparse_le_tot X ((by decide +kernel : 51208120046 ≤ 2^43).trans large)
  have growth := tot_add_le dyadicBarrier m 48
  rw [show m+48=X.log2+5 by omega] at growth
  calc
    _ ≤ 18822*(6*(2^48*(4*(removed5755UpTo X).card))) :=
      allS.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (growth.trans (Nat.mul_le_mul_left _ w))))
    _ = _ := by ring

/-- The same fraction of the actual support remaining after the two preceding filters. -/
theorem prior_positive_share (inc : Incidence 3304810 7962624) (X : ℕ) (large : 2^43 ≤ X) :
    (priorUpTo X).card ≤ 18822*24*2^48*(removed5755UpTo X).card := by
  apply (Finset.card_le_card ?_).trans (original_positive_share inc X large)
  intro B mem
  obtain ⟨range, hit⟩ := mem_filter.mp mem
  obtain ⟨r, prior, live⟩ := List.any_eq_true.mp hit
  have retained : SourcePriceReduction.Support B :=
    List.any_eq_true.mpr ⟨r, (List.mem_filter.mp prior).1, live⟩
  exact mem_filter.mpr ⟨range, SourcePriceReduction.support_sub retained⟩

#print axioms original_positive_share
#print axioms prior_positive_share
end CollatzConjecture.MixedWordSourceShare
