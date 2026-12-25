import Collatz.Community.Ledger.PaidShellTileCore

/- Tranche-10 R6 template audit arithmetic
   (lean-d44d826bcfb7, note n-8736ec59d2).
   Disclosure: maintainer steer calls the s=7
   template cover a bypassed link; this is an
   honestly-scoped audit core only. NOT proved:
   template sequences/validity, period facts,
   coverage of missing lifts, Period 7, R6/R7
   cover, callbacks, ChartAsk. Collatz is not
   proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.Tranche10AuditCore

/-- Adopted gains 296 + 139 + 136 = 571
    quadrupled lifts; missing 9452 - 571 = 8881. -/
theorem gains_missing :
    296 + 139 + 136 = 571 ∧ 9452 - 571 = 8881 ∧
      8881 + 571 = 9452 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Missing mod-36 class counts sum to 8881. -/
theorem mod36_sum :
    2257 + 2009 + 1725 + 1258 + 1080 + 378 + 174
      = 8881 := by norm_num

/-- Universe 497664 residues, covered 488783,
    exact density 488783/497664, between
    98/100 and 99/100. -/
theorem density :
    497664 - 8881 = 488783 ∧
      (488783 : ℚ) / 497664 > 98 / 100 ∧
      (488783 : ℚ) / 497664 < 99 / 100 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Quadrupled universe L7 = 2^10 * 3^6 = 746496;
    residues prime to 3 are 2/3 of it: 497664.
    Affine template map y -> 1 + 729y is
    injective and invariant mod 746496 under
    y -> y + 746496 up to the stated multiple.
    Which templates realise this is NOT proved. -/
theorem universe_affine :
    2 ^ 10 * 3 ^ 6 = 746496 ∧
      746496 * 2 / 3 = 497664 ∧
      Function.Injective (fun y : ℤ => 1 + 729 * y) ∧
      ∀ y : ℤ, (1 + 729 * (y + 746496)) -
        (1 + 729 * y) = 729 * 746496 := by
  refine ⟨by norm_num, by norm_num, ?_, fun y => by ring⟩
  intro a b h
  simp only at h
  omega

/-- Conditional package: disjoint gain sets of
    sizes 296, 139, 136 inside a missing set of
    size 9452 leave 8881 uncovered. Disjointness
    of the actual template gains is NOT proved. -/
theorem conditional_package {α : Type*} [DecidableEq α]
    (M A B C : Finset α) (hA : A ⊆ M) (hB : B ⊆ M)
    (hC : C ⊆ M) (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hM : M.card = 9452) (h1 : A.card = 296)
    (h2 : B.card = 139) (h3 : C.card = 136) :
    (M \ (A ∪ B ∪ C)).card = 8881 := by
  have hU : (A ∪ B ∪ C).card = 571 := by
    have hd : Disjoint (A ∪ B) C := by
      rw [Finset.disjoint_left]
      intro x hx hxC
      rcases Finset.mem_union.mp hx with hxA | hxB
      · exact Finset.disjoint_left.mp hAC hxA hxC
      · exact Finset.disjoint_left.mp hBC hxB hxC
    rw [Finset.card_union_of_disjoint hd,
      Finset.card_union_of_disjoint hAB, h1, h2, h3]
  have hsub : A ∪ B ∪ C ⊆ M :=
    Finset.union_subset (Finset.union_subset hA hB) hC
  have hdisj : Disjoint (M \ (A ∪ B ∪ C)) (A ∪ B ∪ C) := by
    rw [Finset.disjoint_left]
    intro x hx hxU
    exact (Finset.mem_sdiff.mp hx).2 hxU
  have hunion : (M \ (A ∪ B ∪ C)) ∪ (A ∪ B ∪ C) = M :=
    Finset.sdiff_union_of_subset hsub
  have h := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, hU, hM] at h
  omega

end CollatzConjecture.Tranche10AuditCore
