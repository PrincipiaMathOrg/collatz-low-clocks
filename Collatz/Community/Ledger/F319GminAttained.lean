import Mathlib
import Collatz.Community.Ledger.F319GminTable
import Collatz.Community.Ledger.F319WordOfSeq

/-!
[lean-h] Stage7 draft (DO NOT SUBMIT until F319WordOfSeq
lands and ancestor-representation follow-up is taken):
gmin attainability as a word minimum.  For even d=0..20
the gmin_lower_d* bound is attained by an explicit
feasible word (witness sequence via wordOfSeq), so gmin
is the exact minimum evens count, not only a lower bound.
Ancestor representation remains caller obligation;
Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319GminAttained

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319GminTable
open CollatzConjecture.F319WordOfSeq

theorem gmin_attained_d0 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 0) (targetC 0) W
        ∧ evens W = 4 := by
  obtain ⟨hfeas, hevens⟩ :=
    feasibleWordC_wordOfSeq (L := [0, 2, 2, 3])
      (by decide) (by decide) gmin_witness_d0
  exact ⟨wordOfSeq [0, 2, 2, 3], hfeas, hevens⟩

theorem gmin_min_d0 :
    (∃ W : List Bool,
      FeasibleWordC (zcellC 0) (targetC 0) W
        ∧ evens W = 4)
    ∧ ∀ W : List Bool,
      FeasibleWordC (zcellC 0) (targetC 0) W →
        4 ≤ evens W := by
  refine ⟨gmin_attained_d0, fun W hW => ?_⟩
  by_contra hlt
  push_neg at hlt
  exact gmin_lower_d0 hlt hW

theorem gmin_attained_d2 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 2) (targetC 2) W
        ∧ evens W = 7 := by
  obtain ⟨hfeas, hevens⟩ :=
    feasibleWordC_wordOfSeq (L := [0, 0, 0, 1, 2, 2, 3])
      (by decide) (by decide) gmin_witness_d2
  exact ⟨wordOfSeq [0, 0, 0, 1, 2, 2, 3], hfeas, hevens⟩

theorem gmin_min_d2 :
    (∃ W : List Bool,
      FeasibleWordC (zcellC 2) (targetC 2) W
        ∧ evens W = 7)
    ∧ ∀ W : List Bool,
      FeasibleWordC (zcellC 2) (targetC 2) W →
        7 ≤ evens W := by
  refine ⟨gmin_attained_d2, fun W hW => ?_⟩
  by_contra hlt
  push_neg at hlt
  exact gmin_lower_d2 hlt hW

theorem gmin_attained_d4 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 4) (targetC 4) W
        ∧ evens W = 5 := by
  obtain ⟨hfeas, hevens⟩ :=
    feasibleWordC_wordOfSeq (L := [0, 1, 2, 2, 3])
      (by decide) (by decide) gmin_witness_d4
  exact ⟨wordOfSeq [0, 1, 2, 2, 3], hfeas, hevens⟩

theorem gmin_min_d4 :
    (∃ W : List Bool,
      FeasibleWordC (zcellC 4) (targetC 4) W
        ∧ evens W = 5)
    ∧ ∀ W : List Bool,
      FeasibleWordC (zcellC 4) (targetC 4) W →
        5 ≤ evens W := by
  refine ⟨gmin_attained_d4, fun W hW => ?_⟩
  by_contra hlt
  push_neg at hlt
  exact gmin_lower_d4 hlt hW

theorem gmin_attained_d6 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 6) (targetC 6) W
        ∧ evens W = 2 := by
  obtain ⟨hfeas, hevens⟩ :=
    feasibleWordC_wordOfSeq (L := [0, 2])
      (by decide) (by decide) gmin_witness_d6
  exact ⟨wordOfSeq [0, 2], hfeas, hevens⟩

theorem gmin_min_d6 :
    (∃ W : List Bool,
      FeasibleWordC (zcellC 6) (targetC 6) W
        ∧ evens W = 2)
    ∧ ∀ W : List Bool,
      FeasibleWordC (zcellC 6) (targetC 6) W →
        2 ≤ evens W := by
  refine ⟨gmin_attained_d6, fun W hW => ?_⟩
  by_contra hlt
  push_neg at hlt
  exact gmin_lower_d6 hlt hW

theorem gmin_attained_d8 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 8) (targetC 8) W
        ∧ evens W = 9 := by
  obtain ⟨hfeas, hevens⟩ :=
    feasibleWordC_wordOfSeq (L := [0, 0, 0, 0, 0, 2, 2, 2, 3])
      (by decide) (by decide) gmin_witness_d8
  exact ⟨wordOfSeq [0, 0, 0, 0, 0, 2, 2, 2, 3], hfeas, hevens⟩

theorem gmin_min_d8 :
    (∃ W : List Bool,
      FeasibleWordC (zcellC 8) (targetC 8) W
        ∧ evens W = 9)
    ∧ ∀ W : List Bool,
      FeasibleWordC (zcellC 8) (targetC 8) W →
        9 ≤ evens W := by
  refine ⟨gmin_attained_d8, fun W hW => ?_⟩
  by_contra hlt
  push_neg at hlt
  exact gmin_lower_d8 hlt hW

theorem gmin_attained_d10 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 10) (targetC 10) W
        ∧ evens W = 4 := by
  obtain ⟨hfeas, hevens⟩ :=
    feasibleWordC_wordOfSeq (L := [0, 0, 0, 2])
      (by decide) (by decide) gmin_witness_d10
  exact ⟨wordOfSeq [0, 0, 0, 2], hfeas, hevens⟩

theorem gmin_min_d10 :
    (∃ W : List Bool,
      FeasibleWordC (zcellC 10) (targetC 10) W
        ∧ evens W = 4)
    ∧ ∀ W : List Bool,
      FeasibleWordC (zcellC 10) (targetC 10) W →
        4 ≤ evens W := by
  refine ⟨gmin_attained_d10, fun W hW => ?_⟩
  by_contra hlt
  push_neg at hlt
  exact gmin_lower_d10 hlt hW

theorem gmin_attained_d12 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 12) (targetC 12) W
        ∧ evens W = 4 := by
  obtain ⟨hfeas, hevens⟩ :=
    feasibleWordC_wordOfSeq (L := [0, 1, 1, 2])
      (by decide) (by decide) gmin_witness_d12
  exact ⟨wordOfSeq [0, 1, 1, 2], hfeas, hevens⟩

theorem gmin_min_d12 :
    (∃ W : List Bool,
      FeasibleWordC (zcellC 12) (targetC 12) W
        ∧ evens W = 4)
    ∧ ∀ W : List Bool,
      FeasibleWordC (zcellC 12) (targetC 12) W →
        4 ≤ evens W := by
  refine ⟨gmin_attained_d12, fun W hW => ?_⟩
  by_contra hlt
  push_neg at hlt
  exact gmin_lower_d12 hlt hW

theorem gmin_attained_d14 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 14) (targetC 14) W
        ∧ evens W = 7 := by
  obtain ⟨hfeas, hevens⟩ :=
    feasibleWordC_wordOfSeq (L := [0, 0, 0, 1, 2, 3, 4])
      (by decide) (by decide) gmin_witness_d14
  exact ⟨wordOfSeq [0, 0, 0, 1, 2, 3, 4], hfeas, hevens⟩

theorem gmin_min_d14 :
    (∃ W : List Bool,
      FeasibleWordC (zcellC 14) (targetC 14) W
        ∧ evens W = 7)
    ∧ ∀ W : List Bool,
      FeasibleWordC (zcellC 14) (targetC 14) W →
        7 ≤ evens W := by
  refine ⟨gmin_attained_d14, fun W hW => ?_⟩
  by_contra hlt
  push_neg at hlt
  exact gmin_lower_d14 hlt hW

theorem gmin_attained_d16 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 16) (targetC 16) W
        ∧ evens W = 5 := by
  obtain ⟨hfeas, hevens⟩ :=
    feasibleWordC_wordOfSeq (L := [0, 1, 1, 1, 3])
      (by decide) (by decide) gmin_witness_d16
  exact ⟨wordOfSeq [0, 1, 1, 1, 3], hfeas, hevens⟩

theorem gmin_min_d16 :
    (∃ W : List Bool,
      FeasibleWordC (zcellC 16) (targetC 16) W
        ∧ evens W = 5)
    ∧ ∀ W : List Bool,
      FeasibleWordC (zcellC 16) (targetC 16) W →
        5 ≤ evens W := by
  refine ⟨gmin_attained_d16, fun W hW => ?_⟩
  by_contra hlt
  push_neg at hlt
  exact gmin_lower_d16 hlt hW

theorem gmin_attained_d18 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 18) (targetC 18) W
        ∧ evens W = 3 := by
  obtain ⟨hfeas, hevens⟩ :=
    feasibleWordC_wordOfSeq (L := [0, 3, 4])
      (by decide) (by decide) gmin_witness_d18
  exact ⟨wordOfSeq [0, 3, 4], hfeas, hevens⟩

theorem gmin_min_d18 :
    (∃ W : List Bool,
      FeasibleWordC (zcellC 18) (targetC 18) W
        ∧ evens W = 3)
    ∧ ∀ W : List Bool,
      FeasibleWordC (zcellC 18) (targetC 18) W →
        3 ≤ evens W := by
  refine ⟨gmin_attained_d18, fun W hW => ?_⟩
  by_contra hlt
  push_neg at hlt
  exact gmin_lower_d18 hlt hW

theorem gmin_attained_d20 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 20) (targetC 20) W
        ∧ evens W = 4 := by
  obtain ⟨hfeas, hevens⟩ :=
    feasibleWordC_wordOfSeq (L := [0, 0, 0, 1])
      (by decide) (by decide) gmin_witness_d20
  exact ⟨wordOfSeq [0, 0, 0, 1], hfeas, hevens⟩

theorem gmin_min_d20 :
    (∃ W : List Bool,
      FeasibleWordC (zcellC 20) (targetC 20) W
        ∧ evens W = 4)
    ∧ ∀ W : List Bool,
      FeasibleWordC (zcellC 20) (targetC 20) W →
        4 ≤ evens W := by
  refine ⟨gmin_attained_d20, fun W hW => ?_⟩
  by_contra hlt
  push_neg at hlt
  exact gmin_lower_d20 hlt hW

end CollatzConjecture.F319GminAttained
