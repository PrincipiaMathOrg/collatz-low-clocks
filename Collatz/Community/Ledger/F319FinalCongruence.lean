import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319GminTable
import Collatz.Community.Ledger.F319WordOfSeq
import Collatz.Community.Ledger.F319AncestorBridge
import Collatz.Community.Ledger.F319CashAttained

/-!
[lean-h] Stage11: FinalCongruence bridge.  A feasible word
with odds <= 5 satisfies FinalCongruence (reduce the mod-243
P pin mod 3^odds), and for even d=0..20 the gmin-attaining
witness word (odds <= 4) is feasible with FinalCongruence.
Actual ancestor representation / intermediate odd
divisibility for odds > 5 remains caller obligation;
Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319FinalCongruence

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319GminTable
open CollatzConjecture.F319WordOfSeq
open CollatzConjecture.F319AncestorBridge

theorem finalCongruence_of_feasible
    {zcell : ZMod (3 ^ 5)}
    {target : (c : ℕ) → ZMod (3 ^ (c + 1))}
    {W : List Bool}
    (hfeas : FeasibleWordC zcell target W)
    (hodds : odds W ≤ 5) :
    FinalCongruence zcell W := by
  have hr : ((zcell.val : ℕ) : ZMod (3 ^ 5)) = zcell := by
    simp
  set r := zcell.val with hr_def
  refine ⟨r, hr, ?_⟩
  have hpin := pval_eq_of_feasibleWordC hfeas
  rw [← hr] at hpin
  have hmod : pval W ≡ 2 ^ W.length * r [MOD 3 ^ 5] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    push_cast at hpin
    exact hpin
  have hdvd : 3 ^ odds W ∣ 3 ^ 5 :=
    pow_dvd_pow 3 hodds
  have hmod' : pval W ≡ 2 ^ W.length * r
      [MOD 3 ^ odds W] :=
    Nat.ModEq.of_dvd hdvd hmod
  have hcast : ((2 ^ W.length * r : ℕ) :
        ZMod (3 ^ odds W))
      = (pval W : ZMod (3 ^ odds W)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod'.symm
  push_cast at hcast
  exact hcast

theorem final_congruence_attained_d0 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 0) (targetC 0) W
        ∧ evens W = 4
        ∧ FinalCongruence (zcellC 0) W := by
  obtain ⟨hfeas, hevens⟩ :=
    feasibleWordC_wordOfSeq (L := [0, 2, 2, 3])
      (by decide) (by decide) gmin_witness_d0
  exact ⟨wordOfSeq [0, 2, 2, 3], hfeas, hevens,
    finalCongruence_of_feasible hfeas (by decide)⟩

theorem final_congruence_attained_d2 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 2) (targetC 2) W
        ∧ evens W = 7
        ∧ FinalCongruence (zcellC 2) W := by
  obtain ⟨hfeas, hevens⟩ :=
    feasibleWordC_wordOfSeq (L := [0, 0, 0, 1, 2, 2, 3])
      (by decide) (by decide) gmin_witness_d2
  exact ⟨wordOfSeq [0, 0, 0, 1, 2, 2, 3], hfeas, hevens,
    finalCongruence_of_feasible hfeas (by decide)⟩

theorem final_congruence_attained_d4 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 4) (targetC 4) W
        ∧ evens W = 5
        ∧ FinalCongruence (zcellC 4) W := by
  obtain ⟨hfeas, hevens⟩ :=
    feasibleWordC_wordOfSeq (L := [0, 1, 2, 2, 3])
      (by decide) (by decide) gmin_witness_d4
  exact ⟨wordOfSeq [0, 1, 2, 2, 3], hfeas, hevens,
    finalCongruence_of_feasible hfeas (by decide)⟩

theorem final_congruence_attained_d6 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 6) (targetC 6) W
        ∧ evens W = 2
        ∧ FinalCongruence (zcellC 6) W := by
  obtain ⟨hfeas, hevens⟩ :=
    feasibleWordC_wordOfSeq (L := [0, 2])
      (by decide) (by decide) gmin_witness_d6
  exact ⟨wordOfSeq [0, 2], hfeas, hevens,
    finalCongruence_of_feasible hfeas (by decide)⟩

theorem final_congruence_attained_d8 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 8) (targetC 8) W
        ∧ evens W = 9
        ∧ FinalCongruence (zcellC 8) W := by
  obtain ⟨hfeas, hevens⟩ :=
    feasibleWordC_wordOfSeq (L := [0, 0, 0, 0, 0, 2, 2, 2, 3])
      (by decide) (by decide) gmin_witness_d8
  exact ⟨wordOfSeq [0, 0, 0, 0, 0, 2, 2, 2, 3], hfeas, hevens,
    finalCongruence_of_feasible hfeas (by decide)⟩

theorem final_congruence_attained_d10 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 10) (targetC 10) W
        ∧ evens W = 4
        ∧ FinalCongruence (zcellC 10) W := by
  obtain ⟨hfeas, hevens⟩ :=
    feasibleWordC_wordOfSeq (L := [0, 0, 0, 2])
      (by decide) (by decide) gmin_witness_d10
  exact ⟨wordOfSeq [0, 0, 0, 2], hfeas, hevens,
    finalCongruence_of_feasible hfeas (by decide)⟩

theorem final_congruence_attained_d12 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 12) (targetC 12) W
        ∧ evens W = 4
        ∧ FinalCongruence (zcellC 12) W := by
  obtain ⟨hfeas, hevens⟩ :=
    feasibleWordC_wordOfSeq (L := [0, 1, 1, 2])
      (by decide) (by decide) gmin_witness_d12
  exact ⟨wordOfSeq [0, 1, 1, 2], hfeas, hevens,
    finalCongruence_of_feasible hfeas (by decide)⟩

theorem final_congruence_attained_d14 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 14) (targetC 14) W
        ∧ evens W = 7
        ∧ FinalCongruence (zcellC 14) W := by
  obtain ⟨hfeas, hevens⟩ :=
    feasibleWordC_wordOfSeq (L := [0, 0, 0, 1, 2, 3, 4])
      (by decide) (by decide) gmin_witness_d14
  exact ⟨wordOfSeq [0, 0, 0, 1, 2, 3, 4], hfeas, hevens,
    finalCongruence_of_feasible hfeas (by decide)⟩

theorem final_congruence_attained_d16 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 16) (targetC 16) W
        ∧ evens W = 5
        ∧ FinalCongruence (zcellC 16) W := by
  obtain ⟨hfeas, hevens⟩ :=
    feasibleWordC_wordOfSeq (L := [0, 1, 1, 1, 3])
      (by decide) (by decide) gmin_witness_d16
  exact ⟨wordOfSeq [0, 1, 1, 1, 3], hfeas, hevens,
    finalCongruence_of_feasible hfeas (by decide)⟩

theorem final_congruence_attained_d18 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 18) (targetC 18) W
        ∧ evens W = 3
        ∧ FinalCongruence (zcellC 18) W := by
  obtain ⟨hfeas, hevens⟩ :=
    feasibleWordC_wordOfSeq (L := [0, 3, 4])
      (by decide) (by decide) gmin_witness_d18
  exact ⟨wordOfSeq [0, 3, 4], hfeas, hevens,
    finalCongruence_of_feasible hfeas (by decide)⟩

theorem final_congruence_attained_d20 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 20) (targetC 20) W
        ∧ evens W = 4
        ∧ FinalCongruence (zcellC 20) W := by
  obtain ⟨hfeas, hevens⟩ :=
    feasibleWordC_wordOfSeq (L := [0, 0, 0, 1])
      (by decide) (by decide) gmin_witness_d20
  exact ⟨wordOfSeq [0, 0, 0, 1], hfeas, hevens,
    finalCongruence_of_feasible hfeas (by decide)⟩

end CollatzConjecture.F319FinalCongruence
