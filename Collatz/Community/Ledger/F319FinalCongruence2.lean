import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319AncestorBridge
import Collatz.Community.Ledger.F319FinalCongruence

/-!
[lean-h] Stage12 draft (DO NOT SUBMIT until stage11 lands
and follow-up taken): truncated FinalCongruence for any
feasible word (mod 3^(min odds 5)), and converse at
odds = 5 (FinalCongruence gives the residue component of
feasibility).  Partial targets / actual ancestor remain
caller obligations; Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319FinalCongruence2

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319AncestorBridge
open CollatzConjecture.F319FinalCongruence

theorem truncated_final_congruence_of_feasible
    {zcell : ZMod (3 ^ 5)}
    {target : (c : ℕ) → ZMod (3 ^ (c + 1))}
    {W : List Bool}
    (hfeas : FeasibleWordC zcell target W) :
    ∃ r : ℕ, (r : ZMod (3 ^ 5)) = zcell
      ∧ (2 ^ W.length * r :
          ZMod (3 ^ min (odds W) 5))
        = (pval W : ZMod (3 ^ min (odds W) 5)) := by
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
  have hdvd : 3 ^ min (odds W) 5 ∣ 3 ^ 5 :=
    pow_dvd_pow 3 (Nat.min_le_right _ _)
  have hmod' : pval W ≡ 2 ^ W.length * r
      [MOD 3 ^ min (odds W) 5] :=
    Nat.ModEq.of_dvd hdvd hmod
  have hcast : ((2 ^ W.length * r : ℕ) :
        ZMod (3 ^ min (odds W) 5))
      = (pval W : ZMod (3 ^ min (odds W) 5)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod'.symm
  push_cast at hcast
  exact hcast

theorem residue_of_finalCongruence_odds_five
    {zcell : ZMod (3 ^ 5)} {W : List Bool}
    (hodds : odds W = 5)
    (hfc : FinalCongruence zcell W) :
    residueFrom 0 0 W = zcell := by
  obtain ⟨r, hr, hcong⟩ := hfc
  rw [hodds] at hcong
  rw [residue_eq_pval]
  have hpin : (pval W : ZMod (3 ^ 5))
      = (2 : ZMod (3 ^ 5)) ^ W.length * r := by
    have h := hcong
    push_cast at h
    exact h.symm
  rw [hpin, mul_comm ((2 : ZMod (3 ^ 5)) ^ W.length)
      (r : ZMod (3 ^ 5)), mul_assoc,
    two_pow_mul_inv_pow, mul_one, hr]

end CollatzConjecture.F319FinalCongruence2
