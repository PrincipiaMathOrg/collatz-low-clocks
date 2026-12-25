import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319AncestorBridge
import Collatz.Community.Ledger.F319FinalCongruence
import Collatz.Community.Ledger.F319FinalCongruence2

/-!
[lean-h] Stage13 draft (DO NOT SUBMIT until stage12 lands
and its follow-up is taken): FinalCongruence converse for
odds >= 5 (reduce mod 3^5, residue component of feasibility),
truncation of FinalCongruence to any k <= odds, and feasible
congruence at any k <= 5.  Partial targets / actual ancestor
remain caller obligations; Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319FinalCongruence3

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319AncestorBridge
open CollatzConjecture.F319FinalCongruence
open CollatzConjecture.F319FinalCongruence2

theorem residue_of_finalCongruence_odds_ge_five
    {zcell : ZMod (3 ^ 5)} {W : List Bool}
    (hodds : 5 ≤ odds W)
    (hfc : FinalCongruence zcell W) :
    residueFrom 0 0 W = zcell := by
  obtain ⟨r, hr, hcong⟩ := hfc
  have hmod : 2 ^ W.length * r ≡ pval W
      [MOD 3 ^ odds W] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    push_cast at hcong
    exact hcong
  have hdvd : 3 ^ 5 ∣ 3 ^ odds W :=
    pow_dvd_pow 3 hodds
  have hmod' : 2 ^ W.length * r ≡ pval W [MOD 3 ^ 5] :=
    Nat.ModEq.of_dvd hdvd hmod
  have hpin : (pval W : ZMod (3 ^ 5))
      = (2 : ZMod (3 ^ 5)) ^ W.length * r := by
    have hcast : ((2 ^ W.length * r : ℕ) :
          ZMod (3 ^ 5))
        = (pval W : ZMod (3 ^ 5)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod'
    push_cast at hcast
    exact hcast.symm
  rw [residue_eq_pval, hpin,
    mul_comm ((2 : ZMod (3 ^ 5)) ^ W.length)
      (r : ZMod (3 ^ 5)), mul_assoc,
    two_pow_mul_inv_pow, mul_one, hr]

theorem finalCongruence_truncate
    {zcell : ZMod (3 ^ 5)} {W : List Bool} {k : ℕ}
    (hk : k ≤ odds W)
    (hfc : FinalCongruence zcell W) :
    ∃ r : ℕ, (r : ZMod (3 ^ 5)) = zcell
      ∧ (2 ^ W.length * r : ZMod (3 ^ k))
        = (pval W : ZMod (3 ^ k)) := by
  obtain ⟨r, hr, hcong⟩ := hfc
  refine ⟨r, hr, ?_⟩
  have hmod : 2 ^ W.length * r ≡ pval W
      [MOD 3 ^ odds W] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    push_cast at hcong
    exact hcong
  have hdvd : 3 ^ k ∣ 3 ^ odds W :=
    pow_dvd_pow 3 hk
  have hmod' : 2 ^ W.length * r ≡ pval W [MOD 3 ^ k] :=
    Nat.ModEq.of_dvd hdvd hmod
  have hcast : ((2 ^ W.length * r : ℕ) :
        ZMod (3 ^ k))
      = (pval W : ZMod (3 ^ k)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod'
  push_cast at hcast
  exact hcast

theorem feasible_congruence_of_le_five
    {zcell : ZMod (3 ^ 5)}
    {target : (c : ℕ) → ZMod (3 ^ (c + 1))}
    {W : List Bool} {k : ℕ}
    (hk : k ≤ 5)
    (hfeas : FeasibleWordC zcell target W) :
    ∃ r : ℕ, (r : ZMod (3 ^ 5)) = zcell
      ∧ (2 ^ W.length * r : ZMod (3 ^ k))
        = (pval W : ZMod (3 ^ k)) := by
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
  have hdvd : 3 ^ k ∣ 3 ^ 5 :=
    pow_dvd_pow 3 hk
  have hmod' : pval W ≡ 2 ^ W.length * r [MOD 3 ^ k] :=
    Nat.ModEq.of_dvd hdvd hmod
  have hcast : ((2 ^ W.length * r : ℕ) :
        ZMod (3 ^ k))
      = (pval W : ZMod (3 ^ k)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod'.symm
  push_cast at hcast
  exact hcast

end CollatzConjecture.F319FinalCongruence3
