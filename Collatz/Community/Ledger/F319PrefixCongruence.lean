import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319PartialBridge
import Collatz.Community.Ledger.F319AncestorBridge
import Collatz.Community.Ledger.F319FinalCongruence
import Collatz.Community.Ledger.F319FeasibleAssembly

/-!
[lean-h] Stage15: intermediate odd divisibility in
prefix form.  The suffix P-value starting at odd-count b
is divisible by 3^b, so FinalCongruence of a concatenated
word U ++ V restricts to FinalCongruence of the prefix U
(cancel the invertible power of two), and hence to every
take-prefix.  Actual ancestor representation and the
cash/padding conclusion remain caller obligations;
Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319PrefixCongruence

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319PartialBridge
open CollatzConjecture.F319AncestorBridge
open CollatzConjecture.F319FinalCongruence

theorem three_pow_dvd_pvalFrom (b : ℕ) (V : List Bool) :
    3 ^ b ∣ pvalFrom b V := by
  induction V generalizing b with
  | nil => simp [pvalFrom]
  | cons a V ih =>
    cases a with
    | true =>
      show 3 ^ b ∣ pvalFrom (b + 1) V
      exact dvd_trans (pow_dvd_pow 3 (Nat.le_succ b))
        (ih (b := b + 1))
    | false =>
      show 3 ^ b ∣ 2 ^ V.length * 3 ^ b + pvalFrom b V
      exact dvd_add (dvd_mul_left _ _) (ih (b := b))

theorem finalCongruence_prefix
    {zcell : ZMod (3 ^ 5)} {U V : List Bool}
    (h : FinalCongruence zcell (U ++ V)) :
    FinalCongruence zcell U := by
  obtain ⟨r, hr, hcong⟩ := h
  refine ⟨r, hr, ?_⟩
  have hmod : 2 ^ (U ++ V).length * r ≡ pval (U ++ V)
      [MOD 3 ^ odds (U ++ V)] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    push_cast at hcong
    exact hcong
  have hlen : (U ++ V).length = U.length + V.length :=
    List.length_append
  have hodd : odds (U ++ V) = odds U + odds V :=
    odds_append U V
  have hpval : pval (U ++ V)
      = 2 ^ V.length * pval U
        + pvalFrom (odds U) V := by
    show pvalFrom 0 (U ++ V)
      = 2 ^ V.length * pvalFrom 0 U
        + pvalFrom (odds U) V
    rw [pvalFrom_append]
    simp
  have hdvdmod : 3 ^ odds U ∣ 3 ^ odds (U ++ V) := by
    rw [hodd]
    exact pow_dvd_pow 3 (Nat.le_add_right _ _)
  have hmod' := Nat.ModEq.of_dvd hdvdmod hmod
  rw [hlen, hpval] at hmod'
  haveI : NeZero (3 ^ odds U) :=
    ⟨pow_ne_zero _ (by norm_num)⟩
  have hcast : ((2 ^ (U.length + V.length) * r : ℕ)
        : ZMod (3 ^ odds U))
      = ((2 ^ V.length * pval U
          + pvalFrom (odds U) V : ℕ)
        : ZMod (3 ^ odds U)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod'
  have hzero : ((pvalFrom (odds U) V : ℕ)
        : ZMod (3 ^ odds U)) = 0 := by
    have hz := (ZMod.natCast_eq_natCast_iff
      (pvalFrom (odds U) V) 0 (3 ^ odds U)).mpr
      (Nat.modEq_zero_iff_dvd.mpr
        (three_pow_dvd_pvalFrom _ _))
    simpa using hz
  push_cast at hcast
  rw [hzero, add_zero] at hcast
  have hinv := two_pow_mul_inv_pow_general
    (odds U) V.length
  have e1 : ((2 : ZMod (3 ^ odds U))⁻¹) ^ V.length
        * ((2 : ZMod (3 ^ odds U))
            ^ (U.length + V.length) * r)
      = (2 : ZMod (3 ^ odds U)) ^ U.length * r := by
    rw [pow_add]
    calc ((2 : ZMod (3 ^ odds U))⁻¹) ^ V.length
          * ((2 : ZMod (3 ^ odds U)) ^ U.length
            * (2 : ZMod (3 ^ odds U)) ^ V.length * r)
        = ((2 : ZMod (3 ^ odds U)) ^ V.length
            * ((2 : ZMod (3 ^ odds U))⁻¹) ^ V.length)
          * ((2 : ZMod (3 ^ odds U)) ^ U.length * r) := by
          ring
      _ = (2 : ZMod (3 ^ odds U)) ^ U.length * r := by
          rw [hinv, one_mul]
  have e2 : ((2 : ZMod (3 ^ odds U))⁻¹) ^ V.length
        * ((2 : ZMod (3 ^ odds U)) ^ V.length
            * (pval U : ZMod (3 ^ odds U)))
      = (pval U : ZMod (3 ^ odds U)) := by
    calc ((2 : ZMod (3 ^ odds U))⁻¹) ^ V.length
          * ((2 : ZMod (3 ^ odds U)) ^ V.length
              * (pval U : ZMod (3 ^ odds U)))
        = ((2 : ZMod (3 ^ odds U)) ^ V.length
            * ((2 : ZMod (3 ^ odds U))⁻¹) ^ V.length)
          * (pval U : ZMod (3 ^ odds U)) := by ring
      _ = (pval U : ZMod (3 ^ odds U)) := by
          rw [hinv, one_mul]
  have hmul := congrArg
    (fun x => ((2 : ZMod (3 ^ odds U))⁻¹) ^ V.length * x)
    hcast
  rw [e1, e2] at hmul
  exact hmul

theorem finalCongruence_take
    {zcell : ZMod (3 ^ 5)} {W : List Bool} (n : ℕ)
    (h : FinalCongruence zcell W) :
    FinalCongruence zcell (W.take n) :=
  finalCongruence_prefix (by
    rw [List.take_append_drop]
    exact h)

theorem finalCongruence_take_of_feasible
    {zcell : ZMod (3 ^ 5)}
    {target : (c : ℕ) → ZMod (3 ^ (c + 1))}
    {W : List Bool} (n : ℕ)
    (hfeas : FeasibleWordC zcell target W)
    (hodds : odds W ≤ 5) :
    FinalCongruence zcell (W.take n) :=
  finalCongruence_take n
    (finalCongruence_of_feasible hfeas hodds)

end CollatzConjecture.F319PrefixCongruence
