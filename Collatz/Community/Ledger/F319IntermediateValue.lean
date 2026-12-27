import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319PartialBridge
import Collatz.Community.Ledger.F319PrefixCongruence

/-!
[lean-h] Stage16 draft, DO NOT SUBMIT until stage15 lands
and its follow-up is taken; proof untested locally.
Intermediate ancestor value, same witness r: for
FinalCongruence (U ++ V) there are r and integers x q with
2^|U| r = pval U + 3^(odds U) x,
pvalFrom (odds U) V = 3^(odds U) q, and
q = 2^|V| x in ZMod (3^(odds V)).
Actual ancestor representation and cash/padding remain
caller obligations; Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319IntermediateValue

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319PartialBridge
open CollatzConjecture.F319PrefixCongruence

theorem exists_intermediate_value
    {zcell : ZMod (3 ^ 5)} {U V : List Bool}
    (h : FinalCongruence zcell (U ++ V)) :
    ∃ (r : ℕ) (x q : ℤ),
      (r : ZMod (3 ^ 5)) = zcell
      ∧ (2 ^ U.length * r : ℤ)
          = pval U + 3 ^ odds U * x
      ∧ (pvalFrom (odds U) V : ℤ) = 3 ^ odds U * q
      ∧ (q : ZMod (3 ^ odds V))
          = 2 ^ V.length * (x : ZMod (3 ^ odds V)) := by
  obtain ⟨r, hr, hcong⟩ := h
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
  -- Full-word congruence as a Nat.ModEq.
  have hmod : 2 ^ (U ++ V).length * r ≡ pval (U ++ V)
      [MOD 3 ^ odds (U ++ V)] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    push_cast at hcong
    exact hcong
  rw [hlen, hodd, hpval] at hmod
  -- Suffix quotient q.
  obtain ⟨qN, hqN⟩ := three_pow_dvd_pvalFrom (odds U) V
  -- Reduce mod 3^(odds U) and cancel 2^|V| (same r).
  have hdvdmod : 3 ^ odds U ∣ 3 ^ (odds U + odds V) :=
    pow_dvd_pow 3 (Nat.le_add_right _ _)
  have hmod' := Nat.ModEq.of_dvd hdvdmod hmod
  have hzero : pvalFrom (odds U) V ≡ 0 [MOD 3 ^ odds U] :=
    Nat.modEq_zero_iff_dvd.mpr
      (three_pow_dvd_pvalFrom _ _)
  have hpre : 2 ^ (U.length + V.length) * r
      ≡ 2 ^ V.length * pval U [MOD 3 ^ odds U] := by
    exact hmod'.trans (by
      simpa using hzero.add_left (2 ^ V.length * pval U))
  have hcancel : 2 ^ U.length * r ≡ pval U
      [MOD 3 ^ odds U] := by
    have h1 : 2 ^ V.length * (2 ^ U.length * r)
        ≡ 2 ^ V.length * pval U [MOD 3 ^ odds U] := by
      have e : 2 ^ (U.length + V.length) * r
          = 2 ^ V.length * (2 ^ U.length * r) := by
        rw [pow_add]; ring
      rw [e] at hpre
      exact hpre
    -- Cancel the unit 2^|V| in ZMod (3^(odds U)).
    haveI : NeZero (3 ^ odds U) :=
      ⟨pow_ne_zero _ (by norm_num)⟩
    have hz : ((2 ^ V.length * (2 ^ U.length * r) : ℕ)
          : ZMod (3 ^ odds U))
        = ((2 ^ V.length * pval U : ℕ)
          : ZMod (3 ^ odds U)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
    push_cast at hz
    have hinv := two_pow_mul_inv_pow_general
      (odds U) V.length
    have hmul := congrArg
      (fun y => ((2 : ZMod (3 ^ odds U))⁻¹) ^ V.length * y)
      hz
    rw [show ((2 : ZMod (3 ^ odds U))⁻¹) ^ V.length
          * ((2 : ZMod (3 ^ odds U)) ^ V.length
            * ((2 : ZMod (3 ^ odds U)) ^ U.length * r))
        = (2 : ZMod (3 ^ odds U)) ^ U.length * r from by
        calc ((2 : ZMod (3 ^ odds U))⁻¹) ^ V.length
              * ((2 : ZMod (3 ^ odds U)) ^ V.length
                * ((2 : ZMod (3 ^ odds U)) ^ U.length * r))
            = ((2 : ZMod (3 ^ odds U)) ^ V.length
                * ((2 : ZMod (3 ^ odds U))⁻¹) ^ V.length)
              * ((2 : ZMod (3 ^ odds U)) ^ U.length * r) := by
              ring
          _ = (2 : ZMod (3 ^ odds U)) ^ U.length * r := by
              rw [hinv, one_mul]] at hmul
    rw [show ((2 : ZMod (3 ^ odds U))⁻¹) ^ V.length
          * ((2 : ZMod (3 ^ odds U)) ^ V.length
            * (pval U : ZMod (3 ^ odds U)))
        = (pval U : ZMod (3 ^ odds U)) from by
        calc ((2 : ZMod (3 ^ odds U))⁻¹) ^ V.length
              * ((2 : ZMod (3 ^ odds U)) ^ V.length
                * (pval U : ZMod (3 ^ odds U)))
            = ((2 : ZMod (3 ^ odds U)) ^ V.length
                * ((2 : ZMod (3 ^ odds U))⁻¹) ^ V.length)
              * (pval U : ZMod (3 ^ odds U)) := by ring
          _ = (pval U : ZMod (3 ^ odds U)) := by
              rw [hinv, one_mul]] at hmul
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact hmul
  -- Intermediate value x from the prefix congruence.
  obtain ⟨x, hx⟩ := Int.ModEq.dvd
    (a := ((2 ^ U.length * r : ℕ) : ℤ))
    (b := (pval U : ℤ)) (n := (3 ^ odds U : ℕ)) (by
      exact_mod_cast hcancel)
  refine ⟨r, -x, (qN : ℤ), hr, ?_, ?_, ?_⟩
  · -- hx : pval U - 2^|U| r = 3^(odds U) * x
    push_cast at hx ⊢
    linarith [hx]
  · rw [hqN]; push_cast; ring
  · -- Full congruence divided by 3^(odds U).
    have hfull := Nat.ModEq.dvd hmod
    -- hfull : (3^(odds U + odds V) : ℤ) ∣
    --   (2^|V| pval U + pvalFrom) - 2^(|U|+|V|) r
    have hdiv : (3 ^ odds V : ℤ)
        ∣ (qN : ℤ) - 2 ^ V.length * (-x) := by
      have hne : (3 : ℤ) ^ odds U ≠ 0 :=
        pow_ne_zero _ (by norm_num)
      have hmul : (3 : ℤ) ^ odds U * 3 ^ odds V
          ∣ (3 : ℤ) ^ odds U
            * ((qN : ℤ) - 2 ^ V.length * (-x)) := by
        have e1 : (3 : ℤ) ^ odds U * 3 ^ odds V
            = ((3 ^ (odds U + odds V) : ℕ) : ℤ) := by
          push_cast; rw [pow_add]
        rw [e1]
        convert hfull using 1
        push_cast at hx ⊢
        rw [hqN]
        push_cast
        -- algebra from hx, pow_add
        have e2 : (2 : ℤ) ^ (U.length + V.length) * r
            = 2 ^ V.length * (2 ^ U.length * r) := by
          rw [pow_add]; ring
        rw [e2]
        have hx2 := congrArg
          (fun y : ℤ => (2 : ℤ) ^ V.length * y) hx
        ring_nf at hx2 ⊢
        linarith [hx2]
      exact (mul_dvd_mul_iff_left hne).mp hmul
    have hmodeq : (qN : ℤ) ≡ 2 ^ V.length * (-x)
        [ZMOD (3 ^ odds V : ℕ)] :=
      Int.modEq_iff_dvd.mpr (by
        obtain ⟨k, hk⟩ := hdiv
        refine ⟨-k, ?_⟩
        push_cast
        ring_nf at hk ⊢
        linarith [hk])
    have hz := (ZMod.intCast_eq_intCast_iff
      (qN : ℤ) (2 ^ V.length * (-x)) (3 ^ odds V)).mpr
      hmodeq
    push_cast at hz ⊢
    exact hz

end CollatzConjecture.F319IntermediateValue
