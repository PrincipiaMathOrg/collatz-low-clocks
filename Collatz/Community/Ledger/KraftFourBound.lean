import Collatz.Community.Ledger.KraftCardinality
import Collatz.Community.Ledger.FiniteKraftCodes
import Collatz.Community.Ledger.GeneralMatchingCycles

namespace CollatzConjecture.KraftFourBound

open scoped BigOperators
open CollatzConjecture.MatchingBlocks

theorem card_le_four_pow {ι : Type} [Fintype ι]
    (a : ι → ℕ) (L : ℕ) (offset : Fin L → Equiv.Perm ι)
    (ha : ∀ i, 0 < a i)
    (hbudget : ∑ i, a i ≤ 2 * Fintype.card ι)
    (hinj : Function.Injective (fun i => fun t : Fin L => a (offset t i))) :
    Fintype.card ι ≤ 4 ^ L := by
  have hb : ∑ i, blockCost a L offset i ≤ (2 * L) * Fintype.card ι := by
    rw [sum_blockCost]
    calc
      L * ∑ i, a i ≤ L * (2 * Fintype.card ι) := Nat.mul_le_mul_left L hbudget
      _ = (2 * L) * Fintype.card ι := by ring
  have hk := KraftCardinality.card_le_two_pow_of_kraft (blockCost a L offset) (2 * L) hb
    (KraftCodes.finite_kraft a L offset ha hinj)
  simpa only [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide] using hk

open CollatzConjecture.BinaryAlphabet CollatzConjecture.BinaryRounded

/-- Complete exponent blocks repeat in distinct rotations once 4^L is below
the primitive positive word's length. This does not assert a linear-size match. -/
theorem exists_matching_rotation_prefix_four_pow (w : List ℕ) (L : ℕ)
    (hpos : ∀ a ∈ w, 0 < a) (hbudget : w.sum ≤ 2 * w.length)
    (hlen : L ≤ w.length) (hlarge : 4 ^ L < w.length) (hp : PrimitiveRotations w) :
    ∃ i j : Fin w.length, w.rotate i.val ≠ w.rotate j.val ∧
      (w.rotate i.val).take L = (w.rotate j.val).take L := by
  classical
  by_contra hnone
  let offset : Fin L → Equiv.Perm (Fin w.length) := fun t => (finRotate w.length) ^ t.val
  have hb : ∑ i : Fin w.length, phaseExponent w i ≤ 2 * Fintype.card (Fin w.length) := by
    simpa only [sum_phaseExponent, Fintype.card_fin] using hbudget
  have hinj : Function.Injective
      (fun i => fun t : Fin L => phaseExponent w (offset t i)) := by
    intro i j he
    by_contra hne
    have hentries : ∀ t < L,
        phaseExponent w ((finRotate w.length : Fin w.length → Fin w.length)^[t] i) =
        phaseExponent w ((finRotate w.length : Fin w.length → Fin w.length)^[t] j) := by
      intro t ht
      simpa only [offset, Equiv.Perm.coe_pow] using congrFun he ⟨t, ht⟩
    have hm := profileWord_eq_of_entries (finRotate w.length) (phaseExponent w) hentries
    apply hnone
    refine ⟨i, j, fun heq => hne (hp heq), ?_⟩
    simpa only [profileWord_phaseExponent w L hlen] using hm
  have hc := card_le_four_pow (phaseExponent w) L offset (phaseExponent_pos w hpos) hb hinj
  have hc' : w.length ≤ 4 ^ L := by simpa only [Fintype.card_fin] using hc
  omega

#print axioms card_le_four_pow
#print axioms exists_matching_rotation_prefix_four_pow

end CollatzConjecture.KraftFourBound
