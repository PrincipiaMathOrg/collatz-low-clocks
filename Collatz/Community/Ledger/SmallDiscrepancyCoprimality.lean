import Mathlib
import Collatz.Community.Ledger.CyclicLabelOrder
import Collatz.Community.Ledger.NormalizedRankPolynomial
import Collatz.Community.Ledger.BinaryAlphabetCycles
import Collatz.Community.Ledger.CycleRankFactorCosts

/-!
# Primitive integral cycles of discrepancy span below three

The centered prefixes, canonical minimum, ranks, heights and integer lifted
states are constructed from the actual cycle word. Small forcing preserves
the order inside a rank fibre, so the finite cyclic order lemma makes ranks
injective. Thus the length and total exponent are coprime.
-/

namespace CollatzConjecture.SmallDiscrepancyCoprimality

open Fin.CommRing
open BinaryAlphabet

/-- The centered prefix multiplied by the word length, with no division or rounding. -/
def centeredPrefix (w : List ℕ) (i : Fin w.length) : ℤ :=
  (w.length : ℤ) * ((w.take i.val).sum : ℤ) - (i.val : ℤ) * (w.sum : ℤ)

/-- Exact pairwise formulation of discrepancy span strictly below a natural bound. -/
def SpanLt (w : List ℕ) (c : ℕ) : Prop :=
  ∀ i j : Fin w.length,
    centeredPrefix w i - centeredPrefix w j < (c : ℤ) * (w.length : ℤ)

private def prefixes (a : ℕ) (v : List ℕ) (i : Fin (v.length + 1)) : ℕ :=
  ((a :: v).take i.val).sum

private theorem phaseExponent_eq_getElem (w : List ℕ) (i : Fin w.length) :
    phaseExponent w i = w[i.val] := by
  simp only [phaseExponent, List.headD_eq_head?_getD, List.head?_rotate i.isLt,
    List.getElem?_eq_getElem i.isLt, Option.getD_some]

private theorem phaseHeight_odd (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hint : (cycleRoot w).den = 1) (hpos : ∀ a ∈ w, 0 < a) (i : Fin w.length) :
    Odd (phaseHeight w i) := by
  have ha : 0 < phaseExponent w i := by
    rw [phaseExponent_eq_getElem]
    exact hpos _ (List.getElem_mem i.isLt)
  have he := phaseHeight_edge w hd i
  rw [hint] at he
  have ht : 2 ∣ 3 * phaseHeight w i + 1 := by
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _
  rw [Nat.odd_iff]
  have hm := Nat.mod_eq_zero_of_dvd ht
  omega

private theorem raw_step (a : ℕ) (v : List ℕ) (i : Fin (v.length + 1)) :
    NormalizedRankPolynomial.raw v.length (a :: v).sum (prefixes a v)
        ((finRotate (v.length + 1)) i) -
      NormalizedRankPolynomial.raw v.length (a :: v).sum (prefixes a v) i =
      ((v.length + 1 : ℕ) : ℤ) * (phaseExponent (a :: v) i : ℤ) -
        ((a :: v).sum : ℤ) := by
  have hs : ((a :: v).take (i.val + 1)).sum =
      ((a :: v).take i.val).sum + phaseExponent (a :: v) i := by
    rw [List.take_succ_eq_append_getElem i.isLt, List.sum_append, List.sum_singleton,
      phaseExponent_eq_getElem]
  by_cases hi : i = Fin.last v.length
  · subst i
    have hv : ((finRotate (v.length + 1)) (Fin.last v.length)).val = 0 := by
      simp
    have hsum : ((a :: v).sum : ℤ) =
        (((a :: v).take v.length).sum : ℤ) +
          (phaseExponent (a :: v) (Fin.last v.length) : ℤ) := by
      exact_mod_cast (by simpa using hs)
    simp only [NormalizedRankPolynomial.raw, prefixes, hv, Fin.val_last,
      List.take_zero, List.sum_nil, Nat.cast_zero, mul_zero, zero_mul, sub_zero,
      Nat.cast_add, Nat.cast_one]
    nlinarith
  · have hv : ((finRotate (v.length + 1)) i).val = i.val + 1 :=
      coe_finRotate_of_ne_last hi
    have hsz : (((a :: v).take (i.val + 1)).sum : ℤ) =
        (((a :: v).take i.val).sum : ℤ) + (phaseExponent (a :: v) i : ℤ) := by
      exact_mod_cast hs
    simp only [NormalizedRankPolynomial.raw, prefixes, hv, Nat.cast_add, Nat.cast_one]
    rw [hsz]
    ring

private theorem rank_affine (k s : ℕ) (A : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    NormalizedRankPolynomial.rank k s A i =
      -(s : Fin (k + 1)) * i -
        (NormalizedRankPolynomial.baseline k s A : Fin (k + 1)) := by
  rw [NormalizedRankPolynomial.rank_cast]
  have h := congrArg (fun z : ℤ => (z : Fin (k + 1)))
    (NormalizedRankPolynomial.excess_cast k s A i)
  simpa only [Int.cast_natCast, Int.cast_sub, NormalizedRankPolynomial.raw_cast] using h

private theorem rank_step (a : ℕ) (v : List ℕ) (i : Fin (v.length + 1)) :
    NormalizedRankPolynomial.rank v.length (a :: v).sum (prefixes a v)
        ((finRotate (v.length + 1)) i) =
      RankLift.predecessor v.length (a :: v).sum
        (NormalizedRankPolynomial.rank v.length (a :: v).sum (prefixes a v) i) := by
  rw [rank_affine, RankLift.predecessor_apply, rank_affine, finRotate_apply]
  ring

private theorem height_step (a : ℕ) (v : List ℕ) (i : Fin (v.length + 1)) :
    RankLift.wrap v.length (a :: v).sum
        (NormalizedRankPolynomial.rank v.length (a :: v).sum (prefixes a v) i) +
      NormalizedRankPolynomial.height v.length (a :: v).sum (prefixes a v)
        ((finRotate (v.length + 1)) i) =
      phaseExponent (a :: v) i +
        NormalizedRankPolynomial.height v.length (a :: v).sum (prefixes a v) i := by
  let n := v.length + 1
  let s := (a :: v).sum
  let A := prefixes a v
  let R := NormalizedRankPolynomial.rank v.length s A
  let H := NormalizedRankPolynomial.height v.length s A
  let j := (finRotate n) i
  have hi := NormalizedRankPolynomial.normalized_clock v.length s A i
  have hj := NormalizedRankPolynomial.normalized_clock v.length s A j
  change (n : ℤ) * (H i : ℤ) + ((R i).val : ℤ) =
    NormalizedRankPolynomial.raw v.length s A i -
      NormalizedRankPolynomial.baseline v.length s A at hi
  change (n : ℤ) * (H j : ℤ) + ((R j).val : ℤ) =
    NormalizedRankPolynomial.raw v.length s A j -
      NormalizedRankPolynomial.baseline v.length s A at hj
  have hd := raw_step a v i
  have hw := RankLift.wrap_identity v.length s (R i)
  have hrs : R j = RankLift.predecessor v.length s (R i) := rank_step a v i
  rw [← hrs] at hw
  have hwz : ((R i).val : ℤ) + (n : ℤ) *
      (RankLift.wrap v.length s (R i) : ℤ) =
      (s : ℤ) + ((R j).val : ℤ) := by exact_mod_cast hw
  have hc : (n : ℤ) *
      ((RankLift.wrap v.length s (R i) : ℤ) + (H j : ℤ)) =
      (n : ℤ) * ((phaseExponent (a :: v) i : ℤ) + (H i : ℤ)) := by
    linear_combination hj - hi + hd + hwz
  have he := mul_left_cancel₀ (show (n : ℤ) ≠ 0 by dsimp [n]; positivity) hc
  exact_mod_cast he

private theorem height_le_two (a : ℕ) (v : List ℕ) (hspan : SpanLt (a :: v) 3)
    (i : Fin (v.length + 1)) :
    NormalizedRankPolynomial.height v.length (a :: v).sum (prefixes a v) i ≤ 2 := by
  let A := prefixes a v
  let s := (a :: v).sum
  have hs := hspan i (NormalizedRankPolynomial.minPoint v.length s A)
  change NormalizedRankPolynomial.raw v.length s A i -
    NormalizedRankPolynomial.baseline v.length s A <
      (3 : ℤ) * ((v.length + 1 : ℕ) : ℤ) at hs
  rw [← NormalizedRankPolynomial.excess_cast] at hs
  have hsn : NormalizedRankPolynomial.excess v.length s A i < 3 * (v.length + 1) := by
    exact_mod_cast hs
  change NormalizedRankPolynomial.excess v.length s A i / (v.length + 1) ≤ 2
  have := (Nat.div_lt_iff_lt_mul (by omega : 0 < v.length + 1)).mpr hsn
  omega

private theorem coprime_of_rank_injective (k s : ℕ) (A : Fin (k + 1) → ℕ)
    (hinj : Function.Injective (NormalizedRankPolynomial.rank k s A)) :
    Nat.Coprime (k + 1) s := by
  obtain ⟨i, hi⟩ := (Finite.surjective_of_injective hinj)
    (NormalizedRankPolynomial.rank k s A 0 + 1)
  rw [rank_affine, rank_affine] at hi
  have hprod : (s : Fin (k + 1)) * (-i) = 1 := by
    linear_combination hi
  have hprod' : (s : ZMod (k + 1)) * (ZMod.finEquiv (k + 1) (-i)) = 1 := by
    have h := congrArg (ZMod.finEquiv (k + 1)) hprod
    simpa only [map_mul, map_natCast, map_one] using h
  have hu : IsUnit (s : ZMod (k + 1)) :=
    isUnit_iff_exists_inv.mpr ⟨_, hprod'⟩
  exact ((ZMod.isUnit_iff_coprime s (k + 1)).mp hu).symm

/-- Every actual primitive integral cycle below discrepancy span three has coprime shape. -/
theorem coprime_of_span_lt_three (w : List ℕ)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hint : (cycleRoot w).den = 1) (hprim : PrimitiveRotations w)
    (hspan : SpanLt w 3) : Nat.Coprime w.length w.sum := by
  cases w with
  | nil => simp [cycleDenominator] at hd
  | cons a v =>
    let n := v.length + 1
    let s := (a :: v).sum
    let A := prefixes a v
    let R := NormalizedRankPolynomial.rank v.length s A
    let H := NormalizedRankPolynomial.height v.length s A
    let x := phaseHeight (a :: v)
    let Y := fun i => 2 ^ H i * x i
    have hY : Function.Injective Y :=
      CyclicLabelOrder.dyadic_lift_injective H x (phaseHeight_odd (a :: v) hd hint hpos)
        (phaseHeight_injective (a :: v) hd hpos hprim)
    have hrec : ∀ i, (2 : ℕ) ^ RankLift.wrap v.length s (R i) *
        Y ((finRotate n) i) = 3 * Y i + 2 ^ H i := by
      intro i
      have he := phaseHeight_edge (a :: v) hd i
      rw [hint] at he
      have hc := height_step a v i
      change RankLift.wrap v.length s (R i) + H ((finRotate n) i) =
        phaseExponent (a :: v) i + H i at hc
      dsimp [Y]
      rw [← mul_assoc, ← pow_add, hc, pow_add]
      calc
        2 ^ phaseExponent (a :: v) i * 2 ^ H i * x ((finRotate n) i) =
            2 ^ H i * (2 ^ phaseExponent (a :: v) i * x ((finRotate n) i)) := by ring
        _ = _ := by rw [show 2 ^ phaseExponent (a :: v) i * x ((finRotate n) i) =
          3 * x i + 1 from he]; ring
    have htrans : ∀ i j : Fin n, ∃ m : ℕ, (finRotate n : Fin n → Fin n)^[m] i = j := by
      intro i j
      refine ⟨(j - i).val, ?_⟩
      rw [← finCycle_eq_finRotate_iterate]
      simp only [finCycle_apply]
      abel
    have hr : Function.Injective R :=
      CyclicLabelOrder.label_injective_of_small_forcing (finRotate n) R
        (RankLift.predecessor v.length s) H Y
        (fun r => 2 ^ RankLift.wrap v.length s r) hY (rank_step a v)
        (RankLift.predecessor v.length s).injective (height_le_two a v hspan)
        (fun _ => pow_pos (by decide) _) hrec htrans
    exact coprime_of_rank_injective v.length s A hr

/-- A noncoprime primitive integral cycle must have two actual prefixes separated by three. -/
theorem exists_wide_prefixes_of_not_coprime (w : List ℕ)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hint : (cycleRoot w).den = 1) (hprim : PrimitiveRotations w)
    (hncop : ¬Nat.Coprime w.length w.sum) :
    ∃ i j : Fin w.length,
      (3 : ℤ) * (w.length : ℤ) ≤ centeredPrefix w i - centeredPrefix w j := by
  by_contra! h
  exact hncop (coprime_of_span_lt_three w hpos hd hint hprim h)

/-- Unconditional shape restriction on every primitive positive integer cycle candidate. -/
theorem coprime_or_wide (w : List ℕ)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hint : (cycleRoot w).den = 1) (hprim : PrimitiveRotations w) :
    Nat.Coprime w.length w.sum ∨
      ∃ i j : Fin w.length,
        (3 : ℤ) * (w.length : ℤ) ≤ centeredPrefix w i - centeredPrefix w j := by
  by_cases hc : Nat.Coprime w.length w.sum
  · exact Or.inl hc
  · exact Or.inr (exists_wide_prefixes_of_not_coprime w hpos hd hint hprim hc)

/-- Narrow primitive integer cycles supply the previous rank-polynomial inputs
without any coprimality hypothesis. -/
theorem integral_rank_lift_of_span_lt_three (w : List ℕ)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hint : (cycleRoot w).den = 1) (hprim : PrimitiveRotations w)
    (hspan : SpanLt w 3) :
    ∃ a : ℤ,
      Int.ModEq (cycleDenominatorNat w : ℤ) (a ^ w.length) 2 ∧
      Int.ModEq (cycleDenominatorNat w : ℤ) (a ^ w.sum) 3 ∧
      (cycleDenominatorNat w : ℤ) ∣ (CycleRankPolynomial.polynomial w).eval a := by
  exact CycleRankPolynomial.integral_root_lift w hd
    (coprime_of_span_lt_three w hpos hd hint hprim hspan) hint

end CollatzConjecture.SmallDiscrepancyCoprimality
