import Collatz.Community.Ledger.FlatRankCycleClassification
import Collatz.Community.Ledger.RationalCycleWordPowers

/- Exact flat-profile denominators without a coprimality or integrality premise. -/
namespace CollatzConjecture.FlatProfileDenominators

open BinaryAlphabet SmallDiscrepancyCoprimality
open Fin.CommRing

theorem phaseExponent_getElem (w : List ℕ) (i : Fin w.length) :
    phaseExponent w i = w[i.val] := by
  simp only [phaseExponent, List.headD_eq_head?_getD, List.head?_rotate i.isLt,
    List.getElem?_eq_getElem i.isLt, Option.getD_some]

theorem centered_step (a : ℕ) (v : List ℕ) (i : Fin (v.length + 1)) :
    centeredPrefix (a :: v) ((finRotate (v.length + 1)) i) -
      centeredPrefix (a :: v) i =
      ((v.length + 1 : ℕ) : ℤ) * (phaseExponent (a :: v) i : ℤ) - (a :: v).sum := by
  have hs : ((a :: v).take (i.val + 1)).sum =
      ((a :: v).take i.val).sum + phaseExponent (a :: v) i := by
    rw [List.take_succ_eq_append_getElem i.isLt, List.sum_append, List.sum_singleton,
      phaseExponent_getElem]
  by_cases hi : i = Fin.last v.length
  · subst i
    have hv : ((finRotate (v.length + 1)) (Fin.last v.length)).val = 0 := by simp
    have hsum : ((a :: v).sum : ℤ) =
        (((a :: v).take v.length).sum : ℤ) +
          (phaseExponent (a :: v) (Fin.last v.length) : ℤ) := by exact_mod_cast (by simpa using hs)
    simp only [centeredPrefix, List.length_cons, hv, Fin.val_last, List.take_zero,
      List.sum_nil, Nat.cast_zero, mul_zero, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one]
    nlinarith
  · have hv : ((finRotate (v.length + 1)) i).val = i.val + 1 := coe_finRotate_of_ne_last hi
    have hsz : (((a :: v).take (i.val + 1)).sum : ℤ) =
        (((a :: v).take i.val).sum : ℤ) + (phaseExponent (a :: v) i : ℤ) := by exact_mod_cast hs
    simp only [centeredPrefix, List.length_cons, hv, Nat.cast_add, Nat.cast_one]
    rw [hsz]
    ring

theorem flat_height_zero (a : ℕ) (v : List ℕ) (hspan : SpanLt (a :: v) 1)
    (i : Fin (v.length + 1)) :
    NormalizedRankPolynomial.height v.length (a :: v).sum
      (CycleRankPolynomial.prefixData a v) i = 0 := by
  let A := CycleRankPolynomial.prefixData a v
  let s := (a :: v).sum
  have h := hspan i (NormalizedRankPolynomial.minPoint v.length s A)
  change NormalizedRankPolynomial.raw v.length s A i -
    NormalizedRankPolynomial.baseline v.length s A < (1 : ℤ) * (v.length + 1 : ℕ) at h
  rw [one_mul, ← NormalizedRankPolynomial.excess_cast] at h
  have hn : NormalizedRankPolynomial.excess v.length s A i < v.length + 1 := by exact_mod_cast h
  exact Nat.div_eq_of_lt hn

theorem rank_affine (k s : ℕ) (A : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    NormalizedRankPolynomial.rank k s A i =
      -(s : Fin (k + 1)) * i - (NormalizedRankPolynomial.baseline k s A : Fin (k + 1)) := by
  rw [NormalizedRankPolynomial.rank_cast]
  have h := congrArg (fun z : ℤ => (z : Fin (k + 1)))
    (NormalizedRankPolynomial.excess_cast k s A i)
  simpa only [Int.cast_natCast, Int.cast_sub, NormalizedRankPolynomial.raw_cast] using h

theorem rank_next (a : ℕ) (v : List ℕ) (i : Fin (v.length + 1)) :
    NormalizedRankPolynomial.rank v.length (a :: v).sum (CycleRankPolynomial.prefixData a v)
        ((finRotate (v.length + 1)) i) =
      RankLift.predecessor v.length (a :: v).sum
        (NormalizedRankPolynomial.rank v.length (a :: v).sum (CycleRankPolynomial.prefixData a v) i) := by
  rw [rank_affine, RankLift.predecessor_apply, rank_affine, finRotate_apply]
  ring

theorem exponent_eq_of_rank_eq (a : ℕ) (v : List ℕ) (hspan : SpanLt (a :: v) 1)
    {i j : Fin (v.length + 1)}
    (hij : NormalizedRankPolynomial.rank v.length (a :: v).sum (CycleRankPolynomial.prefixData a v) i =
      NormalizedRankPolynomial.rank v.length (a :: v).sum (CycleRankPolynomial.prefixData a v) j) :
    phaseExponent (a :: v) i = phaseExponent (a :: v) j := by
  let R := NormalizedRankPolynomial.rank v.length (a :: v).sum (CycleRankPolynomial.prefixData a v)
  have hc (t : Fin (v.length + 1)) :
      ((R t).val : ℤ) = centeredPrefix (a :: v) t -
        NormalizedRankPolynomial.baseline v.length (a :: v).sum (CycleRankPolynomial.prefixData a v) := by
    have h := NormalizedRankPolynomial.normalized_clock v.length (a :: v).sum
      (CycleRankPolynomial.prefixData a v) t
    rw [flat_height_zero a v hspan t] at h
    simpa only [Nat.cast_zero, mul_zero, zero_add, R, centeredPrefix,
      CycleRankPolynomial.prefixData, List.length_cons] using h
  have hnext : R ((finRotate (v.length + 1)) i) = R ((finRotate (v.length + 1)) j) := by
    simp only [R, rank_next, hij]
  have hnow : centeredPrefix (a :: v) i = centeredPrefix (a :: v) j := by
    have h := congrArg (fun t : Fin (v.length + 1) => (t.val : ℤ)) hij
    change ((R i).val : ℤ) = (R j).val at h
    rw [hc i, hc j] at h
    linarith
  have hthen : centeredPrefix (a :: v) ((finRotate (v.length + 1)) i) =
      centeredPrefix (a :: v) ((finRotate (v.length + 1)) j) := by
    have h := congrArg (fun t : Fin (v.length + 1) => (t.val : ℤ)) hnext
    rw [hc _, hc _] at h
    linarith
  have hi := centered_step a v i
  have hj := centered_step a v j
  have hn : (0 : ℤ) < v.length + 1 := by positivity
  have he : (phaseExponent (a :: v) i : ℤ) = phaseExponent (a :: v) j := by
    push_cast at hi hj
    nlinarith
  exact_mod_cast he

theorem exponent_iterate_getElem (a : ℕ) (v : List ℕ) (i t : Fin (v.length + 1)) :
    phaseExponent (a :: v) ((finRotate (v.length + 1))^[t.val] i) =
      ((a :: v).rotate i.val)[t.val]'(by simpa using t.isLt) := by
  rw [← finCycle_eq_finRotate_iterate, finCycle_apply, phaseExponent_getElem, List.getElem_rotate]
  simp only [Fin.val_add, Nat.add_comm]

theorem rotation_eq_of_rank_eq (a : ℕ) (v : List ℕ) (hspan : SpanLt (a :: v) 1)
    {i j : Fin (v.length + 1)}
    (hij : NormalizedRankPolynomial.rank v.length (a :: v).sum (CycleRankPolynomial.prefixData a v) i =
      NormalizedRankPolynomial.rank v.length (a :: v).sum (CycleRankPolynomial.prefixData a v) j) :
    (a :: v).rotate i.val = (a :: v).rotate j.val := by
  have hr (t : ℕ) :
      NormalizedRankPolynomial.rank v.length (a :: v).sum (CycleRankPolynomial.prefixData a v)
        ((finRotate (v.length + 1))^[t] i) =
      NormalizedRankPolynomial.rank v.length (a :: v).sum (CycleRankPolynomial.prefixData a v)
        ((finRotate (v.length + 1))^[t] j) := by
    induction t with
    | zero => exact hij
    | succ t ih =>
      simp only [Function.iterate_succ_apply', rank_next, ih]
  apply List.ext_getElem
  · simp only [List.length_rotate]
  · intro t ht _
    have htn : t < v.length + 1 := by simpa using ht
    have he := exponent_eq_of_rank_eq a v hspan (hr t)
    simpa only [exponent_iterate_getElem a v i ⟨t, htn⟩,
      exponent_iterate_getElem a v j ⟨t, htn⟩] using he

/-- Coprimality follows from a flat primitive word itself; no arithmetic cycle,
positive-letter, denominator or integrality assumption is needed. -/
theorem coprime_of_primitive_flat (w : List ℕ) (hw : w ≠ [])
    (hp : PrimitiveRotations w) (hspan : SpanLt w 1) : Nat.Coprime w.length w.sum := by
  cases w with
  | nil => contradiction
  | cons a v =>
    let A := CycleRankPolynomial.prefixData a v
    let R := NormalizedRankPolynomial.rank v.length (a :: v).sum A
    have hinj : Function.Injective R := fun _ _ h => hp (rotation_eq_of_rank_eq a v hspan h)
    obtain ⟨i, hi⟩ := (Finite.surjective_of_injective hinj) (R 0 + 1)
    dsimp only [R] at hi
    rw [rank_affine, rank_affine] at hi
    have hprod : ((a :: v).sum : Fin (v.length + 1)) * (-i) = 1 := by linear_combination hi
    have hprod' : ((a :: v).sum : ZMod (v.length + 1)) * (ZMod.finEquiv (v.length + 1) (-i)) = 1 := by
      have h := congrArg (ZMod.finEquiv (v.length + 1)) hprod
      simpa only [map_mul, map_natCast, map_one] using h
    have hu : IsUnit ((a :: v).sum : ZMod (v.length + 1)) :=
      isUnit_iff_exists_inv.mpr ⟨_, hprod'⟩
    exact ((ZMod.isUnit_iff_coprime (a :: v).sum (v.length + 1)).mp hu).symm

open CycleWordPowers

theorem span_base_of_power (u : List ℕ) {m c : ℕ} (hm : 0 < m)
    (hspan : SpanLt (wordPower u m) c) : SpanLt u c := by
  intro i j
  have hlen : u.length ≤ (wordPower u m).length := by
    rw [wordPower_length]
    nlinarith
  let I : Fin (wordPower u m).length := ⟨i.val, lt_of_lt_of_le i.isLt hlen⟩
  let J : Fin (wordPower u m).length := ⟨j.val, lt_of_lt_of_le j.isLt hlen⟩
  have hpref (t : ℕ) (ht : t ≤ u.length) : (wordPower u m).take t = u.take t := by
    cases m with
    | zero => omega
    | succ m =>
      change (u ++ wordPower u m).take t = u.take t
      exact List.take_append_of_le_length ht
  have hcenter (t : Fin u.length) (T : Fin (wordPower u m).length) (he : T.val = t.val) :
      centeredPrefix (wordPower u m) T = (m : ℤ) * centeredPrefix u t := by
    simp only [centeredPrefix, wordPower_length, wordPower_sum, he, hpref t.val t.isLt.le,
      Nat.cast_mul]
    ring
  have h := hspan I J
  rw [hcenter i I rfl, hcenter j J rfl, wordPower_length, Nat.cast_mul] at h
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  change centeredPrefix u i - centeredPrefix u j < (c : ℤ) * u.length
  nlinarith

open PrimitiveWordFactorization

/-- Every flat word has an actual coprime flat core, with its exact multiplicity
and rational cycle root derived. No integrality is assumed. -/
theorem exists_flat_primitive_core (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hspan : SpanLt w 1) :
    ∃ u : List ℕ,
      PrimitiveFactor w u (w.length.gcd w.sum) ∧ SpanLt u 1 ∧
      Nat.Coprime u.length u.sum ∧ 0 < cycleDenominator u ∧ cycleRoot u = cycleRoot w := by
  obtain ⟨u, m, hrf⟩ := RationalCycleWordPowers.exists_rational_primitive_factor w hd
  let hf := hrf.toPrimitiveFactor
  have hsu : SpanLt u 1 := span_base_of_power u hf.multiplicity_pos (by rwa [← hf.power_eq])
  have hc := coprime_of_primitive_flat u hf.nonempty hf.primitive hsu
  have hg : w.length.gcd w.sum = m := by rw [hf.gcd_eq, show u.length.gcd u.sum = 1 from hc, mul_one]
  exact ⟨u, hg.symm ▸ hf, hsu, hc, hrf.denominator_pos, hrf.root_eq⟩

/-- The exact denominator theorem now covers noncoprime and repeated flat words.
The common shape gcd accounts for ALL cancellation caused by repetition. -/
theorem denominator_eq_reduced_shape (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hspan : SpanLt w 1) :
    (cycleRoot w).den =
      2 ^ (w.sum / w.length.gcd w.sum) - 3 ^ (w.length / w.length.gcd w.sum) := by
  obtain ⟨u, hf, hsu, hc, hdu, hr⟩ := exists_flat_primitive_core w hd hspan
  rw [← hr, FlatRankCycleClassification.denominator_eq_full_of_span_lt_one u hdu hc hsu,
    cycleDenominatorNat, hf.length_quotient, hf.sum_quotient]

/-- At coprime shapes the universal formula recovers the prior full denominator. -/
theorem denominator_eq_full (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hspan : SpanLt w 1) (hc : Nat.Coprime w.length w.sum) :
    (cycleRoot w).den = cycleDenominatorNat w := by
  simpa only [show w.length.gcd w.sum = 1 from hc, Nat.div_one, cycleDenominatorNat]
    using denominator_eq_reduced_shape w hd hspan

theorem wordPower_singleton (a m : ℕ) : wordPower [a] m = List.replicate m a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change a :: wordPower [a] m = List.replicate (m + 1) a
    rw [ih, List.replicate_succ]

/-- Primitivity and positive-letter hypotheses are removed from the previous
flat integer-cycle classification. -/
theorem integral_iff_repeat_two (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hspan : SpanLt w 1) :
    (cycleRoot w).den = 1 ↔ w = wordPower [2] (w.length.gcd w.sum) := by
  obtain ⟨u, hf, hsu, hc, hdu, hr⟩ := exists_flat_primitive_core w hd hspan
  constructor
  · intro hint
    have hfull := FlatRankCycleClassification.denominator_eq_full_of_span_lt_one u hdu hc hsu
    have hD : cycleDenominatorNat u = 1 := hfull.symm.trans (by rwa [hr])
    have hlen := cycleDenominatorNat_eq_one_length hdu hD
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
    have hpow : (2 : ℕ) ^ a = 2 ^ 2 := by
      have h := cycleDenominatorNat_add [a] hdu
      norm_num only [List.sum_singleton, List.length_singleton, hD, pow_one] at h
      exact h.symm
    have ha : a = 2 := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) hpow
    simpa only [ha] using hf.power_eq
  · intro hw
    have hdp : 0 < cycleDenominator (wordPower [2] (w.length.gcd w.sum)) := by rwa [← hw]
    rw [hw, RationalCycleWordPowers.root_power_eq_base [2] (w.length.gcd w.sum) hdp]
    norm_num [cycleRoot, cycleDenominator, wordNumerator]

theorem integral_iff_replicate_two (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hspan : SpanLt w 1) :
    (cycleRoot w).den = 1 ↔ w = List.replicate w.length 2 := by
  constructor
  · intro hi
    have hw := (integral_iff_repeat_two w hd hspan).mp hi
    have hlen := congrArg List.length hw
    simp only [wordPower_length, List.length_singleton, Nat.mul_one] at hlen
    calc
      w = wordPower [2] (w.length.gcd w.sum) := hw
      _ = List.replicate (w.length.gcd w.sum) 2 := wordPower_singleton 2 _
      _ = List.replicate w.length 2 := congrArg (fun n => List.replicate n 2) hlen.symm
  · intro hw
    apply (integral_iff_repeat_two w hd hspan).mpr
    have hs : w.sum = 2 * w.length := by rw [hw]; simp [List.sum_replicate, Nat.mul_comm]
    have hg : w.length.gcd w.sum = w.length := by rw [hs]; simp
    simpa only [hg, wordPower_singleton] using hw

/-- The original root-one conclusion holds for all flat integral words,
without coprimality, primitivity or positive-letter assumptions. -/
theorem root_eq_one_of_flat_integral (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hspan : SpanLt w 1) (hint : (cycleRoot w).den = 1) : cycleRoot w = 1 := by
  have hw := (integral_iff_repeat_two w hd hspan).mp hint
  have hdp : 0 < cycleDenominator (wordPower [2] (w.length.gcd w.sum)) := by rwa [← hw]
  rw [hw, RationalCycleWordPowers.root_power_eq_base [2] (w.length.gcd w.sum) hdp]
  norm_num [cycleRoot, cycleDenominator, wordNumerator]

/-- Direct original-word consumer: every nonempty closed integer flat word is
exactly a repetition of the trivial exponent two. -/
theorem affineWord_eq_replicate_two {w : List ℕ} {x : ℕ} (hw : w ≠ [])
    (hword : AffineWord w x x) (hspan : SpanLt w 1) : w = List.replicate w.length 2 := by
  have hd := cycleDenominator_pos_of_affineWord hw hword
  have hr := cycleRoot_of_affineWord hw hword
  exact (integral_iff_replicate_two w hd hspan).mp (by simp [hr])

/-- A noncoprime, nonintegral instance newly covered by the universal formula. -/
theorem repeated_flat_example :
    SpanLt [1, 2, 2, 1, 2, 2] 1 ∧
      ([1, 2, 2, 1, 2, 2] : List ℕ).length.gcd ([1, 2, 2, 1, 2, 2] : List ℕ).sum = 2 ∧
      cycleDenominatorNat [1, 2, 2, 1, 2, 2] = 295 ∧
      (cycleRoot [1, 2, 2, 1, 2, 2]).den = 5 ∧
      cycleRoot [1, 2, 2, 1, 2, 2] = 23 / 5 := by
  constructor
  · unfold SpanLt centeredPrefix
    decide
  · norm_num [cycleDenominatorNat, cycleRoot, cycleDenominator, wordNumerator]


#print axioms phaseExponent_getElem
#print axioms centered_step
#print axioms flat_height_zero
#print axioms rank_affine
#print axioms rank_next
#print axioms exponent_eq_of_rank_eq
#print axioms exponent_iterate_getElem
#print axioms rotation_eq_of_rank_eq
#print axioms coprime_of_primitive_flat
#print axioms span_base_of_power
#print axioms exists_flat_primitive_core
#print axioms denominator_eq_reduced_shape
#print axioms denominator_eq_full
#print axioms wordPower_singleton
#print axioms integral_iff_repeat_two
#print axioms integral_iff_replicate_two
#print axioms root_eq_one_of_flat_integral
#print axioms affineWord_eq_replicate_two
#print axioms repeated_flat_example

end CollatzConjecture.FlatProfileDenominators
