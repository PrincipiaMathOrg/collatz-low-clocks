import Mathlib
import Collatz.Community.Ledger.MultiplierObstructionRank
import Collatz.Community.Ledger.MultiplierObstructionProfile
import Collatz.Community.Ledger.MultiplierObstructionModular
import Collatz.Community.Ledger.BinaryAlphabetCycles
import Collatz.Community.Ledger.KummerRMSBound
import Collatz.Community.Ledger.KummerEnergyScale
import Collatz.Community.Ledger.CycleRankEnergy

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 4096

private theorem multiplier_natCast_sq_lt_sq {a b : ℕ} (h : a < b) :
    (a : ℝ) ^ 2 < (b : ℝ) ^ 2 :=
  (sq_lt_sq₀ (Nat.cast_nonneg a) (Nat.cast_nonneg b)).2
    ((Nat.cast_lt (α := ℝ)).mpr h)

private theorem multiplier_lt_half_power (k D : ℕ) (E : ℝ)
    (hE : 0 < E) (hbound : (D : ℝ) ^ 2 < E ^ k) :
    (D : ℝ) < E ^ ((k : ℝ) / 2) := by
  have hp := Real.rpow_pos_of_pos hE ((k : ℝ) / 2)
  apply (sq_lt_sq₀ (Nat.cast_nonneg D) hp.le).mp
  rw [CollatzConjecture.KummerEnergyScale.half_power_sq k hE]
  exact hbound

namespace CollatzConjecture.WideMultiplierObstructionWitness

open Polynomial
open scoped BigOperators

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

def height (r : ℕ) : ℕ :=
  if r = 0 ∨ r = 148 then 0 else
  if r = 234 ∨ r = 86 then 2 else
  if r = 191 ∨ r = 43 then 1 else 3
def prefixRank (i : ℕ) : ℕ := (105 * i) % 253
def prefixValue (i : ℕ) : ℕ := (401 * i + prefixRank i) / 253 + height (prefixRank i)
def word : List ℕ := List.ofFn (fun i : Fin 253 => prefixValue (i.val + 1) - prefixValue i.val)
def shapeDenominator : ℕ := 2 ^ 401 - 3 ^ 253

noncomputable def rankPolynomial : ℤ[X] :=
  ∑ r ∈ Finset.range 253, monomial r ((2 : ℤ) ^ height r)

theorem height_zero : height 0 = 0 := by decide
theorem prefix_zero : prefixValue 0 = 0 := by decide
theorem word_length : word.length = 253 := by
  change (List.ofFn (fun i : Fin 253 => prefixValue (i.val + 1) - prefixValue i.val)).length = 253
  exact List.length_ofFn
theorem word_sum : word.sum = 401 := by decide
theorem word_count_one : word.count 1 = 108 := by decide

theorem word_letters : ∀ a ∈ word, a = 1 ∨ a = 2 ∨ a = 5 := by decide

theorem word_coprime : Nat.Coprime word.length word.sum := by
  rw [word_length, word_sum]
  decide

theorem word_denominator : cycleDenominatorNat word = shapeDenominator := by
  rw [cycleDenominatorNat, word_sum, word_length]
  rfl

theorem shapeDenominator_pos : 0 < shapeDenominator := by decide

theorem word_denominator_pos : 0 < cycleDenominator word := by
  simp only [cycleDenominator, word_sum, word_length]
  decide

theorem prefix_sum (i : Fin 254) : (word.take i.val).sum = prefixValue i.val := by
  have h : ∀ j : Fin 254, (word.take j.val).sum = prefixValue j.val := by decide
  exact h i

theorem raw_prefix (i : Fin 253) :
    (253 : ℤ) * (prefixValue i.val : ℤ) - (i.val : ℤ) * 401 =
      (prefixRank i.val : ℤ) + 253 * (height (prefixRank i.val) : ℤ) := by
  have h : ∀ j : Fin 253,
      (253 : ℤ) * (prefixValue j.val : ℤ) - (j.val : ℤ) * 401 =
        (prefixRank j.val : ℤ) + 253 * (height (prefixRank j.val) : ℤ) := by decide
  exact h i

theorem raw_prefix_upper (i : Fin 253) :
    prefixRank i.val + 253 * height (prefixRank i.val) ≤ 1011 := by
  have h : ∀ j : Fin 253,
      prefixRank j.val + 253 * height (prefixRank j.val) ≤ 1011 := by decide
  exact h i

theorem raw_prefix_max : prefixRank 53 + 253 * height (prefixRank 53) = 1011 := by decide

theorem wide_span : 3 * 253 < 1011 := by decide

theorem coeff_rankPolynomial (r : ℕ) :
    rankPolynomial.coeff r = if r < 253 then (2 : ℤ) ^ height r else 0 := by
  classical
  simp [rankPolynomial, coeff_monomial, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_range]

theorem rankPolynomial_ne_zero : rankPolynomial ≠ 0 := by
  have h : rankPolynomial.coeff 0 = 1 := by
    rw [coeff_rankPolynomial]
    simp only [show 0 < 253 by decide, ite_true, height_zero, pow_zero]
  intro hz
  rw [hz] at h
  simp at h

theorem rankPolynomial_natDegree_lt : rankPolynomial.natDegree < 253 := by
  have h : rankPolynomial.degree < ((253 : ℕ) : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro r hr
    rw [coeff_rankPolynomial, ite_eq_right (by omega)]
  rw [degree_eq_natDegree rankPolynomial_ne_zero] at h
  exact_mod_cast h

theorem shape_and_density_screens :
    200 * word.sum < 317 * word.length ∧
      83 * word.length < 200 * word.count 1 := by
  rw [word_sum, word_length, word_count_one]
  decide

end CollatzConjecture.WideMultiplierObstructionWitness

namespace CollatzConjecture.WideMultiplierObstructionWitness

open scoped BigOperators

theorem word_minimum : CycleRankPolynomial.minimum word = 0 := by
  apply MultiplierObstructionWitness.minimum_eq_zero_of_nonneg word
    (CycleRankPolynomial.word_nonempty word word_denominator_pos)
  intro i
  have hi : i.val < 253 := by simpa only [word_length] using i.isLt
  have hp := prefix_sum (⟨i.val, by omega⟩ : Fin 254)
  have hr := raw_prefix (⟨i.val, hi⟩ : Fin 253)
  conv_rhs =>
    lhs
    lhs
    rw [word_length]
  conv_rhs =>
    rhs
    rhs
    rw [word_sum]
  rw [hp]
  norm_num only [Nat.cast_ofNat]
  rw [hr]
  positivity

theorem actual_rank_polynomial : CycleRankPolynomial.polynomial word = rankPolynomial := by
  rw [MultiplierObstructionWitness.polynomial_eq_chronological,
    word_length, word_sum, word_minimum]
  simp only [sub_zero]
  calc
    (∑ i : Fin 253,
        Polynomial.monomial
          (((253 : ℤ) * ((word.take i.val).sum : ℤ) - (i.val : ℤ) * 401).toNat % 253)
          ((2 : ℤ) ^
            (((253 : ℤ) * ((word.take i.val).sum : ℤ) - (i.val : ℤ) * 401).toNat / 253))) =
      ∑ i : Fin 253, Polynomial.monomial (prefixRank i.val)
        ((2 : ℤ) ^ height (prefixRank i.val)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hp := prefix_sum (⟨i.val, by omega⟩ : Fin 254)
      rw [hp, raw_prefix i]
      have hc :
          ((prefixRank i.val : ℤ) + 253 * (height (prefixRank i.val) : ℤ)).toNat =
            prefixRank i.val + 253 * height (prefixRank i.val) := by
        have hcast :
            (prefixRank i.val : ℤ) + 253 * (height (prefixRank i.val) : ℤ) =
              ((prefixRank i.val + 253 * height (prefixRank i.val) : ℕ) : ℤ) := by
          push_cast
          ring
        rw [hcast]
        rfl
      rw [hc]
      have hr : prefixRank i.val < 253 := Nat.mod_lt _ (by decide)
      have hm : (prefixRank i.val + 253 * height (prefixRank i.val)) % 253 =
          prefixRank i.val := by omega
      have hd : (prefixRank i.val + 253 * height (prefixRank i.val)) / 253 =
          height (prefixRank i.val) := by omega
      rw [hm, hd]
    _ = ∑ r : Fin 253, Polynomial.monomial r.val ((2 : ℤ) ^ height r.val) :=
      Equiv.sum_comp MultiplierObstructionWitness.prefixRankEquiv
        (fun r : Fin 253 => Polynomial.monomial r.val ((2 : ℤ) ^ height r.val))
    _ = rankPolynomial := by
      rw [Fin.sum_univ_eq_sum_range
        (fun r : ℕ => Polynomial.monomial r ((2 : ℤ) ^ height r))]
      rfl

theorem actual_raw_prefix_nonneg (i : Fin 253) :
    0 ≤ (253 : ℤ) * ((word.take i.val).sum : ℤ) - (i.val : ℤ) * 401 := by
  rw [prefix_sum (⟨i.val, by omega⟩ : Fin 254), raw_prefix i]
  positivity

theorem actual_raw_prefix_max :
    (253 : ℤ) * ((word.take 53).sum : ℤ) - 53 * 401 = 1011 := by decide

theorem actual_span_gt_three :
    (3 : ℤ) * word.length <
      (word.length : ℤ) * ((word.take 53).sum : ℤ) - 53 * word.sum := by
  rw [word_length, word_sum]
  decide

end CollatzConjecture.WideMultiplierObstructionWitness

namespace CollatzConjecture.WideMultiplierObstructionWitness

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096

/-- A finite certificate for every possible nontrivial rotation, not a search
over multipliers. -/
theorem rotation_zero_iff (i : Fin 253) :
    word.rotate i.val = word ↔ i.val = 0 := by
  have h : ∀ j : Fin 253, word.rotate j.val = word ↔ j.val = 0 := by decide
  exact h i

theorem word_primitive_rotations : BinaryAlphabet.PrimitiveRotations word := by
  unfold BinaryAlphabet.PrimitiveRotations
  intro i j he
  apply Fin.ext
  have hi : i.val < 253 := by simpa only [word_length] using i.isLt
  have hj : j.val < 253 := by simpa only [word_length] using j.isLt
  have hshift := congrArg (fun l : List ℕ => l.rotate (253 - i.val)) he
  simp only [List.rotate_rotate] at hshift
  rw [show i.val + (253 - i.val) = 253 by omega] at hshift
  have hfull : word.rotate 253 = word := by
    simpa only [word_length] using List.rotate_length word
  rw [hfull] at hshift
  have hmod : word.rotate ((j.val + (253 - i.val)) % 253) = word := by
    have hm := List.rotate_mod word (j.val + (253 - i.val))
    have hm' : word.rotate ((j.val + (253 - i.val)) % 253) =
        word.rotate (j.val + (253 - i.val)) := by
      simpa only [word_length] using hm
    exact hm'.trans hshift.symm
  have hz := (rotation_zero_iff
    ⟨(j.val + (253 - i.val)) % 253, Nat.mod_lt _ (by decide)⟩).mp hmod
  change (j.val + (253 - i.val)) % 253 = 0 at hz
  omega

theorem numerator_coprime : Nat.Coprime shapeDenominator (wordNumerator word) := by
  decide

theorem root_denominator : (cycleRoot word).den = shapeDenominator := by
  rw [cycleRoot_den word word_denominator_pos, word_denominator,
    numerator_coprime.gcd_eq_one, Nat.div_one]

theorem root_denominator_gt_one : 1 < (cycleRoot word).den := by
  rw [root_denominator]
  decide

/-- This stronger-than-required integer numerator certificate covers every
phase of the actual word. -/
theorem phase_numerator_gt (i : Fin 253) :
    12827 * shapeDenominator < wordNumerator (word.rotate i.val) := by
  have h : ∀ j : Fin 253,
      12827 * shapeDenominator < wordNumerator (word.rotate j.val) := by decide
  exact h i

theorem phase_root_gt (i : Fin word.length) :
    (12827 : ℚ) < BinaryAlphabet.phaseRoot word i := by
  have hi : i.val < 253 := by simpa only [word_length] using i.isLt
  have hrot : cycleDenominator (word.rotate i.val) = cycleDenominator word := by
    simp only [cycleDenominator, List.sum_rotate, List.length_rotate]
  have hd : 0 < cycleDenominator (word.rotate i.val) := by
    rw [hrot]
    exact word_denominator_pos
  have hn : cycleDenominatorNat (word.rotate i.val) = shapeDenominator := by
    simpa only [cycleDenominatorNat, List.sum_rotate, List.length_rotate] using word_denominator
  have hc : (shapeDenominator : ℤ) = cycleDenominator (word.rotate i.val) := by
    rw [← hn]
    exact cycleDenominatorNat_cast _ hd
  have hpos : 0 < ((cycleDenominator (word.rotate i.val) : ℤ) : ℚ) := by
    exact_mod_cast hd
  change (12827 : ℚ) <
    (wordNumerator (word.rotate i.val) : ℚ) /
      ((cycleDenominator (word.rotate i.val) : ℤ) : ℚ)
  apply (lt_div_iff₀ hpos).2
  rw [← hc, Int.cast_natCast]
  exact_mod_cast phase_numerator_gt (⟨i.val, hi⟩ : Fin 253)

theorem root_is_not_integral : ¬ ∃ z : ℤ, (z : ℚ) = cycleRoot word := by
  rintro ⟨z, hz⟩
  have hden : (cycleRoot word).den = 1 := by rw [← hz]; simp
  have h := root_denominator_gt_one
  omega

theorem packing_shape_screen :
    12826 * (2 : ℕ) ^ (6 * word.sum) <
      (12826 + 2 * word.length) * 3 ^ (6 * word.length) := by
  rw [word_sum, word_length]
  decide

end CollatzConjecture.WideMultiplierObstructionWitness

namespace CollatzConjecture.WideMultiplierObstructionWitness
open Polynomial
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

def certificateModulus : ℕ := 911640005098967895986518068870977584178128317836250438777385865777575822805203048587657821994977343089457458558109690359248064515303828225152250684878940235509036651820255410016691230014733996787225285547708877635366606372607642794227312566590363344345257049919223713778592567882879558869500684191541444657
def certificateRoot : ℕ := 66842016686546560787246051039878914637237257083933433274610923266143879744637480761019962729959216521741278673102950292103278939291606354762796953863647520677292638306404176536503455605804558047575889646457227114997363810029969884407396659454203939884744290860064028001927741545117021188766564959901141670

theorem root_certificate :
    (certificateRoot : ZMod certificateModulus) ^ 253 = 2 := by decide

theorem evaluation_certificate :
    (∑ r ∈ Finset.range 253,
      (2 : ZMod certificateModulus) ^ height r *
        (certificateRoot : ZMod certificateModulus) ^ r) = 0 := by decide

/-- This retained norm factor is incompatible with the actual second clock relation. -/
theorem certificate_fails_second_relation :
    (certificateRoot : ZMod certificateModulus) ^ 401 ≠ 3 := by decide

theorem rankPolynomial_eval₂_eq_sum (M v : ℕ) :
    rankPolynomial.eval₂ (Int.castRingHom (ZMod M)) (v : ZMod M) =
      ∑ r ∈ Finset.range 253,
        (2 : ZMod M) ^ height r * (v : ZMod M) ^ r := by
  simp only [rankPolynomial, eval₂_finsetSum, eval₂_monomial, map_pow, map_ofNat]

theorem root_certificate_int :
    Int.ModEq (certificateModulus : ℤ) ((certificateRoot : ℤ) ^ 253) 2 := by
  apply (ZMod.intCast_eq_intCast_iff _ _ certificateModulus).mp
  simpa only [Int.cast_pow, Int.cast_natCast, Int.cast_ofNat] using root_certificate

theorem evaluation_certificate_dvd :
    (certificateModulus : ℤ) ∣ rankPolynomial.eval (certificateRoot : ℤ) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ certificateModulus).mp
  have he :
      ((rankPolynomial.eval (certificateRoot : ℤ) : ℤ) : ZMod certificateModulus) =
        rankPolynomial.eval₂ (Int.castRingHom (ZMod certificateModulus))
          (certificateRoot : ZMod certificateModulus) := by
    change (Int.castRingHom (ZMod certificateModulus))
      (rankPolynomial.eval (certificateRoot : ℤ)) = _
    rw [← Polynomial.eval₂_at_apply]
    simp only [map_natCast]
  rw [he, rankPolynomial_eval₂_eq_sum]
  exact evaluation_certificate

theorem certificateModulus_gt_denominator : shapeDenominator < certificateModulus := by decide

theorem certificateModulus_coprime_denominator :
    Nat.Coprime certificateModulus shapeDenominator := by decide

theorem modulus_dvd_remainder_resultant (P : ℤ[X]) :
    certificateModulus ∣
      ((KummerResultant.binomial 253).resultant
        ((P * rankPolynomial) %ₘ KummerResultant.binomial 253)).natAbs := by
  exact KummerNorm.common_divisor_dvd_resultant 253 (by decide) P rankPolynomial
    certificateModulus certificateModulus (certificateRoot : ℤ)
    root_certificate_int (dvd_refl _) evaluation_certificate_dvd

theorem remainder_resultant_ne_zero
    (P : ℤ[X]) (hP : P ≠ 0) (hPdeg : P.natDegree < 253) :
    (KummerResultant.binomial 253).resultant
      ((P * rankPolynomial) %ₘ KummerResultant.binomial 253) ≠ 0 :=
  KummerNorm.product_remainder_resultant_ne_zero 253 (by decide)
    P rankPolynomial hP rankPolynomial_ne_zero hPdeg rankPolynomial_natDegree_lt

theorem all_multiplier_energy_lower_bound
    (P : ℤ[X]) (hP : P ≠ 0) (hPdeg : P.natDegree < 253)
    (t : ℝ) (ht : t ^ 253 = 2) :
    (certificateModulus : ℝ) ^ 2 ≤
      KummerParseval.energy 253 t
        ((P * rankPolynomial) %ₘ KummerResultant.binomial 253) ^ 253 := by
  exact KummerNorm.common_divisor_energy_bound 253 (by decide)
    P rankPolynomial hP rankPolynomial_ne_zero hPdeg rankPolynomial_natDegree_lt
    certificateModulus certificateModulus (certificateRoot : ℤ)
    root_certificate_int (dvd_refl _) evaluation_certificate_dvd t ht

attribute [local irreducible] shapeDenominator certificateModulus rankPolynomial word

set_option maxHeartbeats 2000000 in
theorem all_multiplier_energy_gt_denominator
    (P : ℤ[X]) (hP : P ≠ 0) (hPdeg : P.natDegree < 253)
    (t : ℝ) (ht : t ^ 253 = 2) :
    (shapeDenominator : ℝ) ^ 2 <
      KummerParseval.energy 253 t
        ((P * rankPolynomial) %ₘ KummerResultant.binomial 253) ^ 253 := by
  have hlow := CollatzConjecture.WideMultiplierObstructionWitness.all_multiplier_energy_lower_bound
    P hP hPdeg t ht
  generalize hup : KummerParseval.energy 253 t
    ((P * rankPolynomial) %ₘ KummerResultant.binomial 253) ^ (253 : ℕ) = upper at hlow ⊢
  have hs := multiplier_natCast_sq_lt_sq (a := shapeDenominator)
    (b := certificateModulus) certificateModulus_gt_denominator
  exact lt_of_lt_of_le hs hlow

end CollatzConjecture.WideMultiplierObstructionWitness

namespace CollatzConjecture.WideMultiplierObstructionWitness

open Polynomial

attribute [local irreducible] shapeDenominator certificateModulus rankPolynomial word

theorem canonical_energy_eq (P : ℤ[X]) :
    CycleRankEnergyRMS.canonicalEnergy word P =
      KummerParseval.energy 253 (KummerEnergyScale.canonicalRoot 253)
        ((P * rankPolynomial) %ₘ KummerResultant.binomial 253) := by
  rw [CycleRankEnergyRMS.canonicalEnergy_eq_remainderEnergy]
  change KummerParseval.energy word.length (KummerEnergyScale.canonicalRoot word.length)
      ((P * CycleRankPolynomial.polynomial word) %ₘ KummerResultant.binomial word.length) = _
  rw [word_length, actual_rank_polynomial]

/-- Every integer multiplier is obstructed for the actual rational word. -/
theorem all_canonical_energy_gt_denominator
    (P : ℤ[X]) (hP : P ≠ 0) (hPdeg : P.natDegree < word.length) :
    (cycleDenominatorNat word : ℝ) ^ 2 <
      CycleRankEnergyRMS.canonicalEnergy word P ^ word.length := by
  rw [word_denominator, canonical_energy_eq, word_length]
  have h := all_multiplier_energy_gt_denominator P hP
    (by simpa only [word_length] using hPdeg) (KummerEnergyScale.canonicalRoot 253)
    (KummerEnergyScale.canonicalRoot_pow 253 (by decide))
  exact h

set_option maxHeartbeats 2000000 in
theorem all_canonical_half_energy_gt_denominator
    (P : ℤ[X]) (hP : P ≠ 0) (hPdeg : P.natDegree < word.length) :
    (cycleDenominatorNat word : ℝ) <
      CycleRankEnergyRMS.canonicalEnergy word P ^ ((word.length : ℝ) / 2) := by
  have h := multiplier_lt_half_power word.length (cycleDenominatorNat word)
    (CycleRankEnergyRMS.canonicalEnergy word P)
    (CycleRankEnergyRMS.canonicalEnergy_pos word
      word_denominator_pos word_coprime P hP hPdeg)
    (all_canonical_energy_gt_denominator P hP hPdeg)
  exact h

theorem no_small_energy_multiplier :
    ¬ ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree < word.length ∧
      CycleRankEnergyRMS.canonicalEnergy word P ^ ((word.length : ℝ) / 2) <
        (cycleDenominatorNat word : ℝ) := by
  rintro ⟨P, hP, hPdeg, hsmall⟩
  exact lt_asymm hsmall (all_canonical_half_energy_gt_denominator P hP hPdeg)

/-- This is a legal positive rational profile, not an integral Collatz cycle. -/
theorem actual_profile_counterexample :
    word.length = 253 ∧ word.sum = 401 ∧
      Nat.Coprime word.length word.sum ∧
      BinaryAlphabet.PrimitiveRotations word ∧
      0 < cycleDenominator word ∧
      (∀ i : Fin word.length, (12827 : ℚ) < BinaryAlphabet.phaseRoot word i) ∧
      (cycleRoot word).den = cycleDenominatorNat word ∧
      ¬ ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree < word.length ∧
        CycleRankEnergyRMS.canonicalEnergy word P ^ ((word.length : ℝ) / 2) <
          (cycleDenominatorNat word : ℝ) := by
  exact ⟨word_length, word_sum, word_coprime, word_primitive_rotations,
    word_denominator_pos, phase_root_gt, by rw [root_denominator, word_denominator],
    no_small_energy_multiplier⟩

end CollatzConjecture.WideMultiplierObstructionWitness

namespace CollatzConjecture.MultiplierObstructionWitness

open Polynomial

attribute [local irreducible] shapeDenominator obstructionModulus rankPolynomial word

theorem canonical_energy_eq (P : ℤ[X]) :
    CycleRankEnergyRMS.canonicalEnergy word P =
      KummerParseval.energy 253 (KummerEnergyScale.canonicalRoot 253)
        ((P * rankPolynomial) %ₘ KummerResultant.binomial 253) := by
  rw [CycleRankEnergyRMS.canonicalEnergy_eq_remainderEnergy]
  change KummerParseval.energy word.length (KummerEnergyScale.canonicalRoot word.length)
      ((P * CycleRankPolynomial.polynomial word) %ₘ KummerResultant.binomial word.length) = _
  rw [word_length, actual_rank_polynomial]

/-- Every integer multiplier is obstructed for the actual rational word. -/
theorem all_canonical_energy_gt_denominator
    (P : ℤ[X]) (hP : P ≠ 0) (hPdeg : P.natDegree < word.length) :
    (cycleDenominatorNat word : ℝ) ^ 2 <
      CycleRankEnergyRMS.canonicalEnergy word P ^ word.length := by
  rw [word_denominator, canonical_energy_eq, word_length]
  have h := all_multiplier_energy_gt_denominator P hP
    (by simpa only [word_length] using hPdeg) (KummerEnergyScale.canonicalRoot 253)
    (KummerEnergyScale.canonicalRoot_pow 253 (by decide))
  exact h

set_option maxHeartbeats 2000000 in
theorem all_canonical_half_energy_gt_denominator
    (P : ℤ[X]) (hP : P ≠ 0) (hPdeg : P.natDegree < word.length) :
    (cycleDenominatorNat word : ℝ) <
      CycleRankEnergyRMS.canonicalEnergy word P ^ ((word.length : ℝ) / 2) := by
  have h := multiplier_lt_half_power word.length (cycleDenominatorNat word)
    (CycleRankEnergyRMS.canonicalEnergy word P)
    (CycleRankEnergyRMS.canonicalEnergy_pos word
      word_denominator_pos word_coprime P hP hPdeg)
    (all_canonical_energy_gt_denominator P hP hPdeg)
  exact h

theorem no_small_energy_multiplier :
    ¬ ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree < word.length ∧
      CycleRankEnergyRMS.canonicalEnergy word P ^ ((word.length : ℝ) / 2) <
        (cycleDenominatorNat word : ℝ) := by
  rintro ⟨P, hP, hPdeg, hsmall⟩
  exact lt_asymm hsmall (all_canonical_half_energy_gt_denominator P hP hPdeg)

/-- This is a legal positive rational profile, not an integral Collatz cycle. -/
theorem actual_profile_counterexample :
    word.length = 253 ∧ word.sum = 401 ∧
      Nat.Coprime word.length word.sum ∧
      BinaryAlphabet.PrimitiveRotations word ∧
      0 < cycleDenominator word ∧
      (∀ i : Fin word.length, (12827 : ℚ) < BinaryAlphabet.phaseRoot word i) ∧
      (cycleRoot word).den = cycleDenominatorNat word ∧
      ¬ ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree < word.length ∧
        CycleRankEnergyRMS.canonicalEnergy word P ^ ((word.length : ℝ) / 2) <
          (cycleDenominatorNat word : ℝ) := by
  exact ⟨word_length, word_sum, word_coprime, word_primitive_rotations,
    word_denominator_pos, phase_root_gt, by rw [root_denominator, word_denominator],
    no_small_energy_multiplier⟩

end CollatzConjecture.MultiplierObstructionWitness

namespace CollatzConjecture.KummerMultiplierNorm

open Polynomial
open scoped BigOperators

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

theorem eval₂_remainder_at_root (k : ℕ) (P Q : ℤ[X])
    (α : ℂ) (hα : α ^ k = 2) :
    ((P * Q) %ₘ KummerResultant.binomial k).eval₂ (Int.castRingHom ℂ) α =
      P.eval₂ (Int.castRingHom ℂ) α * Q.eval₂ (Int.castRingHom ℂ) α := by
  have hz : (KummerResultant.binomial k).eval₂ (Int.castRingHom ℂ) α = 0 := by
    simp [KummerResultant.binomial, hα]
  have he := congrArg (fun S : ℤ[X] => S.eval₂ (Int.castRingHom ℂ) α)
    ((P * Q).modByMonic_add_div (KummerResultant.binomial k))
  simpa only [eval₂_add, eval₂_mul, hz, zero_mul, add_zero] using he

theorem resultant_remainder_mul (k : ℕ) (hk : 0 < k) (P Q : ℤ[X]) :
    (KummerResultant.binomial k).resultant
      ((P * Q) %ₘ KummerResultant.binomial k) =
      (KummerResultant.binomial k).resultant P *
        (KummerResultant.binomial k).resultant Q := by
  let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (k : ℂ))
  have hζ : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k hk.ne'
  let t : ℝ := KummerEnergyScale.canonicalRoot k
  have ht : t ^ k = 2 := KummerEnergyScale.canonicalRoot_pow k hk
  have htC : (t : ℂ) ^ k = 2 := by exact_mod_cast ht
  have hroot (j : ℕ) : (ζ ^ j * (t : ℂ)) ^ k = 2 := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm j k, pow_mul, hζ.pow_eq_one,
      one_pow, one_mul, htC]
  have hformula (S : ℤ[X]) :
      (((KummerResultant.binomial k).resultant S : ℤ) : ℂ) =
        ∏ j ∈ Finset.range k,
          S.eval₂ (Int.castRingHom ℂ) (ζ ^ j * (t : ℂ)) := by
    simpa only [KummerResultant.binomial] using
      KummerNorm.resultant_eq_prod k hk S ζ hζ t ht
  apply (show Function.Injective (fun z : ℤ => (z : ℂ)) from Int.cast_injective)
  dsimp only
  rw [Int.cast_mul,
    hformula ((P * Q) %ₘ KummerResultant.binomial k),
    hformula P, hformula Q, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  exact eval₂_remainder_at_root k P Q _ (hroot j)

theorem resultant_natAbs_le (k : ℕ) (hk : 0 < k) (P Q : ℤ[X])
    (hP : P ≠ 0) (hPdeg : P.natDegree < k) :
    ((KummerResultant.binomial k).resultant Q).natAbs ≤
      ((KummerResultant.binomial k).resultant
        ((P * Q) %ₘ KummerResultant.binomial k)).natAbs := by
  rw [resultant_remainder_mul k hk P Q, Int.natAbs_mul]
  have hpos := Int.natAbs_pos.mpr
    (KummerResultant.resultant_ne_zero_of_natDegree_lt k hk P hP hPdeg)
  have h1 : 1 ≤ ((KummerResultant.binomial k).resultant P).natAbs := by omega
  simpa only [one_mul] using
    Nat.mul_le_mul_right ((KummerResultant.binomial k).resultant Q).natAbs h1

/-- Integer multiplication cannot lower energy below the original full norm. -/
theorem energy_floor (k : ℕ) (hk : 0 < k) (P Q : ℤ[X])
    (hP : P ≠ 0) (hPdeg : P.natDegree < k)
    (t : ℝ) (ht : t ^ k = 2) :
    (((KummerResultant.binomial k).resultant Q).natAbs : ℝ) ^ 2 ≤
      KummerParseval.energy k t
        ((P * Q) %ₘ KummerResultant.binomial k) ^ k := by
  have hleNat := resultant_natAbs_le k hk P Q hP hPdeg
  have hle :
      (((KummerResultant.binomial k).resultant Q).natAbs : ℝ) ≤
        (((KummerResultant.binomial k).resultant
          ((P * Q) %ₘ KummerResultant.binomial k)).natAbs : ℝ) := by
    exact (Nat.cast_le (α := ℝ)).mpr hleNat
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2).trans
    (KummerNorm.resultant_sq_le_energy k hk _
      (KummerNorm.remainder_natDegree_lt k hk P Q) t ht)

end CollatzConjecture.KummerMultiplierNorm
