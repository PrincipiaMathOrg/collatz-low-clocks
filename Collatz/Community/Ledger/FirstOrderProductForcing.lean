import Collatz.Community.Ledger.ProductPhaseNormalization

/-!
# First-order forcing from finite products

The exact finite expansion retains a remainder divisible by the square of the
common denominator. Reduction at a denominator prime gives the inverse-sum
criterion for one additional prime factor. No optimal valuation is asserted.
-/

namespace CollatzConjecture.FirstOrderProductForcing

open scoped BigOperators

noncomputable def cofactorSum {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → R) : R :=
  ∑ i ∈ s, ∏ j ∈ s.erase i, f j

theorem cofactorSum_insert {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → R) (i : ι) (hi : i ∉ s) :
    cofactorSum (insert i s) f = (∏ j ∈ s, f j) + f i * cofactorSum s f := by
  classical
  unfold cofactorSum
  rw [Finset.sum_insert hi, show (insert i s).erase i = s by simp [hi], Finset.mul_sum]
  apply congrArg (fun z => (∏ j ∈ s, f j) + z)
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j ≠ i := by intro he; subst j; exact hi hj
  have he : (insert i s).erase j = insert i (s.erase j) := by
    ext l
    by_cases hl : l = i
    · subst l; simp [hji.symm]
    · simp [hl]
  rw [he, Finset.prod_insert (by simp [hi])]

theorem product_first_order {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (b : R) (f : ι → R) :
    ∃ r : R, (∏ i ∈ s, (f i + b)) =
      (∏ i ∈ s, f i) + b * cofactorSum s f + b ^ 2 * r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [cofactorSum]⟩
  | @insert i s hi ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨cofactorSum s f + (f i + b) * r, ?_⟩
    rw [Finset.prod_insert hi, Finset.prod_insert hi, cofactorSum_insert s f i hi, hr]
    ring

theorem cofactorSum_mul_const {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (c : R) (f : ι → R) :
    cofactorSum s (fun i => c * f i) = c ^ (s.card - 1) * cofactorSum s f := by
  classical
  unfold cofactorSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.prod_mul_distrib, Finset.card_erase_of_mem hi]

theorem affine_product_first_order {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (b c : R) (y : ι → R) :
    ∃ r : R, (∏ i ∈ s, (c * y i + b)) - c ^ s.card * (∏ i ∈ s, y i) =
      b * c ^ (s.card - 1) * cofactorSum s y + b ^ 2 * r := by
  obtain ⟨r, hr⟩ := product_first_order s b (fun i => c * y i)
  rw [cofactorSum_mul_const] at hr
  have hp : (∏ i ∈ s, c * y i) = c ^ s.card * ∏ i ∈ s, y i := by
    simp [Finset.prod_mul_distrib]
  rw [hp] at hr
  exact ⟨r, by linear_combination hr⟩

#print axioms cofactorSum_insert
#print axioms product_first_order
#print axioms cofactorSum_mul_const
#print axioms affine_product_first_order


theorem cofactorSum_map {R S : Type*} [CommRing R] [CommRing S] {ι : Type*} [DecidableEq ι]
    (φ : R →+* S) (s : Finset ι) (f : ι → R) :
    φ (cofactorSum s f) = cofactorSum s (fun i => φ (f i)) := by
  classical
  simp [cofactorSum]

theorem cofactorSum_eq_prod_mul_sum_inv {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    cofactorSum s f = (∏ i ∈ s, f i) * ∑ i ∈ s, (f i)⁻¹ := by
  classical
  unfold cofactorSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_prod_erase s f hi]
  field_simp [hf i hi]

def forcing {ι : Type*} [DecidableEq ι] (s : Finset ι) (b c : ℤ) (y : ι → ℤ) : ℤ :=
  (∏ i ∈ s, (c * y i + b)) - c ^ s.card * ∏ i ∈ s, y i

theorem forcing_quotient {ι : Type*} [DecidableEq ι] (s : Finset ι) (b c : ℤ)
    (y : ι → ℤ) (hb : b ≠ 0) :
    ∃ r : ℤ, forcing s b c y / b =
      c ^ (s.card - 1) * cofactorSum s y + b * r := by
  obtain ⟨r, hr⟩ := affine_product_first_order s b c y
  refine ⟨r, ?_⟩
  have he : forcing s b c y =
      b * (c ^ (s.card - 1) * cofactorSum s y + b * r) := by
    unfold forcing
    linear_combination hr
  rw [he, Int.mul_ediv_cancel_left _ hb]

theorem forcing_quotient_modEq {ι : Type*} [DecidableEq ι] (s : Finset ι) (b c p : ℤ)
    (y : ι → ℤ) (hb : b ≠ 0) (hpb : p ∣ b) :
    Int.ModEq p (forcing s b c y / b) (c ^ (s.card - 1) * cofactorSum s y) := by
  obtain ⟨r, hr⟩ := forcing_quotient s b c y hb
  rw [Int.modEq_iff_dvd, hr]
  have he : c ^ (s.card - 1) * cofactorSum s y -
      (c ^ (s.card - 1) * cofactorSum s y + b * r) = -(b * r) := by ring
  rw [he]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left hpb r)

theorem forcing_quotient_cast {ι : Type*} [DecidableEq ι] (s : Finset ι) (b c : ℤ)
    (y : ι → ℤ) (p : ℕ) (hb : b ≠ 0) (hpb : (p : ℤ) ∣ b) :
    ((forcing s b c y / b : ℤ) : ZMod p) =
      (c : ZMod p) ^ (s.card - 1) * cofactorSum s (fun i => (y i : ZMod p)) := by
  obtain ⟨r, hr⟩ := forcing_quotient s b c y hb
  have hzero : (b : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mpr hpb
  rw [hr]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, hzero, zero_mul, add_zero]
  congr 1
  exact cofactorSum_map (Int.castRingHom (ZMod p)) s y

theorem forcing_quotient_dvd_iff_inverse_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (b c : ℤ) (y : ι → ℤ) (p : ℕ) (hp : p.Prime) (hb : b ≠ 0)
    (hpb : (p : ℤ) ∣ b) (hc : (c : ZMod p) ≠ 0)
    (hy : ∀ i ∈ s, (y i : ZMod p) ≠ 0) :
    (p : ℤ) ∣ forcing s b c y / b ↔ ∑ i ∈ s, (y i : ZMod p)⁻¹ = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,
    forcing_quotient_cast s b c y p hb hpb,
    cofactorSum_eq_prod_mul_sum_inv s (fun i => (y i : ZMod p)) hy]
  have hpow : (c : ZMod p) ^ (s.card - 1) ≠ 0 := pow_ne_zero _ hc
  have hprod : (∏ i ∈ s, (y i : ZMod p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hy
  simp [mul_eq_zero, hpow, hprod]

theorem phase_height_cast_ne_zero (w : List ℕ) (hd : 0 < cycleDenominator w)
    (p : ℕ) (hp : p.Prime) (hpb : p ∣ (cycleRoot w).den) (i : Fin w.length) :
    (BinaryAlphabet.phaseHeight w i : ZMod p) ≠ 0 := by
  intro hz
  have hz' : ((BinaryAlphabet.phaseHeight w i : ℤ) : ZMod p) = 0 := by simpa using hz
  have hdivInt := (ZMod.intCast_zmod_eq_zero_iff_dvd
    (BinaryAlphabet.phaseHeight w i : ℤ) p).mp hz'
  have hdiv : p ∣ BinaryAlphabet.phaseHeight w i := Int.natCast_dvd_natCast.mp hdivInt
  have hdg := Nat.dvd_gcd hdiv hpb
  rw [(PrimitiveCycleStates.phaseHeight_coprime_den w hd i).gcd_eq_one] at hdg
  exact hp.ne_one (Nat.dvd_one.mp hdg)

theorem phase_forcing_eq {ι : Type*} [DecidableEq ι] [Fintype ι]
    (w : List ℕ) (hd : 0 < cycleDenominator w) (sel : ι → Fin w.length) :
    forcing Finset.univ ((cycleRoot w).den : ℤ) 3
      (fun i => (BinaryAlphabet.phaseHeight w (sel i) : ℤ)) =
      (∏ i, (2 : ℤ) ^ BinaryAlphabet.phaseExponent w (sel i)) *
        (∏ i, (BinaryAlphabet.phaseHeight w ((finRotate w.length) (sel i)) : ℤ)) -
      (3 : ℤ) ^ Fintype.card ι * ∏ i, (BinaryAlphabet.phaseHeight w (sel i) : ℤ) := by
  unfold forcing
  have he : (∏ i, (3 * (BinaryAlphabet.phaseHeight w (sel i) : ℤ) +
      ((cycleRoot w).den : ℤ))) =
      (∏ i, (2 : ℤ) ^ BinaryAlphabet.phaseExponent w (sel i)) *
        (∏ i, (BinaryAlphabet.phaseHeight w ((finRotate w.length) (sel i)) : ℤ)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    exact_mod_cast (BinaryAlphabet.phaseHeight_edge w hd (sel i)).symm
  rw [he]
  simp only [Finset.card_univ]

theorem phase_forcing_quotient_dvd_iff_inverse_sum {ι : Type*} [DecidableEq ι] [Fintype ι]
    (w : List ℕ) (hd : 0 < cycleDenominator w) (sel : ι → Fin w.length)
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hpb : p ∣ (cycleRoot w).den) :
    (p : ℤ) ∣
      forcing Finset.univ ((cycleRoot w).den : ℤ) 3
        (fun i => (BinaryAlphabet.phaseHeight w (sel i) : ℤ)) / (cycleRoot w).den ↔
      (∑ i, (BinaryAlphabet.phaseHeight w (sel i) : ZMod p)⁻¹) = 0 := by
  have hb : ((cycleRoot w).den : ℤ) ≠ 0 := by exact_mod_cast (Rat.den_pos _).ne'
  have hpb' : (p : ℤ) ∣ ((cycleRoot w).den : ℤ) := Int.natCast_dvd_natCast.mpr hpb
  have hc : ((3 : ℤ) : ZMod p) ≠ 0 := by
    intro hz
    have hp3Int := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).mp hz
    have hp3 : p ∣ 3 := Int.natCast_dvd_natCast.mp hp3Int
    have hle := Nat.le_of_dvd (by decide : 0 < 3) hp3
    omega
  have hy : ∀ i ∈ (Finset.univ : Finset ι),
      ((BinaryAlphabet.phaseHeight w (sel i) : ℤ) : ZMod p) ≠ 0 := by
    intro i _
    simpa using phase_height_cast_ne_zero w hd p hp hpb (sel i)
  simpa using forcing_quotient_dvd_iff_inverse_sum Finset.univ
    ((cycleRoot w).den : ℤ) 3 (fun i => (BinaryAlphabet.phaseHeight w (sel i) : ℤ))
    p hp hb hpb' hc hy

#print axioms cofactorSum_eq_prod_mul_sum_inv
#print axioms forcing_quotient
#print axioms forcing_quotient_modEq
#print axioms forcing_quotient_dvd_iff_inverse_sum
#print axioms phase_forcing_eq
#print axioms phase_forcing_quotient_dvd_iff_inverse_sum

end CollatzConjecture.FirstOrderProductForcing
