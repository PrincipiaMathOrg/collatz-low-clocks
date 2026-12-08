import Collatz.Community.Ledger.PrimitiveCycleStates

/-!
# Normalized products of rational cycle phases

Finite product arithmetic proves that the normalized product retains the common
reduced denominator. The actual phase specializations allow repeated selections
and arbitrary positive-denominator words; no integral-root hypothesis is used.
-/

namespace CollatzConjecture.ProductPhaseNormalization

open scoped BigOperators
open BinaryAlphabet PrimitiveCycleStates

def normalizedProduct {ι : Type*} [Fintype ι] (b : ℕ) (x : ι → ℚ) : ℚ :=
  (b : ℚ) ^ (Fintype.card ι - 1) * ∏ i, x i

theorem prod_coprime_den {ι : Type*} [Fintype ι] (y : ι → ℕ) (b : ℕ)
    (hcop : ∀ i, Nat.Coprime (y i) b) : Nat.Coprime (∏ i, y i) b :=
  Nat.Coprime.prod_left (fun i _ => hcop i)

theorem reduced_quotient_den (W b : ℕ) (hb : 0 < b) (hc : Nat.Coprime W b) :
    ((W : ℚ) / b).den = b := by
  change (((W : ℤ) : ℚ) / ((b : ℤ) : ℚ)).den = b
  rw [Rat.intCast_div_eq_divInt, Rat.den_divInt]
  simp [hb.ne', Int.gcd, hc.symm.gcd_eq_one]

theorem normalizedProduct_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : ℕ) (hb : 0 < b) (x : ι → ℚ) (y : ι → ℕ)
    (hclear : ∀ i, (b : ℚ) * x i = y i) :
    normalizedProduct b x = ((∏ i, y i : ℕ) : ℚ) / b := by
  have hm : 0 < Fintype.card ι := Fintype.card_pos
  have hprod : (b : ℚ) ^ Fintype.card ι * ∏ i, x i =
      ((∏ i, y i : ℕ) : ℚ) := by
    calc
      _ = ∏ i, (b : ℚ) * x i := by simp [Finset.prod_mul_distrib]
      _ = ∏ i, (y i : ℚ) := Finset.prod_congr rfl (fun i _ => hclear i)
      _ = _ := by norm_cast
  have hpow : (b : ℚ) ^ Fintype.card ι =
      (b : ℚ) ^ (Fintype.card ι - 1) * b := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card ι)]
  apply (eq_div_iff (by exact_mod_cast hb.ne' : (b : ℚ) ≠ 0)).mpr
  calc
    _ = (b : ℚ) ^ Fintype.card ι * ∏ i, x i := by
      unfold normalizedProduct
      rw [hpow]
      ring
    _ = _ := hprod

theorem normalizedProduct_den {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : ℕ) (hb : 0 < b) (x : ι → ℚ) (y : ι → ℕ)
    (hclear : ∀ i, (b : ℚ) * x i = y i)
    (hcop : ∀ i, Nat.Coprime (y i) b) :
    (normalizedProduct b x).den = b := by
  rw [normalizedProduct_eq b hb x y hclear]
  exact reduced_quotient_den _ b hb (prod_coprime_den y b hcop)

theorem gcd_scaled_numerator (D b W : ℕ) (hdiv : b ∣ D)
    (hc : Nat.Coprime W b) :
    Nat.gcd D (D / b * W) = D / b := by
  calc
    _ = Nat.gcd (D / b * b) (D / b * W) := by rw [Nat.div_mul_cancel hdiv]
    _ = D / b * Nat.gcd b W := Nat.gcd_mul_left _ _ _
    _ = _ := by rw [hc.symm.gcd_eq_one, mul_one]

theorem gcd_product_numerator {ι : Type*} [Fintype ι]
    (D b : ℕ) (y : ι → ℕ) (hdiv : b ∣ D) (hc : ∀ i, Nat.Coprime (y i) b) :
    Nat.gcd D (D / b * ∏ i, y i) = D / b :=
  gcd_scaled_numerator D b _ hdiv (prod_coprime_den y b hc)

theorem prod_add_sub_prod_dvd {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (b : R) (f : ι → R) :
    b ∣ (∏ i ∈ s, (f i + b)) - ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have he : (f i + b) * (∏ j ∈ s, (f j + b)) - f i * (∏ j ∈ s, f j) =
        (f i + b) * ((∏ j ∈ s, (f j + b)) - ∏ j ∈ s, f j) +
          b * (∏ j ∈ s, f j) := by ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_right b _)

theorem affine_product_forcing {ι : Type*} [Fintype ι]
    (b c : ℤ) (t y z : ι → ℤ) (hedge : ∀ i, t i * z i = c * y i + b) :
    b ∣ (∏ i, t i) * (∏ i, z i) - c ^ Fintype.card ι * ∏ i, y i := by
  have he : (∏ i, t i) * (∏ i, z i) = ∏ i, (c * y i + b) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => hedge i)
  rw [he]
  simpa [Finset.prod_mul_distrib] using
    prod_add_sub_prod_dvd (Finset.univ : Finset ι) b (fun i => c * y i)

def poweredDifference (w : List ℕ) (m : ℕ) : ℕ :=
  (2 ^ w.sum) ^ m - (3 ^ w.length) ^ m

theorem root_den_dvd_difference (w : List ℕ) (hd : 0 < cycleDenominator w) :
    (cycleRoot w).den ∣ cycleDenominatorNat w := by
  rw [cycleRoot_den w hd]
  refine ⟨Nat.gcd (cycleDenominatorNat w) (wordNumerator w), ?_⟩
  exact (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm

theorem root_den_dvd_poweredDifference (w : List ℕ) (hd : 0 < cycleDenominator w)
    (m : ℕ) : (cycleRoot w).den ∣ poweredDifference w m := by
  exact (root_den_dvd_difference w hd).trans
    (Nat.sub_dvd_pow_sub_pow (2 ^ w.sum) (3 ^ w.length) m)

theorem phase_product_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : List ℕ) (hd : 0 < cycleDenominator w) (sel : ι → Fin w.length) :
    normalizedProduct (cycleRoot w).den (fun j => phaseRoot w (sel j)) =
      ((∏ j, phaseHeight w (sel j) : ℕ) : ℚ) / (cycleRoot w).den :=
  normalizedProduct_eq _ (Rat.den_pos _) _ _
    (fun j => den_mul_phaseRoot w hd (sel j))

theorem phase_product_den {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : List ℕ) (hd : 0 < cycleDenominator w) (sel : ι → Fin w.length) :
    (normalizedProduct (cycleRoot w).den (fun j => phaseRoot w (sel j))).den =
      (cycleRoot w).den :=
  normalizedProduct_den _ (Rat.den_pos _) _ _
    (fun j => den_mul_phaseRoot w hd (sel j))
    (fun j => phaseHeight_coprime_den w hd (sel j))

theorem phase_product_numerator_cancellation {ι : Type*} [Fintype ι]
    (w : List ℕ) (hd : 0 < cycleDenominator w) (sel : ι → Fin w.length) (m : ℕ) :
    Nat.gcd (poweredDifference w m)
      (poweredDifference w m / (cycleRoot w).den * ∏ j, phaseHeight w (sel j)) =
      poweredDifference w m / (cycleRoot w).den :=
  gcd_product_numerator _ _ _ (root_den_dvd_poweredDifference w hd m)
    (fun j => phaseHeight_coprime_den w hd (sel j))

theorem phase_product_forcing {ι : Type*} [Fintype ι]
    (w : List ℕ) (hd : 0 < cycleDenominator w) (sel : ι → Fin w.length) :
    ((cycleRoot w).den : ℤ) ∣
      (∏ j, (2 : ℤ) ^ phaseExponent w (sel j)) *
        (∏ j, (phaseHeight w ((finRotate w.length) (sel j)) : ℤ)) -
      (3 : ℤ) ^ Fintype.card ι * ∏ j, (phaseHeight w (sel j) : ℤ) := by
  apply affine_product_forcing
  intro j
  exact_mod_cast phaseHeight_edge w hd (sel j)

#print axioms normalizedProduct_eq
#print axioms normalizedProduct_den
#print axioms gcd_product_numerator
#print axioms affine_product_forcing
#print axioms phase_product_den
#print axioms phase_product_numerator_cancellation
#print axioms phase_product_forcing

end CollatzConjecture.ProductPhaseNormalization
