import Collatz.Community.Ledger.PolynomialGramDenominators
import Collatz.Community.Ledger.BinaryAlphabetCycles

/-!
# Actual polynomial cycle forcing and its sharp joint Gram denominator
The weighted cyclic system, its nonsingularity, polynomial forcing, and the
clearing multiplier are all derived from actual rational cycle-word phases.
-/

namespace CollatzConjecture.CyclePolynomialGram

open Polynomial BinaryAlphabet
open scoped BigOperators

def weightedShift {I R : Type*} [DecidableEq I] [Zero R]
    (next : I → I) (t : I → R) : Matrix I I R :=
  fun i j => if next i = j then t i else 0

section WeightedSystem

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem weightedShift_mulVec {R : Type*} [Semiring R]
    (next : I → I) (t v : I → R) (i : I) :
    (weightedShift next t).mulVec v i = t i * v (next i) := by
  simp [weightedShift, Matrix.mulVec, dotProduct, ite_mul]

omit [DecidableEq I] in
theorem homogeneous_eq_zero (σ : Equiv.Perm I) (t x : I → ℚ)
    (ht : ∀ i, 0 < t i) (hx : ∀ i, 0 < x i)
    (hedge : ∀ i, t i * x (σ i) = 3*x i+1)
    (v : I → ℚ) (hhom : ∀ i, t i * v (σ i) = 3*v i) : v = 0 := by
  classical
  by_contra hn
  have hex : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨i0, hi0⟩ := hex
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset I) (fun i => |v i|/x i) ⟨i0, Finset.mem_univ i0⟩
  have hi : v i ≠ 0 := by
    intro he
    have hm := hmax i0 (Finset.mem_univ i0)
    rw [he, abs_zero, zero_div] at hm
    exact (not_le_of_gt (div_pos (abs_pos.mpr hi0) (hx i0))) hm
  let j := σ.symm i
  have hji : σ j = i := σ.apply_symm_apply i
  have hcross : |v j| * x i ≤ |v i| * x j :=
    (div_le_div_iff₀ (hx j) (hx i)).mp (hmax j (Finset.mem_univ j))
  have hjedge : t j * x i = 3*x j+1 := by
    simpa only [hji] using hedge j
  have habs : t j * |v i| = 3*|v j| := by
    have h := congrArg abs (hhom j)
    rw [hji] at h
    simpa [abs_mul, abs_of_pos (ht j)] using h
  have hrel : |v i| = 3 * (|v j| * x i - |v i| * x j) := by
    linear_combination -(|v i|) * hjedge + x i * habs
  nlinarith [abs_pos.mpr hi]

/-- A positive affine cycle makes the homogeneous recurrence nonsingular.
No explicit determinant formula or transitivity hypothesis is needed. -/
theorem det_recurrence_ne_zero (σ : Equiv.Perm I) (t x : I → ℚ)
    (ht : ∀ i, 0 < t i) (hx : ∀ i, 0 < x i)
    (hedge : ∀ i, t i * x (σ i) = 3*x i+1) :
    (weightedShift σ t - (3 : Matrix I I ℚ)).det ≠ 0 := by
  let A : Matrix I I ℚ := weightedShift σ t - 3
  have hker : ∀ v : I → ℚ, A.mulVec v = 0 → v = 0 := by
    intro v hv
    apply homogeneous_eq_zero σ t x ht hx hedge v
    intro i
    have h := congrFun hv i
    simpa [A, Matrix.sub_mulVec, weightedShift_mulVec, sub_eq_zero] using h
  have hinj : Function.Injective A.mulVec := by
    intro v w hvw
    have hzero : A.mulVec (v-w) = 0 := by
      rw [Matrix.mulVec_sub, hvw, sub_self]
    exact sub_eq_zero.mp (hker (v-w) hzero)
  have hu : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp hinj
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hu)

end WeightedSystem

def cycleShift (w : List ℕ) : Matrix (Fin w.length) (Fin w.length) ℤ :=
  weightedShift (finRotate w.length) (fun i => (2 : ℤ)^phaseExponent w i)

theorem cycleShift_cast (w : List ℕ) :
    PolynomialForcing.ratMatrix (cycleShift w) =
      weightedShift (finRotate w.length) (fun i => (2 : ℚ)^phaseExponent w i) := by
  ext i j
  by_cases hij : (finRotate w.length) i = j <;>
    simp [PolynomialForcing.ratMatrix, cycleShift, weightedShift, hij]

theorem phase_recurrence (w : List ℕ) (hd : 0 < cycleDenominator w) :
    (PolynomialForcing.recurrenceMatrix (cycleShift w)).mulVec (phaseRoot w) = 1 := by
  rw [PolynomialForcing.recurrenceMatrix, cycleShift_cast, Matrix.sub_mulVec]
  ext i
  change (weightedShift (finRotate w.length)
      (fun i => (2 : ℚ)^phaseExponent w i)).mulVec (phaseRoot w) i -
    (3 : Matrix (Fin w.length) (Fin w.length) ℚ).mulVec (phaseRoot w) i = 1
  rw [weightedShift_mulVec, Matrix.ofNat_mulVec]
  change (2 : ℚ)^phaseExponent w i * phaseRoot w ((finRotate w.length) i) -
    3*phaseRoot w i = 1
  linarith [phaseRoot_edge w hd i]

/-- Nonsingularity is proved from the actual positive phase vector. -/
theorem cycle_det_ne_zero (w : List ℕ) (hd : 0 < cycleDenominator w) :
    (PolynomialForcing.recurrenceMatrix (cycleShift w)).det ≠ 0 := by
  rw [PolynomialForcing.recurrenceMatrix, cycleShift_cast]
  exact det_recurrence_ne_zero (finRotate w.length)
    (fun i => (2 : ℚ)^phaseExponent w i) (phaseRoot w)
    (fun i => pow_pos (by norm_num) _) (phaseRoot_pos w hd) (phaseRoot_edge w hd)

variable {J : Type*}

noncomputable def actualPreimages (w : List ℕ) (P : J → ℤ[X]) :
    Matrix (Fin w.length) J ℚ :=
  PolynomialGramDenominators.preimages (cycleShift w) (phaseRoot w) P

noncomputable def actualForcing (w : List ℕ) (P : J → ℤ[X]) :
    Matrix (Fin w.length) J ℤ :=
  PolynomialGramDenominators.forcingColumns (cycleShift w) P

theorem actual_realization (w : List ℕ) (hd : 0 < cycleDenominator w) (P : J → ℤ[X]) :
    PolynomialForcing.recurrenceMatrix (cycleShift w) * actualPreimages w P =
      (actualForcing w P).map (Int.castRingHom ℚ) :=
  PolynomialGramDenominators.preimages_realization _ _ (phase_recurrence w hd) P

/-- The realized polynomial family is the actual canonical inverse preimage;
positive signed denominator supplies nonsingularity automatically. -/
theorem actual_inverse_eq (w : List ℕ) (hd : 0 < cycleDenominator w) (P : J → ℤ[X]) :
    (PolynomialForcing.recurrenceMatrix (cycleShift w))⁻¹ *
      (actualForcing w P).map (Int.castRingHom ℚ) = actualPreimages w P :=
  PolynomialGramDenominators.inverse_preimages_eq _ _ (phase_recurrence w hd)
    P (cycle_det_ne_zero w hd)

theorem actual_gram_integral [Fintype J] (w : List ℕ) (hd : 0 < cycleDenominator w)
    (P : J → ℤ[X]) :
    ∃ z : ℤ, ((((cycleRoot w).den)^2 : ℕ) : ℚ) *
      (1 + actualPreimages w P * (actualPreimages w P).transpose).det = (z : ℚ) :=
  PolynomialGramDenominators.polynomial_gram_integral _ _ (phase_recurrence w hd)
    (cycleRoot w).den (Rat.den_pos _) (fun i => (phaseHeight w i : ℤ))
    (fun i => by simpa only [Int.cast_natCast] using den_mul_phaseRoot w hd i) P

theorem actual_gram_den_dvd [Fintype J] (w : List ℕ) (hd : 0 < cycleDenominator w)
    (P : J → ℤ[X]) :
    ((1 + actualPreimages w P * (actualPreimages w P).transpose).det).den ∣
      (cycleRoot w).den^2 :=
  PolynomialGramDenominators.polynomial_gram_den_dvd _ _ (phase_recurrence w hd)
    (cycleRoot w).den (Rat.den_pos _) (fun i => (phaseHeight w i : ℤ))
    (fun i => by simpa only [Int.cast_natCast] using den_mul_phaseRoot w hd i) P

/-- The sharp bound for the canonical inverse, with no supplied determinant
nonzero hypothesis, minor-integrality premise, or column-count restriction. -/
theorem actual_inverse_gram_den_dvd [Fintype J] (w : List ℕ)
    (hd : 0 < cycleDenominator w) (P : J → ℤ[X]) :
    let U := (PolynomialForcing.recurrenceMatrix (cycleShift w))⁻¹ *
      (actualForcing w P).map (Int.castRingHom ℚ)
    ((1 + U * U.transpose).det).den ∣ (cycleRoot w).den^2 := by
  simpa only [actual_inverse_eq w hd P] using actual_gram_den_dvd w hd P

theorem actual_gram_factorization [Fintype J] (w : List ℕ)
    (hd : 0 < cycleDenominator w) (P : J → ℤ[X]) :
    let A := PolynomialForcing.recurrenceMatrix (cycleShift w)
    let R := (actualForcing w P).map (Int.castRingHom ℚ)
    (A * A.transpose + R * R.transpose).det =
      A.det^2 * (1 + actualPreimages w P * (actualPreimages w P).transpose).det :=
  PolynomialGramDenominators.polynomial_gram_factorization _ _ (phase_recurrence w hd) P

/-- A genuine positive rational cycle word attains the b-squared denominator. -/
theorem actual_sharpness :
    let w : List ℕ := [1,3]
    let P : Fin 1 → ℤ[X] := fun _ => 1
    let G := (1 + actualPreimages w P * (actualPreimages w P).transpose).det
    0 < cycleDenominator w ∧ (cycleRoot w).den = 7 ∧ G = 195/49 ∧ G.den = 49 := by
  let E : Matrix (Fin 2) (Fin 1) ℚ := fun i _ => ![(5/7 : ℚ), 11/7] i
  have hU : actualPreimages [1,3] (fun _ : Fin 1 => (1 : ℤ[X])) = E := by
    ext i j
    change (aeval (PolynomialForcing.ratMatrix (cycleShift [1,3])) (1 : ℤ[X])).mulVec
      (phaseRoot [1,3]) i = E i j
    simp only [map_one, Matrix.one_mulVec]
    fin_cases i <;> fin_cases j <;>
      norm_num [E, phaseRoot, cycleRoot, cycleDenominator, wordNumerator,
        List.rotate_eq_drop_append_take_mod]
  have hM : E * E.transpose = !![(25/49 : ℚ), 55/49; 55/49, 121/49] := by
    ext i j
    change (∑ k : Fin 1, E i k * E j k) = _
    fin_cases i <;> fin_cases j <;>
      norm_num [E, Fin.sum_univ_one]
  have hG : (1 + E * E.transpose).det = (195/49 : ℚ) := by
    rw [hM]
    norm_num [Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply]
  dsimp only
  simp only [hU, hG]
  norm_num [cycleRoot, cycleDenominator, wordNumerator]

/-- Coordinatewise clearing alone does not justify the joint b-squared bound. -/
theorem separate_fraction_counterexample :
    let U : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal (fun _ => 1/2)
    (∀ i j, (2 : ℚ)*U i j = if i = j then 1 else 0) ∧
      (1 + U * U.transpose).det.den = 16 ∧
      ¬(1 + U * U.transpose).det.den ∣ (2 : ℕ)^2 := by
  dsimp only
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal]
  · norm_num [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.diagonal]

#print axioms homogeneous_eq_zero
#print axioms cycle_det_ne_zero
#print axioms actual_inverse_eq
#print axioms actual_inverse_gram_den_dvd
#print axioms actual_gram_factorization
#print axioms actual_sharpness
#print axioms separate_fraction_counterexample

end CollatzConjecture.CyclePolynomialGram
