import Collatz.Community.Ledger.SharedFractionMinors
import Collatz.Community.Ledger.CyclePolynomialGram
import Collatz.Community.Ledger.CycleForcing

/-! # Actual cofactor-admissible forcing: all minor denominator bounds
All residual witnesses come from the exact integer cofactor test.
The phase vector and positivity supply clearing and nonsingularity.
-/

namespace CollatzConjecture.CycleForcingMinors

open Polynomial BinaryAlphabet CyclePolynomialGram
open scoped BigOperators

theorem phaseExponent_eq_get (w : List ℕ) (i : Fin w.length) :
    phaseExponent w i = w[i.val] := by
  have hhead (l : List ℕ) : l.headD 0 = l.head?.getD 0 := by
    cases l <;> rfl
  unfold phaseExponent
  rw [hhead, List.head?_rotate i.isLt, List.getElem?_eq_getElem i.isLt]
  rfl

def integerRecurrence (w : List ℕ) :
    Matrix (Fin w.length) (Fin w.length) ℤ :=
  cycleShift w - 3

theorem integerRecurrence_mulVec (w : List ℕ) (v : Fin w.length → ℤ) :
    (integerRecurrence w).mulVec v = CycleForcing.recurrence w v := by
  ext i
  rw [integerRecurrence, Matrix.sub_mulVec]
  change (cycleShift w).mulVec v i - (3 : Matrix _ _ ℤ).mulVec v i = _
  rw [cycleShift, weightedShift_mulVec, Matrix.ofNat_mulVec]
  change (2 : ℤ)^phaseExponent w i * v ((finRotate w.length) i) - 3*v i = _
  rw [phaseExponent_eq_get]
  rfl

theorem integerRecurrence_cast (w : List ℕ) :
    (integerRecurrence w).map (Int.castRingHom ℚ) =
      PolynomialForcing.recurrenceMatrix (cycleShift w) := by
  change (Int.castRingHom ℚ).mapMatrix (cycleShift w - 3) =
    (Int.castRingHom ℚ).mapMatrix (cycleShift w) - 3
  rw [map_sub, map_ofNat]

theorem rational_recurrence_cast (w : List ℕ) (v : Fin w.length → ℤ) :
    (PolynomialForcing.recurrenceMatrix (cycleShift w)).mulVec (fun i => (v i : ℚ)) =
      fun i => (CycleForcing.recurrence w v i : ℚ) := by
  ext i
  have h := (Int.castRingHom ℚ).map_mulVec (integerRecurrence w) v i
  rw [integerRecurrence_cast, integerRecurrence_mulVec] at h
  simpa [Function.comp_def] using h.symm

variable {J : Type*}

noncomputable def inverseForcing (w : List ℕ)
    (R : Matrix (Fin w.length) J ℤ) : Matrix (Fin w.length) J ℚ :=
  (PolynomialForcing.recurrenceMatrix (cycleShift w))⁻¹ * R.map (Int.castRingHom ℚ)

def Admissible (w : List ℕ) (R : Matrix (Fin w.length) J ℤ) : Prop :=
  ∀ j, (Nat.gcd (cycleDenominatorNat w) (wordNumerator w) : ℤ) ∣
    CycleForcing.cofactor w (fun i => R i j)

theorem exists_shared_fraction (w : List ℕ) (hd : 0 < cycleDenominator w)
    (R : Matrix (Fin w.length) J ℤ) (hR : Admissible w R) :
    ∃ (V : Matrix (Fin w.length) J ℤ) (c : J → ℤ),
      inverseForcing w R =
        SharedFractionGram.family (V.map (Int.castRingHom ℚ))
          (fun i => ((phaseHeight w i : ℤ) : ℚ)) (fun j => (c j : ℚ))
          (cycleRoot w).den := by
  classical
  choose c v hv using fun j =>
    (CycleForcing.forcing_subgroup_iff w hd (fun i => R i j)).mpr (hR j)
  let V : Matrix (Fin w.length) J ℤ := fun i j => v j i
  let W : Matrix (Fin w.length) J ℚ :=
    V.map (Int.castRingHom ℚ) + Matrix.vecMulVec (phaseRoot w) (fun j => (c j : ℚ))
  let A := PolynomialForcing.recurrenceMatrix (cycleShift w)
  have hW (j : J) : (fun i => W i j) =
      (fun i => (V i j : ℚ)) + (c j : ℚ) • phaseRoot w := by
    ext i
    simp [W, Matrix.map_apply, Matrix.vecMulVec, mul_comm]
  have hAU : A * W = R.map (Int.castRingHom ℚ) := by
    ext i j
    change A.mulVec (fun i => W i j) i = _
    rw [hW, Matrix.mulVec_add, Matrix.mulVec_smul, phase_recurrence w hd,
      rational_recurrence_cast]
    have h : CycleForcing.recurrence w (v j) i + c j = R i j := by
      simpa using congrFun (hv j) i
    have hcq : (CycleForcing.recurrence w (v j) i : ℚ) + (c j : ℚ) = (R i j : ℚ) := by
      exact_mod_cast h
    simpa [V, Matrix.map_apply] using hcq
  have hU : inverseForcing w R = W := by
    change A⁻¹ * R.map (Int.castRingHom ℚ) = W
    rw [← hAU, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (cycle_det_ne_zero w hd)),
      Matrix.one_mul]
  have hx (i : Fin w.length) :
      phaseRoot w i = ((phaseHeight w i : ℤ) : ℚ)/(cycleRoot w).den := by
    apply (eq_div_iff (by exact_mod_cast (Rat.den_pos (cycleRoot w)).ne' :
      ((cycleRoot w).den : ℚ) ≠ 0)).mpr
    simpa only [Int.cast_natCast, mul_comm] using den_mul_phaseRoot w hd i
  refine ⟨V,c,?_⟩
  rw [hU]
  ext i j
  simp [W, SharedFractionGram.family, Matrix.map_apply, Matrix.vecMulVec, hx]

variable [Fintype J] {K : Type*} [Fintype K] [DecidableEq K]

omit [Fintype J] in
theorem actual_minor_den_dvd (w : List ℕ) (hd : 0 < cycleDenominator w)
    (R : Matrix (Fin w.length) J ℤ) (hR : Admissible w R)
    (a : K → Fin w.length) (d : K → J) :
    (((inverseForcing w R).submatrix a d).det).den ∣ (cycleRoot w).den := by
  obtain ⟨V,c,hU⟩ := exists_shared_fraction w hd R hR
  rw [hU]
  exact SharedFractionMinors.minor_den_dvd V (fun i => (phaseHeight w i : ℤ)) c
    (cycleRoot w).den (Rat.den_pos _) a d

theorem actual_based_gram_minor_den_dvd (w : List ℕ) (hd : 0 < cycleDenominator w)
    (R : Matrix (Fin w.length) J ℤ) (hR : Admissible w R)
    (C : Matrix (Fin w.length) (Fin w.length) ℤ)
    (a d : K → Fin w.length) :
    (((C.map (Int.castRingHom ℚ) + inverseForcing w R *
      (inverseForcing w R).transpose).submatrix a d).det).den ∣ (cycleRoot w).den^2 := by
  obtain ⟨V,c,hU⟩ := exists_shared_fraction w hd R hR
  rw [hU]
  exact SharedFractionMinors.gram_minor_den_dvd C V (fun i => (phaseHeight w i : ℤ)) c
    (cycleRoot w).den (Rat.den_pos _) a d

theorem actual_gram_minor_den_dvd (w : List ℕ) (hd : 0 < cycleDenominator w)
    (R : Matrix (Fin w.length) J ℤ) (hR : Admissible w R)
    (a d : K → Fin w.length) :
    (((inverseForcing w R * (inverseForcing w R).transpose).submatrix a d).det).den ∣
      (cycleRoot w).den^2 := by
  have h := actual_based_gram_minor_den_dvd w hd R hR 0 a d
  have hz : (0 : Matrix (Fin w.length) (Fin w.length) ℤ).map (Int.castRingHom ℚ) = 0 := by
    ext i j
    simp
  rw [hz, zero_add] at h
  exact h

theorem actual_normalized_gram_minor_den_dvd (w : List ℕ) (hd : 0 < cycleDenominator w)
    (R : Matrix (Fin w.length) J ℤ) (hR : Admissible w R)
    (a d : K → Fin w.length) :
    (((1 + inverseForcing w R * (inverseForcing w R).transpose).submatrix a d).det).den ∣
      (cycleRoot w).den^2 := by
  have h := actual_based_gram_minor_den_dvd w hd R hR 1 a d
  have hone : (1 : Matrix (Fin w.length) (Fin w.length) ℤ).map (Int.castRingHom ℚ) = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.map_apply, Matrix.one_apply, hij]
  rwa [hone] at h

noncomputable def sharpPolynomials : Fin 2 → ℤ[X] := ![1,X]
def sharpForcing : Matrix (Fin 2) (Fin 2) ℤ := !![1,2;1,8]
def sharpPreimage : Matrix (Fin 2) (Fin 2) ℚ := !![5/7,22/7;11/7,40/7]

theorem sharp_forcing_polynomial :
    actualForcing [1,3] sharpPolynomials = sharpForcing := by
  ext i j
  fin_cases j
  · change (aeval (cycleShift [1,3]) (1 : ℤ[X])).mulVec (1 : Fin 2 → ℤ) i =
      sharpForcing i 0
    simp only [map_one, Matrix.one_mulVec]
    fin_cases i <;> norm_num [sharpForcing]
  · change (aeval (cycleShift [1,3]) (X : ℤ[X])).mulVec (1 : Fin 2 → ℤ) i =
      sharpForcing i 1
    simp only [aeval_X]
    rw [cycleShift, weightedShift_mulVec]
    fin_cases i <;> norm_num [sharpForcing, phaseExponent,
      List.rotate_eq_drop_append_take_mod]

theorem sharp_preimage_polynomial :
    actualPreimages [1,3] sharpPolynomials = sharpPreimage := by
  ext i j
  fin_cases j
  · change (aeval (PolynomialForcing.ratMatrix (cycleShift [1,3])) (1 : ℤ[X])).mulVec
      (phaseRoot [1,3]) i = sharpPreimage i 0
    simp only [map_one, Matrix.one_mulVec]
    fin_cases i <;> norm_num [sharpPreimage, phaseRoot, cycleRoot,
      cycleDenominator, wordNumerator, List.rotate_eq_drop_append_take_mod]
  · change (aeval (PolynomialForcing.ratMatrix (cycleShift [1,3])) (X : ℤ[X])).mulVec
      (phaseRoot [1,3]) i = sharpPreimage i 1
    simp only [aeval_X]
    rw [cycleShift_cast, weightedShift_mulVec]
    fin_cases i <;> norm_num [sharpPreimage, phaseExponent, phaseRoot, cycleRoot,
      cycleDenominator, wordNumerator, List.rotate_eq_drop_append_take_mod]

theorem sharp_inverse : inverseForcing [1,3] sharpForcing = sharpPreimage := by
  unfold inverseForcing
  rw [← sharp_forcing_polynomial,
    actual_inverse_eq [1,3] (by norm_num [cycleDenominator]) sharpPolynomials,
    sharp_preimage_polynomial]

theorem actual_higher_minor_sharpness :
    0 < cycleDenominator [1,3] ∧
    Admissible [1,3] sharpForcing ∧ (cycleRoot [1,3]).den = 7 ∧
    (inverseForcing [1,3] sharpForcing).det = -6/7 ∧
    (inverseForcing [1,3] sharpForcing).det.den = 7 ∧
    (inverseForcing [1,3] sharpForcing *
      (inverseForcing [1,3] sharpForcing).transpose).det = 36/49 ∧
    (inverseForcing [1,3] sharpForcing *
      (inverseForcing [1,3] sharpForcing).transpose).det.den = 49 := by
  have had : Admissible [1,3] sharpForcing := by
    intro j
    norm_num [cycleDenominatorNat, wordNumerator]
  have hdet : sharpPreimage.det = (-6/7 : ℚ) := by
    norm_num [sharpPreimage, Matrix.det_fin_two]
  have hgram : (sharpPreimage * sharpPreimage.transpose).det = (36/49 : ℚ) := by
    rw [Matrix.det_mul, Matrix.det_transpose, hdet]
    norm_num
  rw [sharp_inverse]
  refine ⟨by norm_num [cycleDenominator], had, ?_, hdet, ?_, hgram, ?_⟩
  · norm_num [cycleRoot, cycleDenominator, wordNumerator]
  · rw [hdet]
    norm_num
  · rw [hgram]
    norm_num

#print axioms exists_shared_fraction
#print axioms actual_minor_den_dvd
#print axioms actual_gram_minor_den_dvd
#print axioms actual_normalized_gram_minor_den_dvd
#print axioms actual_higher_minor_sharpness

end CollatzConjecture.CycleForcingMinors
