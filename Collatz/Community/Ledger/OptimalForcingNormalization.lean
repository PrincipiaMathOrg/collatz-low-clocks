import Collatz.Community.Ledger.FiniteForcingCokernel

/-! # Optimal normalization for arbitrary actual integer forcing
The exact remaining integer quotient and the least common inverse denominator
multiply to the actual cycle denominator. All minors follow from one shared
fractional direction, with no admissibility premise on the forcing columns.
-/

namespace CollatzConjecture.OptimalForcingNormalization

open CycleForcing CycleForcingMinors
open Polynomial
open scoped BigOperators

abbrev State (w : List ℕ) := Fin w.length → ℤ

def multiplier (w : List ℕ) (fs : List (State w)) : ℕ :=
  cycleDenominatorNat w / FiniteForcingCokernel.index w fs

theorem index_mul_multiplier (w : List ℕ) (fs : List (State w)) :
    FiniteForcingCokernel.index w fs * multiplier w fs = cycleDenominatorNat w := by
  exact Nat.mul_div_cancel' (FiniteForcingCokernel.index_dvd_denominator w fs)

theorem multiplier_pos (w : List ℕ) (hd : 0 < cycleDenominator w)
    (fs : List (State w)) : 0 < multiplier w fs := by
  have hp := index_mul_multiplier w fs
  have hD : 0 < cycleDenominatorNat w := by
    have h := cycleDenominatorNat_cast w hd
    omega
  nlinarith

theorem dvd_mul_gcd_iff (d t a b : ℤ) :
    d ∣ t * (Int.gcd a b : ℤ) ↔ d ∣ t*a ∧ d ∣ t*b := by
  constructor
  · intro h
    exact ⟨dvd_trans h (mul_dvd_mul_left t (Int.gcd_dvd_left a b)),
      dvd_trans h (mul_dvd_mul_left t (Int.gcd_dvd_right a b))⟩
  · rintro ⟨ha,hb⟩
    rw [Int.gcd_eq_gcd_ab, mul_add, ← mul_assoc, ← mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)

theorem index_clearing_iff (w : List ℕ) (fs : List (State w)) (t : ℤ) :
    (cycleDenominatorNat w : ℤ) ∣ t * (FiniteForcingCokernel.index w fs : ℤ) ↔
      ∀ f ∈ fs, (cycleDenominatorNat w : ℤ) ∣ t * cofactor w f := by
  induction fs with
  | nil => simp [FiniteForcingCokernel.index]
  | cons f fs ih =>
    rw [FiniteForcingCokernel.index, dvd_mul_gcd_iff, ih]
    simp only [List.forall_mem_cons, and_comm]

theorem multiplier_dvd_iff (w : List ℕ) (hd : 0 < cycleDenominator w)
    (fs : List (State w)) (t : ℕ) :
    multiplier w fs ∣ t ↔
      ∀ f ∈ fs, (cycleDenominatorNat w : ℤ) ∣ (t : ℤ) * cofactor w f := by
  rw [← index_clearing_iff]
  have hp : (cycleDenominatorNat w : ℤ) =
      (FiniteForcingCokernel.index w fs : ℤ) * (multiplier w fs : ℤ) := by
    exact_mod_cast (index_mul_multiplier w fs).symm
  have hg : (FiniteForcingCokernel.index w fs : ℤ) ≠ 0 := by
    exact_mod_cast (FiniteForcingCokernel.index_pos w hd fs).ne'
  rw [hp, mul_comm (t : ℤ), mul_dvd_mul_iff_left hg]
  exact Int.natCast_dvd_natCast.symm

noncomputable def solution (w : List ℕ) (f : State w) : Fin w.length → ℚ :=
  (PolynomialForcing.recurrenceMatrix (CyclePolynomialGram.cycleShift w))⁻¹.mulVec
    (fun i => (f i : ℚ))

theorem solution_equation (w : List ℕ) (hd : 0 < cycleDenominator w) (f : State w) :
    (PolynomialForcing.recurrenceMatrix (CyclePolynomialGram.cycleShift w)).mulVec
      (solution w f) = fun i => (f i : ℚ) := by
  rw [solution, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (CyclePolynomialGram.cycle_det_ne_zero w hd)),
    Matrix.one_mulVec]

theorem solution_recurrence (w : List ℕ) (hd : 0 < cycleDenominator w) (v : State w) :
    solution w (recurrence w v) = fun i => (v i : ℚ) := by
  unfold solution
  rw [← rational_recurrence_cast, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (CyclePolynomialGram.cycle_det_ne_zero w hd)),
    Matrix.one_mulVec]

theorem solution_zsmul (w : List ℕ) (f : State w) (t : ℤ) :
    solution w (t • f) = (t : ℚ) • solution w f := by
  unfold solution
  have h : (fun i => ((t • f) i : ℚ)) = (t : ℚ) • (fun i => (f i : ℚ)) := by
    ext i
    simp
  rw [h, Matrix.mulVec_smul]

theorem solution_integral_iff (w : List ℕ) (hd : 0 < cycleDenominator w)
    (f : State w) :
    (∃ v : State w, solution w f = fun i => (v i : ℚ)) ↔
      (cycleDenominatorNat w : ℤ) ∣ cofactor w f := by
  rw [cycleDenominatorNat_cast w hd, ← solvable_iff_divides]
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨v,?_⟩
    have h := solution_equation w hd f
    rw [hv, rational_recurrence_cast] at h
    ext i
    exact_mod_cast congrFun h i
  · rintro ⟨v,hv⟩
    exact ⟨v,hv ▸ solution_recurrence w hd v⟩

def Clears (w : List ℕ) (fs : List (State w)) (t : ℕ) : Prop :=
  ∀ f ∈ fs, ∃ v : State w, ∀ i, (t : ℚ) * solution w f i = (v i : ℚ)

theorem clears_iff (w : List ℕ) (hd : 0 < cycleDenominator w)
    (fs : List (State w)) (t : ℕ) : Clears w fs t ↔ multiplier w fs ∣ t := by
  rw [multiplier_dvd_iff w hd]
  apply forall₂_congr
  intro f hf
  have h := solution_integral_iff w hd ((t : ℤ) • f)
  rw [solution_zsmul, map_zsmul] at h
  simpa only [zsmul_eq_mul, Int.cast_id, Int.cast_natCast, funext_iff,
    Pi.smul_apply, smul_eq_mul] using h

def forcingMatrix (w : List ℕ) (fs : List (State w)) :
    Matrix (Fin w.length) (Fin fs.length) ℤ := fun i j => fs.get j i

noncomputable def inverseFamily (w : List ℕ) (fs : List (State w)) :
    Matrix (Fin w.length) (Fin fs.length) ℚ := inverseForcing w (forcingMatrix w fs)

theorem solution_column (w : List ℕ) (fs : List (State w)) (j : Fin fs.length) :
    (fun i => inverseFamily w fs i j) = solution w (fs.get j) := rfl

theorem clears_iff_entries (w : List ℕ) (fs : List (State w)) (t : ℕ) :
    Clears w fs t ↔ ∀ i j, ∃ z : ℤ,
      (t : ℚ) * inverseFamily w fs i j = (z : ℚ) := by
  classical
  unfold Clears
  rw [List.forall_mem_iff_get]
  constructor
  · intro h i j
    obtain ⟨v,hv⟩ := h j
    exact ⟨v i,hv i⟩
  · intro h j
    choose v hv using fun i => h i j
    exact ⟨v,hv⟩

theorem optimal_common_multiplier (w : List ℕ) (hd : 0 < cycleDenominator w)
    (fs : List (State w)) (t : ℕ) :
    (∀ i j, ∃ z : ℤ, (t : ℚ) * inverseFamily w fs i j = (z : ℚ)) ↔
      multiplier w fs ∣ t :=
  (clears_iff_entries w fs t).symm.trans (clears_iff w hd fs t)

theorem exists_residue_generator (w : List ℕ) (hd : 0 < cycleDenominator w)
    (fs : List (State w)) :
    ∃ f0 : State w, (cycleDenominatorNat w : ℤ) ∣
      cofactor w f0 - (FiniteForcingCokernel.index w fs : ℤ) := by
  obtain ⟨f0,hf⟩ := CycleForcing.residue_surjective w hd
    ((FiniteForcingCokernel.index w fs : ℤ) : ZMod (cycleDenominatorNat w))
  refine ⟨f0,?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  change ((cofactor w f0 : ℤ) : ZMod (cycleDenominatorNat w)) =
    ((FiniteForcingCokernel.index w fs : ℤ) : ZMod (cycleDenominatorNat w)) at hf
  exact sub_eq_zero.mpr (by simpa only [Int.cast_natCast] using hf)

theorem exists_shared_fraction (w : List ℕ) (hd : 0 < cycleDenominator w)
    (fs : List (State w)) :
    ∃ (V : Matrix (Fin w.length) (Fin fs.length) ℤ)
      (y : State w) (c : Fin fs.length → ℤ),
      inverseFamily w fs = SharedFractionGram.family (V.map (Int.castRingHom ℚ))
        (fun i => (y i : ℚ)) (fun j => (c j : ℚ)) (multiplier w fs) := by
  classical
  let g := FiniteForcingCokernel.index w fs
  let L := multiplier w fs
  obtain ⟨f0,hf0⟩ := exists_residue_generator w hd fs
  have hprod : (L : ℤ) * (g : ℤ) = (cycleDenominatorNat w : ℤ) := by
    exact_mod_cast (by simpa [L,g,mul_comm] using index_mul_multiplier w fs)
  have hLf : (cycleDenominatorNat w : ℤ) ∣ cofactor w ((L : ℤ) • f0) := by
    rw [map_zsmul]
    simp only [zsmul_eq_mul, Int.cast_id]
    have h1 := dvd_mul_of_dvd_right hf0 (L : ℤ)
    have h2 : (cycleDenominatorNat w : ℤ) ∣ (L : ℤ) * (g : ℤ) := by
      rw [hprod]
    convert dvd_add h1 h2 using 1
    ring
  rw [cycleDenominatorNat_cast w hd] at hLf
  obtain ⟨y,hy⟩ := (solvable_iff_divides w _).mpr hLf
  have hcf (j : Fin fs.length) : (g : ℤ) ∣ cofactor w (fs.get j) :=
    FiniteForcingCokernel.index_dvd_cofactor_of_mem w fs _ (List.get_mem fs j)
  choose c hc using hcf
  have hres (j : Fin fs.length) :
      cycleDenominator w ∣ cofactor w (fs.get j - c j • f0) := by
    rw [← cycleDenominatorNat_cast w hd, map_sub, map_zsmul]
    simp only [zsmul_eq_mul, Int.cast_id]
    rw [hc j]
    convert dvd_mul_of_dvd_right hf0 (-c j) using 1
    ring
  choose v hv using fun j => (solvable_iff_divides w _).mpr (hres j)
  let V : Matrix (Fin w.length) (Fin fs.length) ℤ := fun i j => v j i
  let A := PolynomialForcing.recurrenceMatrix (CyclePolynomialGram.cycleShift w)
  let z : Fin w.length → ℚ := fun i => (y i : ℚ)/(L : ℚ)
  let W := SharedFractionGram.family (V.map (Int.castRingHom ℚ))
    (fun i => (y i : ℚ)) (fun j => (c j : ℚ)) L
  have hL : (L : ℚ) ≠ 0 := by
    exact_mod_cast (multiplier_pos w hd fs).ne'
  have hyQ : A.mulVec (fun i => (y i : ℚ)) = (L : ℚ) • (fun i => (f0 i : ℚ)) := by
    rw [rational_recurrence_cast, hy]
    ext i
    simp
  have hz : A.mulVec z = fun i => (f0 i : ℚ) := by
    have he : z = (L : ℚ)⁻¹ • (fun i => (y i : ℚ)) := by
      ext i
      simp [z,div_eq_mul_inv,mul_comm]
    rw [he, Matrix.mulVec_smul, hyQ, smul_smul, inv_mul_cancel₀ hL, one_smul]
  have hW (j : Fin fs.length) : (fun i => W i j) =
      (fun i => (V i j : ℚ)) + (c j : ℚ) • z := by
    ext i
    simp [W,SharedFractionGram.family,Matrix.map_apply,Matrix.vecMulVec,z,mul_comm]
  have hAW : A * W = (forcingMatrix w fs).map (Int.castRingHom ℚ) := by
    ext i j
    change A.mulVec (fun i => W i j) i = _
    rw [hW, Matrix.mulVec_add, Matrix.mulVec_smul, hz, rational_recurrence_cast]
    have hi : recurrence w (v j) i + c j * f0 i = fs.get j i := by
      have h := congrFun (hv j) i
      have h' : recurrence w (v j) i = fs.get j i - c j • f0 i := h
      simpa only [zsmul_eq_mul,Int.cast_id] using eq_sub_iff_add_eq.mp h'
    have hiQ : (recurrence w (v j) i : ℚ) + (c j : ℚ)*(f0 i : ℚ) =
        (fs.get j i : ℚ) := by exact_mod_cast hi
    simpa [V,forcingMatrix,Matrix.map_apply] using hiQ
  refine ⟨V,y,c,?_⟩
  change A⁻¹ * (forcingMatrix w fs).map (Int.castRingHom ℚ) = W
  rw [← hAW, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (CyclePolynomialGram.cycle_det_ne_zero w hd)),
    Matrix.one_mul]

variable {K : Type*} [Fintype K] [DecidableEq K]

theorem minor_den_dvd (w : List ℕ) (hd : 0 < cycleDenominator w)
    (fs : List (State w)) (a : K → Fin w.length) (d : K → Fin fs.length) :
    (((inverseFamily w fs).submatrix a d).det).den ∣ multiplier w fs := by
  obtain ⟨V,y,c,hU⟩ := exists_shared_fraction w hd fs
  rw [hU]
  exact SharedFractionMinors.minor_den_dvd V y c _ (multiplier_pos w hd fs) a d

theorem based_gram_minor_den_dvd (w : List ℕ) (hd : 0 < cycleDenominator w)
    (fs : List (State w)) (C : Matrix (Fin w.length) (Fin w.length) ℤ)
    (a d : K → Fin w.length) :
    (((C.map (Int.castRingHom ℚ) + inverseFamily w fs *
      (inverseFamily w fs).transpose).submatrix a d).det).den ∣ (multiplier w fs)^2 := by
  obtain ⟨V,y,c,hU⟩ := exists_shared_fraction w hd fs
  rw [hU]
  exact SharedFractionMinors.gram_minor_den_dvd C V y c _ (multiplier_pos w hd fs) a d

theorem gram_minor_den_dvd (w : List ℕ) (hd : 0 < cycleDenominator w)
    (fs : List (State w)) (a d : K → Fin w.length) :
    (((inverseFamily w fs * (inverseFamily w fs).transpose).submatrix a d).det).den ∣
      (multiplier w fs)^2 := by
  simpa using based_gram_minor_den_dvd w hd fs 0 a d

theorem normalized_gram_minor_den_dvd (w : List ℕ) (hd : 0 < cycleDenominator w)
    (fs : List (State w)) (a d : K → Fin w.length) :
    (((1 + inverseFamily w fs * (inverseFamily w fs).transpose).submatrix a d).det).den ∣
      (multiplier w fs)^2 := by
  have h := based_gram_minor_den_dvd w hd fs 1 a d
  have he : (1 : Matrix (Fin w.length) (Fin w.length) ℤ).map (Int.castRingHom ℚ) = 1 := by
    ext i j
    by_cases h : i=j <;> simp [Matrix.map_apply,Matrix.one_apply,h]
  rwa [he] at h

theorem cokernel_denominator_duality (w : List ℕ) (hd : 0 < cycleDenominator w)
    (fs : List (State w)) :
    Nat.card (FiniteForcingCokernel.Cokernel w fs) * multiplier w fs =
      cycleDenominatorNat w := by
  rw [FiniteForcingCokernel.cokernel_card w hd, index_mul_multiplier]

theorem adjoin_multiplier (w : List ℕ) (hd : 0 < cycleDenominator w)
    (fs : List (State w)) (f : State w) :
    multiplier w (f::fs) =
      (FiniteForcingCokernel.index w fs / FiniteForcingCokernel.index w (f::fs)) *
        multiplier w fs := by
  have hg := FiniteForcingCokernel.index_pos w hd (f::fs)
  have hratio := Nat.mul_div_cancel' (FiniteForcingCokernel.index_cons_dvd_tail w f fs)
  apply Nat.eq_of_mul_eq_mul_left hg
  calc
    _ = cycleDenominatorNat w := index_mul_multiplier w (f::fs)
    _ = FiniteForcingCokernel.index w fs * multiplier w fs := (index_mul_multiplier w fs).symm
    _ = _ := by rw [← mul_assoc, hratio]

theorem strict_saturation_cost (w : List ℕ) (hd : 0 < cycleDenominator w)
    (fs : List (State w)) (f : State w)
    (hdrop : FiniteForcingCokernel.index w (f::fs) < FiniteForcingCokernel.index w fs) :
    multiplier w fs < multiplier w (f::fs) := by
  have hL := multiplier_pos w hd fs
  have hg := FiniteForcingCokernel.index_pos w hd (f::fs)
  have h := Nat.mul_lt_mul_of_pos_right hdrop hL
  rw [index_mul_multiplier, ← index_mul_multiplier w (f::fs)] at h
  exact (Nat.mul_lt_mul_left hg).mp h

theorem admissible_iff (w : List ℕ) (hd : 0 < cycleDenominator w)
    (fs : List (State w)) :
    (∀ f ∈ fs, (Nat.gcd (cycleDenominatorNat w) (wordNumerator w) : ℤ) ∣ cofactor w f) ↔
      multiplier w fs ∣ (cycleRoot w).den := by
  rw [multiplier_dvd_iff w hd]
  apply forall₂_congr
  intro f hf
  have hp : (cycleDenominatorNat w : ℤ) = ((cycleRoot w).den : ℤ) *
      (Nat.gcd (cycleDenominatorNat w) (wordNumerator w) : ℤ) := by
    exact_mod_cast (by simpa [FiniteForcingCokernel.constant_index] using
      (FiniteForcingCokernel.constant_index_mul_den w hd).symm)
  have hb : ((cycleRoot w).den : ℤ) ≠ 0 := by exact_mod_cast (Rat.den_pos _).ne'
  rw [hp, mul_dvd_mul_iff_left hb]

theorem multiplier_constant (w : List ℕ) (hd : 0 < cycleDenominator w) :
    multiplier w [1] = (cycleRoot w).den := by
  rw [multiplier,FiniteForcingCokernel.constant_index,cycleRoot_den w hd]

theorem multiplier_polynomial (w : List ℕ) (hd : 0 < cycleDenominator w)
    (Ps : List ℤ[X]) :
    multiplier w (Ps.map (FiniteForcingCokernel.polynomialColumn w) ++ [1]) =
      (cycleRoot w).den := by
  unfold multiplier
  rw [FiniteForcingCokernel.polynomial_index_eq w hd]
  exact multiplier_constant w hd

abbrev sharpColumns : List (State [1,3,1,3]) := [Pi.single 0 1,1]

def sharpInverse : Matrix (Fin 4) (Fin 2) ℚ :=
  !![27/175,5/7;128/175,11/7;48/175,5/7;72/175,11/7]

def sharpRows : Fin 2 → Fin 4 := ![0,3]

theorem sharp_inverse : inverseFamily [1,3,1,3] sharpColumns = sharpInverse := by
  let A := PolynomialForcing.recurrenceMatrix (CyclePolynomialGram.cycleShift [1,3,1,3])
  have hAW : A * sharpInverse = (forcingMatrix [1,3,1,3] sharpColumns).map (Int.castRingHom ℚ) := by
    dsimp [A,PolynomialForcing.recurrenceMatrix,PolynomialForcing.ratMatrix,
      CyclePolynomialGram.cycleShift,CyclePolynomialGram.weightedShift,
      forcingMatrix,sharpColumns,List.length_cons,List.length_nil]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A,PolynomialForcing.recurrenceMatrix,PolynomialForcing.ratMatrix,
        CyclePolynomialGram.cycleShift,CyclePolynomialGram.weightedShift,
        BinaryAlphabet.phaseExponent,List.rotate_eq_drop_append_take_mod,
        Matrix.mul_apply,Fin.sum_univ_succ,sharpInverse,forcingMatrix,sharpColumns,
        Matrix.map_apply,Matrix.sub_apply,Matrix.ofNat_apply,finRotate_apply,Fin.add_def,
        Fin.val_natCast,Fin.coe_ofNat_eq_mod,Pi.single_apply] <;> rfl
  change A⁻¹ * (forcingMatrix [1,3,1,3] sharpColumns).map (Int.castRingHom ℚ) = sharpInverse
  rw [← hAW, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (CyclePolynomialGram.cycle_det_ne_zero [1,3,1,3]
      (by norm_num [cycleDenominator]))),Matrix.one_mul]

theorem actual_sharpness :
    0 < cycleDenominator [1,3,1,3] ∧ (cycleRoot [1,3,1,3]).den = 7 ∧
    multiplier [1,3,1,3] [1] = 7 ∧ multiplier [1,3,1,3] sharpColumns = 175 ∧
    FiniteForcingCokernel.index [1,3,1,3] [1] = 25 ∧
    FiniteForcingCokernel.index [1,3,1,3] sharpColumns = 1 ∧
    ((inverseFamily [1,3,1,3] sharpColumns).submatrix sharpRows id).det = -9/175 ∧
    ((inverseFamily [1,3,1,3] sharpColumns).submatrix sharpRows id).det.den = 175 ∧
    (((inverseFamily [1,3,1,3] sharpColumns) *
      (inverseFamily [1,3,1,3] sharpColumns).transpose).submatrix sharpRows sharpRows).det =
        81/30625 ∧
    (((inverseFamily [1,3,1,3] sharpColumns) *
      (inverseFamily [1,3,1,3] sharpColumns).transpose).submatrix sharpRows sharpRows).det.den =
        30625 := by
  have hd : 0 < cycleDenominator [1,3,1,3] := by norm_num [cycleDenominator]
  have hdata := FiniteForcingCokernel.exact_new_direction_example
  dsimp only at hdata
  have hidx : FiniteForcingCokernel.index [1,3,1,3] sharpColumns = 1 := hdata.2.2.2.2
  have hL : multiplier [1,3,1,3] sharpColumns = 175 := by
    rw [multiplier,hidx]
    norm_num [cycleDenominatorNat]
  have hminor : (sharpInverse.submatrix sharpRows id).det = (-9/175 : ℚ) := by
    norm_num [sharpInverse,sharpRows,Matrix.det_fin_two,Matrix.submatrix]
  have hgram : ((sharpInverse * sharpInverse.transpose).submatrix sharpRows sharpRows).det =
      (81/30625 : ℚ) := by
    change ((sharpInverse.submatrix sharpRows id) *
      (sharpInverse.submatrix sharpRows id).transpose).det = _
    rw [Matrix.det_mul,Matrix.det_transpose,hminor]
    norm_num
  rw [sharp_inverse]
  refine ⟨hd,hdata.2.2.1,?_,hL,hdata.2.2.2.1,hidx,hminor,?_,hgram,?_⟩
  · rw [multiplier_constant _ hd]
    exact hdata.2.2.1
  · rw [hminor]
    norm_num
  · rw [hgram]
    norm_num

#print axioms optimal_common_multiplier
#print axioms exists_shared_fraction
#print axioms minor_den_dvd
#print axioms based_gram_minor_den_dvd
#print axioms adjoin_multiplier
#print axioms actual_sharpness

end CollatzConjecture.OptimalForcingNormalization
