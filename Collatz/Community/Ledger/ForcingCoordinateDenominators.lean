import Collatz.Community.Ledger.OptimalForcingNormalization

/-! # Exact denominators at every actual forcing coordinate
For arbitrary signed forcing, every phase of a column has the same exact
denominator. Every row therefore detects the whole family's clearing multiplier.
-/

namespace CollatzConjecture.ForcingCoordinateDenominators

open OptimalForcingNormalization

theorem den_dvd_iff_integral (q : ℚ) (t : ℕ) :
    q.den ∣ t ↔ ∃ z : ℤ, (t : ℚ)*q = (z : ℚ) := by
  constructor
  · rintro ⟨k,hk⟩
    have hq : (q.den : ℚ)*q = (q.num : ℚ) := by
      have hn : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
      simpa only [mul_comm] using (eq_div_iff hn).mp (Rat.num_div_den q).symm
    refine ⟨(k : ℤ)*q.num,?_⟩
    rw [hk,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
    calc
      _ = (k : ℚ)*((q.den : ℚ)*q) := by ring
      _ = _ := by rw [hq]
  · rintro ⟨z,hz⟩
    exact ForcingGram.den_dvd_of_nat_mul_eq_int hz

theorem nat_mul_den_of_coprime (q : ℚ) (m : ℕ) (hc : Nat.Coprime m q.den) :
    ((m : ℚ)*q).den = q.den := by
  rw [Rat.mul_den]
  simp only [Rat.num_natCast,Rat.den_natCast,one_mul,Int.natAbs_mul,Int.natAbs_natCast]
  rw [(hc.mul_left q.reduced).gcd_eq_one,Nat.div_one]

theorem solution_den_dvd_multiplier (w : List ℕ) (hd : 0 < cycleDenominator w)
    (f : State w) (i : Fin w.length) :
    (solution w f i).den ∣ multiplier w [f] := by
  have h : Clears w [f] (multiplier w [f]) :=
    (clears_iff w hd [f] _).mpr (dvd_refl _)
  obtain ⟨v,hv⟩ := h f (by simp)
  exact ForcingGram.den_dvd_of_nat_mul_eq_int (hv i)

theorem solution_den_dvd_shape (w : List ℕ) (hd : 0 < cycleDenominator w)
    (f : State w) (i : Fin w.length) :
    (solution w f i).den ∣ cycleDenominatorNat w := by
  exact dvd_trans (solution_den_dvd_multiplier w hd f i)
    (Nat.div_dvd_of_dvd (FiniteForcingCokernel.index_dvd_denominator w [f]))

theorem solution_edge (w : List ℕ) (hd : 0 < cycleDenominator w)
    (f : State w) (i : Fin w.length) :
    (2 : ℚ)^BinaryAlphabet.phaseExponent w i * solution w f ((finRotate w.length) i) -
      3*solution w f i = (f i : ℚ) := by
  have h := congrFun (solution_equation w hd f) i
  rw [PolynomialForcing.recurrenceMatrix,CyclePolynomialGram.cycleShift_cast,
    Matrix.sub_mulVec] at h
  change (CyclePolynomialGram.weightedShift (finRotate w.length)
      (fun i => (2 : ℚ)^BinaryAlphabet.phaseExponent w i)).mulVec (solution w f) i -
    (3 : Matrix (Fin w.length) (Fin w.length) ℚ).mulVec (solution w f) i = _ at h
  rw [CyclePolynomialGram.weightedShift_mulVec,Matrix.ofNat_mulVec] at h
  exact h

theorem adjacent_solution_den (w : List ℕ) (hd : 0 < cycleDenominator w)
    (f : State w) (i : Fin w.length) :
    (solution w f ((finRotate w.length) i)).den = (solution w f i).den := by
  have h2 : Nat.Coprime (2^BinaryAlphabet.phaseExponent w i)
      (solution w f ((finRotate w.length) i)).den :=
    ((cycleDenominatorNat_coprime_two w hd).pow_left _).of_dvd_right
      (solution_den_dvd_shape w hd f _)
  have h3 : Nat.Coprime 3 (solution w f i).den :=
    (cycleDenominatorNat_coprime_three w hd).of_dvd_right
      (solution_den_dvd_shape w hd f i)
  have he : ((2^BinaryAlphabet.phaseExponent w i : ℕ) : ℚ) *
      solution w f ((finRotate w.length) i) = 3*solution w f i + (f i : ℚ) := by
    push_cast
    linarith [solution_edge w hd f i]
  have h := congrArg Rat.den he
  rw [nat_mul_den_of_coprime _ _ h2,Rat.add_intCast_den] at h
  exact h.trans (nat_mul_den_of_coprime _ 3 h3)

theorem eq_of_finRotate_invariant {α : Type*} {n : ℕ} (v : Fin (n+1) → α)
    (h : ∀ i, v ((finRotate (n+1)) i) = v i) (i j : Fin (n+1)) : v i = v j := by
  have h0 (i : Fin (n+1)) : v i = v 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have hi := h i.castSucc
      have hr : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
      rw [hr] at hi
      exact hi.trans ih
  exact (h0 i).trans (h0 j).symm

theorem solution_den_eq (w : List ℕ) (hd : 0 < cycleDenominator w)
    (f : State w) (i j : Fin w.length) :
    (solution w f i).den = (solution w f j).den := by
  cases w with
  | nil => simp [cycleDenominator] at hd
  | cons a w =>
    exact eq_of_finRotate_invariant (n := w.length)
      (fun i => (solution (a::w) f i).den) (adjacent_solution_den (a::w) hd f) i j

theorem solution_den_eq_multiplier (w : List ℕ) (hd : 0 < cycleDenominator w)
    (f : State w) (i : Fin w.length) :
    (solution w f i).den = multiplier w [f] := by
  apply Nat.dvd_antisymm
  · exact solution_den_dvd_multiplier w hd f i
  · apply (clears_iff w hd [f] _).mp
    intro g hg
    have he : g=f := by simpa using hg
    subst g
    have hall (j : Fin w.length) :
        ∃ z : ℤ, ((solution w f i).den : ℚ)*solution w f j = (z : ℚ) := by
      apply (den_dvd_iff_integral _ _).mp
      rw [solution_den_eq w hd f j i]
    choose v hv using hall
    exact ⟨v,hv⟩

theorem solution_den_formula (w : List ℕ) (hd : 0 < cycleDenominator w)
    (f : State w) (i : Fin w.length) :
    (solution w f i).den = cycleDenominatorNat w /
      Int.gcd (cycleDenominatorNat w : ℤ) (CycleForcing.cofactor w f) := by
  rw [solution_den_eq_multiplier w hd f i]
  rfl

theorem coordinate_integral_iff (w : List ℕ) (hd : 0 < cycleDenominator w)
    (f : State w) (i : Fin w.length) :
    (∃ z : ℤ, solution w f i = (z : ℚ)) ↔
      (cycleDenominatorNat w : ℤ) ∣ CycleForcing.cofactor w f := by
  have h := (den_dvd_iff_integral (solution w f i) 1).symm
  simp only [Nat.cast_one,one_mul] at h
  rw [solution_den_eq_multiplier w hd f i] at h
  exact h.trans (by simpa using multiplier_dvd_iff w hd [f] 1)

theorem family_coordinate_den_formula (w : List ℕ) (hd : 0 < cycleDenominator w)
    (fs : List (State w)) (i : Fin w.length) (j : Fin fs.length) :
    (inverseFamily w fs i j).den = cycleDenominatorNat w /
      Int.gcd (cycleDenominatorNat w : ℤ) (CycleForcing.cofactor w (fs.get j)) :=
  solution_den_formula w hd (fs.get j) i

theorem family_coordinate_integral_iff (w : List ℕ) (hd : 0 < cycleDenominator w)
    (fs : List (State w)) (i : Fin w.length) (j : Fin fs.length) :
    (∃ z : ℤ, inverseFamily w fs i j = (z : ℚ)) ↔
      (cycleDenominatorNat w : ℤ) ∣ CycleForcing.cofactor w (fs.get j) :=
  coordinate_integral_iff w hd (fs.get j) i

theorem row_lcm (w : List ℕ) (hd : 0 < cycleDenominator w)
    (fs : List (State w)) (i : Fin w.length) :
    Finset.univ.lcm (fun j => (inverseFamily w fs i j).den) = multiplier w fs := by
  classical
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro j hj
    obtain ⟨z,hz⟩ := (optimal_common_multiplier w hd fs _).mpr (dvd_refl _) i j
    exact ForcingGram.den_dvd_of_nat_mul_eq_int hz
  · apply (optimal_common_multiplier w hd fs _).mp
    intro k j
    apply (den_dvd_iff_integral _ _).mp
    have he : (inverseFamily w fs k j).den = (inverseFamily w fs i j).den :=
      solution_den_eq w hd (fs.get j) k i
    rw [he]
    exact Finset.dvd_lcm (Finset.mem_univ j)

theorem row_clearing_iff (w : List ℕ) (hd : 0 < cycleDenominator w)
    (fs : List (State w)) (i : Fin w.length) (t : ℕ) :
    (∀ j, ∃ z : ℤ, (t : ℚ)*inverseFamily w fs i j = (z : ℚ)) ↔
      multiplier w fs ∣ t := by
  rw [← row_lcm w hd fs i,Finset.lcm_dvd_iff]
  simp only [Finset.mem_univ,forall_const]
  exact forall_congr' fun j => (den_dvd_iff_integral _ _).symm

theorem coordinate_numerator_coprime (w : List ℕ) (hd : 0 < cycleDenominator w)
    (f : State w) (i : Fin w.length) :
    Nat.Coprime (solution w f i).num.natAbs
      (cycleDenominatorNat w / Int.gcd (cycleDenominatorNat w : ℤ) (CycleForcing.cofactor w f)) := by
  rw [← solution_den_formula w hd f i]
  exact Rat.reduced _

theorem classification (w : List ℕ) (hd : 0 < cycleDenominator w)
    (fs : List (State w)) :
    (∀ i j, (inverseFamily w fs i j).den = cycleDenominatorNat w /
      Int.gcd (cycleDenominatorNat w : ℤ) (CycleForcing.cofactor w (fs.get j))) ∧
    (∀ i, Finset.univ.lcm (fun j => (inverseFamily w fs i j).den) = multiplier w fs) ∧
    (∀ i j, (∃ z : ℤ, inverseFamily w fs i j = (z : ℚ)) ↔
      (cycleDenominatorNat w : ℤ) ∣ CycleForcing.cofactor w (fs.get j)) :=
  ⟨family_coordinate_den_formula w hd fs,row_lcm w hd fs,family_coordinate_integral_iff w hd fs⟩

abbrev splitColumns : List (State [1,3,1,3]) :=
  [(25 : ℤ) • Pi.single 0 1,(7 : ℤ) • Pi.single 0 1]

theorem split_column_denominators (i : Fin 4) :
    (solution [1,3,1,3] ((25 : ℤ) • Pi.single 0 1) i).den = 7 ∧
    (solution [1,3,1,3] ((7 : ℤ) • Pi.single 0 1) i).den = 25 := by
  have hd : 0 < cycleDenominator [1,3,1,3] := by norm_num [cycleDenominator]
  constructor
  · rw [solution_den_formula _ hd, map_zsmul]
    norm_num [CycleForcing.cofactor_single_zero,cycleDenominatorNat]
  · rw [solution_den_formula _ hd, map_zsmul]
    norm_num [CycleForcing.cofactor_single_zero,cycleDenominatorNat]

theorem split_multiplier : multiplier [1,3,1,3] splitColumns = 175 := by
  dsimp only [multiplier,splitColumns,FiniteForcingCokernel.index]
  rw [map_zsmul,map_zsmul]
  norm_num [CycleForcing.cofactor_single_zero,cycleDenominatorNat]

theorem actual_row_lcm_example :
    0 < cycleDenominator [1,3,1,3] ∧ multiplier [1,3,1,3] splitColumns = 175 ∧
    (∀ i, Finset.univ.lcm (fun j => (inverseFamily [1,3,1,3] splitColumns i j).den) = 175) ∧
    (∀ i j, (inverseFamily [1,3,1,3] splitColumns i j).den < 175) := by
  have hd : 0 < cycleDenominator [1,3,1,3] := by norm_num [cycleDenominator]
  refine ⟨hd,split_multiplier,?_,?_⟩
  · intro i
    rw [row_lcm _ hd,split_multiplier]
  · intro i j
    fin_cases j
    · change (solution [1,3,1,3] ((25 : ℤ) • Pi.single 0 1) i).den < 175
      rw [(split_column_denominators i).1]
      decide
    · change (solution [1,3,1,3] ((7 : ℤ) • Pi.single 0 1) i).den < 175
      rw [(split_column_denominators i).2]
      decide

#print axioms classification
#print axioms row_clearing_iff
#print axioms coordinate_numerator_coprime
#print axioms actual_row_lcm_example

end CollatzConjecture.ForcingCoordinateDenominators
