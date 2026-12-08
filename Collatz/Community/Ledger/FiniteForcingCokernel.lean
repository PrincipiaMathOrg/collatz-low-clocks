import Collatz.Community.Ledger.ActualForcingMinors

/-! # Exact finite-border cycle cokernels and polynomial saturation
Every finite family of signed integer forcing columns has one exact gcd index.
Adjoining integer-polynomial columns beside the constant forcing leaves the
remaining quotient unchanged.
-/

namespace CollatzConjecture.FiniteForcingCokernel

open Polynomial
open CycleForcing
open scoped BigOperators

abbrev State (w : List ℕ) := Fin w.length → ℤ

def lattice (w : List ℕ) : List (State w) → AddSubgroup (State w)
  | [] => (recurrence w).range
  | f :: fs => lattice w fs ⊔ AddSubgroup.zmultiples f

def index (w : List ℕ) : List (State w) → ℕ
  | [] => cycleDenominatorNat w
  | f :: fs => Int.gcd (index w fs : ℤ) (cofactor w f)

theorem index_cons_dvd_tail (w : List ℕ) (f : State w) (fs : List (State w)) :
    index w (f::fs) ∣ index w fs := by
  exact_mod_cast Int.gcd_dvd_left (index w fs : ℤ) (cofactor w f)

theorem index_dvd_denominator (w : List ℕ) (fs : List (State w)) :
    index w fs ∣ cycleDenominatorNat w := by
  induction fs with
  | nil => exact dvd_refl _
  | cons f fs ih => exact dvd_trans (index_cons_dvd_tail w f fs) ih

theorem index_pos (w : List ℕ) (hd : 0 < cycleDenominator w) (fs : List (State w)) :
    0 < index w fs := by
  induction fs with
  | nil =>
    have h := cycleDenominatorNat_cast w hd
    change 0 < cycleDenominatorNat w
    omega
  | cons f fs ih =>
    by_contra! h
    have hz : index w (f::fs) = 0 := by omega
    have hdiv := index_cons_dvd_tail w f fs
    rw [hz] at hdiv
    have : index w fs = 0 := by simpa using hdiv
    omega

theorem mem_lattice_iff (w : List ℕ) (hd : 0 < cycleDenominator w)
    (fs : List (State w)) (f : State w) :
    f ∈ lattice w fs ↔ (index w fs : ℤ) ∣ cofactor w f := by
  induction fs generalizing f with
  | nil =>
    change (∃ v, recurrence w v = f) ↔
      (cycleDenominatorNat w : ℤ) ∣ cofactor w f
    rw [cycleDenominatorNat_cast w hd]
    exact solvable_iff_divides w f
  | cons g fs ih =>
    change f ∈ lattice w fs ⊔ AddSubgroup.zmultiples g ↔
      (Int.gcd (index w fs : ℤ) (cofactor w g) : ℤ) ∣ cofactor w f
    rw [gcd_dvd_iff_congruence]
    constructor
    · intro hf
      obtain ⟨a,ha,b,hb,hab⟩ := AddSubgroup.mem_sup.mp hf
      obtain ⟨c,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
      refine ⟨c,?_⟩
      have hcof : cofactor w f - c*cofactor w g = cofactor w a := by
        rw [← hab, map_add, map_zsmul]
        simp only [zsmul_eq_mul, Int.cast_id]
        ring
      rw [hcof]
      exact (ih a).mp ha
    · rintro ⟨c,hc⟩
      apply AddSubgroup.mem_sup.mpr
      refine ⟨f-c • g, ?_, c • g, ?_, sub_add_cancel f (c • g)⟩
      · apply (ih (f-c • g)).mpr
        rw [map_sub, map_zsmul]
        simpa only [zsmul_eq_mul, Int.cast_id] using hc
      · exact AddSubgroup.mem_zmultiples_iff.mpr ⟨c,rfl⟩

theorem index_dvd_cofactor_of_mem (w : List ℕ) (fs : List (State w))
    (f : State w) (hf : f ∈ fs) : (index w fs : ℤ) ∣ cofactor w f := by
  induction fs with
  | nil => simp at hf
  | cons g fs ih =>
    rcases List.mem_cons.mp hf with h | h
    · subst f
      exact Int.gcd_dvd_right (index w fs : ℤ) (cofactor w g)
    · exact dvd_trans (Int.gcd_dvd_left (index w fs : ℤ) (cofactor w g)) (ih h)

def residue (w : List ℕ) (fs : List (State w)) :
    State w →+ ZMod (index w fs) :=
  (Int.castAddHom (ZMod (index w fs))).comp (cofactor w)

theorem residue_ker (w : List ℕ) (hd : 0 < cycleDenominator w) (fs : List (State w)) :
    (residue w fs).ker = lattice w fs := by
  ext f
  change ((cofactor w f : ℤ) : ZMod (index w fs)) = 0 ↔ f ∈ lattice w fs
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (mem_lattice_iff w hd fs f).symm

theorem residue_surjective (w : List ℕ) (hd : 0 < cycleDenominator w)
    (fs : List (State w)) : Function.Surjective (residue w fs) := by
  have hcop : Nat.Coprime 3 (index w fs) := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro h
    exact (Nat.prime_three.coprime_iff_not_dvd.mp
      (cycleDenominatorNat_coprime_three w hd))
      (dvd_trans h (index_dvd_denominator w fs))
  cases w with
  | nil => simp [cycleDenominator] at hd
  | cons a w =>
    have hu : IsUnit ((3 : ZMod (index (a::w) fs)) ^ w.length) :=
      ((ZMod.isUnit_iff_coprime 3 _).mpr hcop).pow _
    intro z
    obtain ⟨y,hy⟩ := (IsUnit.isUnit_iff_mulLeft_bijective.mp hu).2 z
    obtain ⟨t,ht⟩ := ZMod.intCast_surjective y
    refine ⟨Pi.single 0 t,?_⟩
    change ((cofactor (a::w) (Pi.single 0 t) : ℤ) : ZMod (index (a::w) fs)) = z
    rw [cofactor_single_zero]
    push_cast
    rwa [ht]

abbrev Cokernel (w : List ℕ) (fs : List (State w)) :=
  State w ⧸ lattice w fs

noncomputable def cokernelEquiv (w : List ℕ) (hd : 0 < cycleDenominator w)
    (fs : List (State w)) : Cokernel w fs ≃+ ZMod (index w fs) :=
  (QuotientAddGroup.quotientAddEquivOfEq (residue_ker w hd fs).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (residue w fs)
      (residue_surjective w hd fs))

theorem cokernelEquiv_mk (w : List ℕ) (hd : 0 < cycleDenominator w)
    (fs : List (State w)) (f : State w) :
    cokernelEquiv w hd fs (QuotientAddGroup.mk' (lattice w fs) f) = residue w fs f := rfl

theorem cokernel_card (w : List ℕ) (hd : 0 < cycleDenominator w) (fs : List (State w)) :
    Nat.card (Cokernel w fs) = index w fs :=
  (Nat.card_congr (cokernelEquiv w hd fs).toEquiv).trans (Nat.card_zmod _)

theorem constant_index (w : List ℕ) :
    index w [1] = Nat.gcd (cycleDenominatorNat w) (wordNumerator w) := by
  simp [index, cofactor_one]

theorem constant_index_mul_den (w : List ℕ) (hd : 0 < cycleDenominator w) :
    (cycleRoot w).den * index w [1] = cycleDenominatorNat w := by
  rw [constant_index, cycleRoot_den w hd]
  exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

theorem constant_index_eq_quotient (w : List ℕ) (hd : 0 < cycleDenominator w) :
    index w [1] = cycleDenominatorNat w / (cycleRoot w).den := by
  rw [← constant_index_mul_den w hd]
  symm
  exact Nat.mul_div_right _ (Rat.den_pos _)

theorem lattice_append_eq_of_mem (w : List ℕ) (fs gs : List (State w))
    (hfs : ∀ f ∈ fs, f ∈ lattice w gs) :
    lattice w (fs ++ gs) = lattice w gs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have ht : ∀ g ∈ fs, g ∈ lattice w gs := by
      intro g hg
      exact hfs g (by simp [hg])
    change (lattice w (fs++gs) ⊔ AddSubgroup.zmultiples f) = lattice w gs
    rw [ih ht]
    apply sup_eq_left.mpr
    intro z hz
    obtain ⟨c,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    exact (lattice w gs).zsmul_mem (hfs f (by simp)) c

theorem integer_polynomial_residual {I : Type*} [Fintype I] [DecidableEq I]
    (T : Matrix I I ℤ) (P : ℤ[X]) :
    ∃ (v : I → ℤ) (c : ℤ),
      (T-3).mulVec v + c • (1 : I → ℤ) = (aeval T P).mulVec 1 := by
  obtain ⟨Q,hQ⟩ := PolynomialForcing.exists_integer_quotient P
  have hp : P = (X-C 3)*Q + C (P.eval 3) := (sub_eq_iff_eq_add).mp hQ
  have he := congrArg (fun p : ℤ[X] => (aeval T p).mulVec (1 : I → ℤ)) hp
  refine ⟨(aeval T Q).mulVec 1,P.eval 3,?_⟩
  simpa [map_add, map_mul, map_sub, aeval_X, aeval_C, map_ofNat,
    Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.intCast_mulVec] using he.symm

noncomputable def polynomialColumn (w : List ℕ) (P : ℤ[X]) : State w :=
  (aeval (CyclePolynomialGram.cycleShift w) P).mulVec 1

theorem polynomialColumn_mem (w : List ℕ) (P : ℤ[X]) :
    polynomialColumn w P ∈ lattice w [1] := by
  obtain ⟨v,c,hv⟩ := integer_polynomial_residual (CyclePolynomialGram.cycleShift w) P
  have he : (CyclePolynomialGram.cycleShift w - 3).mulVec v =
      recurrence w v := CycleForcingMinors.integerRecurrence_mulVec w v
  rw [he] at hv
  change polynomialColumn w P ∈
    (recurrence w).range ⊔ AddSubgroup.zmultiples (1 : State w)
  apply AddSubgroup.mem_sup.mpr
  exact ⟨recurrence w v, ⟨v,rfl⟩, c • (1 : State w),
    AddSubgroup.mem_zmultiples_iff.mpr ⟨c,rfl⟩, hv⟩

theorem polynomial_lattice_eq (w : List ℕ) (Ps : List ℤ[X]) :
    lattice w (Ps.map (polynomialColumn w) ++ [1]) = lattice w [1] := by
  apply lattice_append_eq_of_mem
  intro f hf
  obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hf
  exact polynomialColumn_mem w P

theorem polynomial_index_eq (w : List ℕ) (hd : 0 < cycleDenominator w)
    (Ps : List ℤ[X]) :
    index w (Ps.map (polynomialColumn w) ++ [1]) = index w [1] := by
  calc
    _ = Nat.card (Cokernel w (Ps.map (polynomialColumn w) ++ [1])) :=
      (cokernel_card w hd _).symm
    _ = Nat.card (Cokernel w [1]) := by
      unfold Cokernel
      rw [polynomial_lattice_eq]
    _ = _ := cokernel_card w hd _

noncomputable def polynomialCokernelEquiv (w : List ℕ) (hd : 0 < cycleDenominator w)
    (Ps : List ℤ[X]) :
    Cokernel w (Ps.map (polynomialColumn w) ++ [1]) ≃+
      ZMod (cycleDenominatorNat w / (cycleRoot w).den) :=
  (QuotientAddGroup.quotientAddEquivOfEq (polynomial_lattice_eq w Ps)).trans
    (by
      rw [← constant_index_eq_quotient w hd]
      exact cokernelEquiv w hd [1])

theorem polynomial_saturation_barrier (w : List ℕ) (hd : 0 < cycleDenominator w)
    (Ps : List ℤ[X]) :
    lattice w (Ps.map (polynomialColumn w) ++ [1]) = lattice w [1] ∧
    Nat.card (Cokernel w (Ps.map (polynomialColumn w) ++ [1])) =
      cycleDenominatorNat w / (cycleRoot w).den ∧
    (cycleRoot w).den * Nat.card (Cokernel w (Ps.map (polynomialColumn w) ++ [1])) =
      cycleDenominatorNat w := by
  refine ⟨polynomial_lattice_eq w Ps, ?_, ?_⟩
  · rw [cokernel_card w hd, polynomial_index_eq w hd, constant_index_eq_quotient w hd]
  · rw [cokernel_card w hd, polynomial_index_eq w hd, constant_index_mul_den w hd]

theorem exact_new_direction_example :
    let w : List ℕ := [1,3,1,3]
    let e : State w := Pi.single 0 1
    0 < cycleDenominator w ∧ cycleRoot w = 5/7 ∧ (cycleRoot w).den = 7 ∧
      index w [1] = 25 ∧ index w [e,1] = 1 := by
  dsimp only
  norm_num [index, cofactor_one, cofactor_single_zero,
    cycleRoot, cycleDenominator, cycleDenominatorNat, wordNumerator]

#print axioms mem_lattice_iff
#print axioms cokernelEquiv
#print axioms constant_index_eq_quotient
#print axioms polynomial_saturation_barrier
#print axioms exact_new_direction_example

end CollatzConjecture.FiniteForcingCokernel
