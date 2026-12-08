import Collatz.Community.Ledger.CycleForcingDefs

namespace CollatzConjecture.CycleForcing

theorem cofactor_cons (a : ℕ) (w : List ℕ) (f : Fin (a :: w).length → ℤ) :
    cofactor (a :: w) f = (3 : ℤ) ^ w.length * f 0 +
      (2 : ℤ) ^ a * cofactor w (fun i => f i.succ) := by
  change (∑ i : Fin (w.length + 1),
      (3 : ℤ) ^ (w.length + 1 - 1 - i.val) *
        (2 : ℤ) ^ ((a :: w).take i.val).sum * f i) =
    (3 : ℤ) ^ w.length * f 0 + (2 : ℤ) ^ a *
      ∑ i : Fin w.length, (3 : ℤ) ^ (w.length - 1 - i.val) *
        (2 : ℤ) ^ (w.take i.val).sum * f i.succ
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel, Nat.sub_zero,
    List.take_zero, List.sum_nil, pow_zero, mul_one]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he : w.length - (i.val + 1) = w.length - 1 - i.val := by omega
  simp only [List.take_succ_cons, List.sum_cons, pow_add, he]
  ring

/-- All prescribed signed integer edges, including both endpoints. -/
def HasPath : (w : List ℕ) → (Fin w.length → ℤ) → ℤ → ℤ → Prop
  | [], _, x, z => x = z
  | a :: w, f, x, z => ∃ y : ℤ, (2 : ℤ) ^ a * y = 3 * x + f 0 ∧
      HasPath w (fun i => f i.succ) y z

/-- A single endpoint equation forces every intermediate state to be integral. -/
theorem hasPath_iff_formula (w : List ℕ) (f : Fin w.length → ℤ) (x z : ℤ) :
    HasPath w f x z ↔
      (2 : ℤ) ^ w.sum * z = (3 : ℤ) ^ w.length * x + cofactor w f := by
  induction w generalizing x z with
  | nil => simp [HasPath, cofactor, eq_comm]
  | cons a w ih =>
    rw [HasPath, cofactor_cons]
    constructor
    · rintro ⟨y, he, hp⟩
      have hf := (ih (fun i => f i.succ) y z).mp hp
      simp only [List.sum_cons, List.length_cons]
      calc
        (2 : ℤ) ^ (a + w.sum) * z = (2 : ℤ) ^ a * ((2 : ℤ) ^ w.sum * z) := by
          rw [pow_add]; ring
        _ = (2 : ℤ) ^ a * ((3 : ℤ) ^ w.length * y + cofactor w (fun i => f i.succ)) := by rw [hf]
        _ = (3 : ℤ) ^ w.length * ((2 : ℤ) ^ a * y) +
            (2 : ℤ) ^ a * cofactor w (fun i => f i.succ) := by ring
        _ = _ := by rw [he, pow_succ]; ring
    · intro h
      simp only [List.sum_cons, List.length_cons] at h
      have hd : (2 : ℤ) ^ a ∣ (3 : ℤ) ^ w.length * (3 * x + f 0) := by
        refine ⟨(2 : ℤ) ^ w.sum * z - cofactor w (fun i => f i.succ), ?_⟩
        rw [pow_add, pow_succ] at h
        linear_combination -h
      have hc : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
      obtain ⟨y, hy⟩ := (hc.pow (m := a) (n := w.length)).dvd_of_dvd_mul_left hd
      have he : (2 : ℤ) ^ a * y = 3 * x + f 0 := hy.symm
      refine ⟨y, he, (ih (fun i => f i.succ) y z).mpr ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero a (by norm_num : (2 : ℤ) ≠ 0))
      rw [pow_add, pow_succ] at h
      linear_combination h - (3 : ℤ) ^ w.length * he

theorem hasPath_iff_trace (w : List ℕ) (f : Fin w.length → ℤ) (x z : ℤ) :
    HasPath w f x z ↔ ∃ v : Fin (w.length + 1) → ℤ,
      v 0 = x ∧ v (Fin.last w.length) = z ∧
      ∀ i : Fin w.length, (2 : ℤ) ^ w[i.val] * v i.succ =
        3 * v i.castSucc + f i := by
  induction w generalizing x z with
  | nil =>
    constructor
    · intro h
      exact ⟨fun _ => x, rfl, h, fun i => Fin.elim0 i⟩
    · rintro ⟨v, h0, hz, _⟩
      exact h0.symm.trans hz
  | cons a w ih =>
    constructor
    · rintro ⟨y, he, hp⟩
      obtain ⟨v, h0, hl, hv⟩ := (ih (fun i => f i.succ) y z).mp hp
      refine ⟨Fin.cons x v, by simp, ?_, ?_⟩
      · simpa using hl
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [h0] using he
        · simpa using hv j
    · rintro ⟨v, h0, hl, hv⟩
      refine ⟨v (0 : Fin (w.length + 1)).succ, ?_, ?_⟩
      · simpa [h0] using hv 0
      · apply (ih (fun i => f i.succ) _ z).mpr
        refine ⟨Fin.tail v, rfl, ?_, ?_⟩
        · simpa [Fin.tail] using hl
        · intro j
          simpa [Fin.tail] using hv j.succ

theorem snoc_rotate {n : ℕ} (x : Fin (n + 1) → ℤ) (i : Fin (n + 1)) :
    (Fin.snoc x (x 0) : Fin (n + 2) → ℤ) i.succ = x ((finRotate (n + 1)) i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [finRotate_last]
    change (Fin.snoc x (x 0) : Fin (n + 2) → ℤ) (Fin.last (n + 1)) = x 0
    simp
  · have hr : (finRotate (n + 1)) j.castSucc = j.succ := finRotate_of_lt j.isLt
    rw [hr]
    change (Fin.snoc x (x 0) : Fin (n + 2) → ℤ) j.succ.castSucc = x j.succ
    simp only [Fin.snoc_castSucc]

theorem exists_recurrence_iff_closedPath (w : List ℕ) (f : Fin w.length → ℤ) :
    (∃ x : Fin w.length → ℤ, recurrence w x = f) ↔ ∃ z : ℤ, HasPath w f z z := by
  cases w with
  | nil =>
    constructor
    · intro _; exact ⟨0, rfl⟩
    · intro _
      refine ⟨fun i => Fin.elim0 i, ?_⟩
      funext i
      exact Fin.elim0 i
  | cons a w =>
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x 0, (hasPath_iff_trace (a :: w) f _ _).mpr
        ⟨Fin.snoc x (x 0), by simp, by simp, ?_⟩⟩
      intro i
      have he := congrFun hx i
      change (2 : ℤ) ^ (a :: w)[i.val] * x ((finRotate (w.length + 1)) i) - 3 * x i = f i at he
      rw [snoc_rotate]
      simp only [Fin.snoc_castSucc]
      linarith
    · rintro ⟨z, hp⟩
      obtain ⟨v, h0, hl, hv⟩ := (hasPath_iff_trace (a :: w) f z z).mp hp
      let x : Fin (a :: w).length → ℤ := Fin.init v
      have hclosed : v (Fin.last (a :: w).length) = v 0 := hl.trans h0.symm
      have hxv : Fin.snoc x (x 0) = v := by
        change Fin.snoc (Fin.init v) (v 0) = v
        rw [← hclosed, Fin.snoc_init_self]
      refine ⟨x, ?_⟩
      funext i
      have he := hv i
      rw [← hxv] at he
      simp only [snoc_rotate, Fin.snoc_castSucc] at he
      change (2 : ℤ) ^ (a :: w)[i.val] * x ((finRotate (w.length + 1)) i) - 3 * x i = f i
      linarith

/-- Exact integer solvability, including signed forcing and arbitrary exponents. -/
theorem solvable_iff_divides (w : List ℕ) (f : Fin w.length → ℤ) :
    (∃ x : Fin w.length → ℤ, recurrence w x = f) ↔
      cycleDenominator w ∣ cofactor w f := by
  rw [exists_recurrence_iff_closedPath]
  simp only [hasPath_iff_formula]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    unfold cycleDenominator
    linear_combination -hz
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    unfold cycleDenominator at hz
    linear_combination -hz

theorem cofactor_one (w : List ℕ) :
    cofactor w (1 : Fin w.length → ℤ) = (wordNumerator w : ℤ) := by
  induction w with
  | nil => simp [cofactor, wordNumerator]
  | cons a w ih =>
    rw [cofactor_cons]
    change (3 : ℤ) ^ w.length * 1 + (2 : ℤ) ^ a * cofactor w 1 = _
    rw [ih]
    simp [wordNumerator]

theorem cofactor_single_zero (a : ℕ) (w : List ℕ) (z : ℤ) :
    cofactor (a :: w) (Pi.single 0 z) = (3 : ℤ) ^ w.length * z := by
  rw [cofactor_cons]
  have hz : (fun i : Fin w.length => (Pi.single (0 : Fin (a :: w).length) z : Fin (a :: w).length → ℤ) i.succ) = 0 := by
    funext i
    simp
  rw [hz, map_zero]
  simp

/-- The explicit single-congruence obstruction for the actual integer map. -/
def residue (w : List ℕ) : (Fin w.length → ℤ) →+ ZMod (cycleDenominatorNat w) :=
  (Int.castAddHom (ZMod (cycleDenominatorNat w))).comp (cofactor w)

theorem residue_ker (w : List ℕ) (hd : 0 < cycleDenominator w) :
    (residue w).ker = (recurrence w).range := by
  ext f
  change ((cofactor w f : ℤ) : ZMod (cycleDenominatorNat w)) = 0 ↔
    ∃ x, recurrence w x = f
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, cycleDenominatorNat_cast w hd]
  exact (solvable_iff_divides w f).symm

theorem residue_surjective (w : List ℕ) (hd : 0 < cycleDenominator w) :
    Function.Surjective (residue w) := by
  cases w with
  | nil => simp [cycleDenominator] at hd
  | cons a w =>
    have hu : IsUnit ((3 : ZMod (cycleDenominatorNat (a :: w))) ^ w.length) :=
      ((ZMod.isUnit_iff_coprime 3 _).mpr
        (cycleDenominatorNat_coprime_three (a :: w) hd)).pow _
    intro z
    obtain ⟨y, hy⟩ := (IsUnit.isUnit_iff_mulLeft_bijective.mp hu).2 z
    obtain ⟨t, ht⟩ := ZMod.intCast_surjective y
    refine ⟨Pi.single 0 t, ?_⟩
    change ((cofactor (a :: w) (Pi.single 0 t) : ℤ) :
      ZMod (cycleDenominatorNat (a :: w))) = z
    rw [cofactor_single_zero]
    push_cast
    rwa [ht]

/-- The actual cycle cokernel is cyclic of exactly the shape denominator order. -/
noncomputable def cokernelEquiv (w : List ℕ) (hd : 0 < cycleDenominator w) :
    Cokernel w ≃+ ZMod (cycleDenominatorNat w) :=
  (QuotientAddGroup.quotientAddEquivOfEq (residue_ker w hd).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (residue w) (residue_surjective w hd))

theorem cokernelEquiv_mk (w : List ℕ) (hd : 0 < cycleDenominator w)
    (f : Fin w.length → ℤ) :
    cokernelEquiv w hd (QuotientAddGroup.mk' (recurrence w).range f) = residue w f := by
  rfl

theorem cokernel_card (w : List ℕ) (hd : 0 < cycleDenominator w) :
    Nat.card (Cokernel w) = cycleDenominatorNat w := by
  exact (Nat.card_congr (cokernelEquiv w hd).toEquiv).trans (Nat.card_zmod _)

/-- The constant forcing has exactly the reduced rational cycle denominator order. -/
theorem canonicalClass_order (w : List ℕ) (hd : 0 < cycleDenominator w) :
    addOrderOf (canonicalClass w) = (cycleRoot w).den := by
  have hD : cycleDenominatorNat w ≠ 0 := by
    have hc := cycleDenominatorNat_cast w hd
    omega
  have he : cokernelEquiv w hd (canonicalClass w) =
      (wordNumerator w : ZMod (cycleDenominatorNat w)) := by
    rw [canonicalClass, cokernelEquiv_mk]
    change ((cofactor w 1 : ℤ) : ZMod (cycleDenominatorNat w)) = _
    rw [cofactor_one]
    norm_cast
  calc
    addOrderOf (canonicalClass w) =
        addOrderOf (cokernelEquiv w hd (canonicalClass w)) :=
      ((cokernelEquiv w hd).addOrderOf_eq (canonicalClass w)).symm
    _ = _ := by rw [he, ZMod.addOrderOf_coe _ hD, cycleRoot_den w hd]

theorem gcd_dvd_iff_congruence (D N F : ℤ) :
    (Int.gcd D N : ℤ) ∣ F ↔ ∃ c : ℤ, D ∣ F - c * N := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨Int.gcdB D N * q, Int.gcdA D N * q, ?_⟩
    rw [hq, Int.gcd_eq_gcd_ab]
    ring
  · rintro ⟨c, hc⟩
    have hD : (Int.gcd D N : ℤ) ∣ D := Int.gcd_dvd_left D N
    have hN : (Int.gcd D N : ℤ) ∣ N := Int.gcd_dvd_right D N
    have hsum := dvd_add (dvd_trans hD hc) (dvd_mul_of_dvd_right hN c)
    simpa using hsum

/-- All forcing directions in the original phase lattice, not only polynomials. -/
theorem forcing_subgroup_iff (w : List ℕ) (hd : 0 < cycleDenominator w)
    (f : Fin w.length → ℤ) :
    (∃ (c : ℤ) (x : Fin w.length → ℤ),
      recurrence w x + c • (1 : Fin w.length → ℤ) = f) ↔
    (Nat.gcd (cycleDenominatorNat w) (wordNumerator w) : ℤ) ∣ cofactor w f := by
  have hg : Int.gcd (cycleDenominator w) (wordNumerator w : ℤ) =
      Nat.gcd (cycleDenominatorNat w) (wordNumerator w) := by
    rw [← cycleDenominatorNat_cast w hd]
    simp
  have hcof (c : ℤ) : cofactor w (f - c • (1 : Fin w.length → ℤ)) =
      cofactor w f - c * (wordNumerator w : ℤ) := by
    rw [map_sub, map_zsmul, cofactor_one]
    simp only [zsmul_eq_mul, Int.cast_id]
  rw [← hg, gcd_dvd_iff_congruence]
  constructor
  · rintro ⟨c, x, hx⟩
    refine ⟨c, ?_⟩
    have he : recurrence w x = f - c • (1 : Fin w.length → ℤ) :=
      eq_sub_iff_add_eq.mpr hx
    have hv := (solvable_iff_divides w _).mp ⟨x, he⟩
    rwa [hcof] at hv
  · rintro ⟨c, hc⟩
    have hv : cycleDenominator w ∣ cofactor w (f - c • (1 : Fin w.length → ℤ)) := by
      rwa [hcof]
    obtain ⟨x, hx⟩ := (solvable_iff_divides w _).mpr hv
    exact ⟨c, x, eq_sub_iff_add_eq.mp hx⟩

theorem complete_forcing_classification (w : List ℕ) (hd : 0 < cycleDenominator w) :
    (∀ f : Fin w.length → ℤ,
      (∃ x : Fin w.length → ℤ, recurrence w x = f) ↔
        cycleDenominator w ∣ cofactor w f) ∧
    Nonempty (Cokernel w ≃+ ZMod (cycleDenominatorNat w)) ∧
    addOrderOf (canonicalClass w) = (cycleRoot w).den ∧
    (∀ f : Fin w.length → ℤ,
      (∃ (c : ℤ) (x : Fin w.length → ℤ),
        recurrence w x + c • (1 : Fin w.length → ℤ) = f) ↔
      (Nat.gcd (cycleDenominatorNat w) (wordNumerator w) : ℤ) ∣ cofactor w f) :=
  ⟨solvable_iff_divides w, ⟨cokernelEquiv w hd⟩,
    canonicalClass_order w hd, forcing_subgroup_iff w hd⟩

#print axioms cofactor_cons
#print axioms hasPath_iff_formula
#print axioms hasPath_iff_trace
#print axioms snoc_rotate
#print axioms exists_recurrence_iff_closedPath
#print axioms solvable_iff_divides
#print axioms cofactor_one
#print axioms cofactor_single_zero
#print axioms residue_ker
#print axioms residue_surjective
#print axioms cokernelEquiv_mk
#print axioms cokernel_card
#print axioms canonicalClass_order
#print axioms gcd_dvd_iff_congruence
#print axioms forcing_subgroup_iff
#print axioms complete_forcing_classification
#print axioms cokernelEquiv

end CollatzConjecture.CycleForcing
