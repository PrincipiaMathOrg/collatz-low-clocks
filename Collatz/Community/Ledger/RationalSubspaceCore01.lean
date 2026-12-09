/-
Copyright (c) 2026 Ralf Stephan. All rights reserved. Original author: Ralf Stephan.
Apache 2.0; full license retained in RationalSubspaceLibrary01.
https://github.com/rwst/Subspace-Theorems, commit 2fc7bea12d398fbc8ea758ecb8516efe8e3ef33d.
Ported proof dependency for the exact Principia rational Subspace Theorem input.
Unused declarations are omitted based on the final theorem's kernel dependencies.
All retained statements and mathematical proof bodies remain the upstream ones.
-/
module
public import Collatz.Community.Ledger.RationalSubspaceLibrary07

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

/- Upstream proof source: ArithmeticHeights.Nonarchimedean; private names suffixed STV37. -/
section SubspaceVendoredSource37

public section

namespace exteriorPower

open Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}

variable {p q : ℕ}

variable {K : Type*} [Field K]

section Nonarchimedean

variable {v : AbsoluteValue K ℝ}

variable {p q r : ℕ}

end Nonarchimedean

end exteriorPower

namespace NumberField.FinitePlace

open exteriorPower

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι] {p q r : ℕ}

end NumberField.FinitePlace

end

end SubspaceVendoredSource37

/- Upstream proof source: ArithmeticHeights.RowEntryHeight; private names suffixed STV38. -/
section SubspaceVendoredSource38

public section

open Finset Matrix Module NumberField Real

namespace Function

theorem hasFiniteMulSupport_prod {α β M : Type*} [CommMonoid M] (s : Finset β) (f : β → α → M)
    (h : ∀ b ∈ s, (f b).HasFiniteMulSupport) :
    (fun a ↦ ∏ b ∈ s, f b a).HasFiniteMulSupport := by
  classical
  induction s using Finset.induction with
  | empty => simp [Function.HasFiniteMulSupport]
  | insert b s hb ih =>
      have h1 := (h b (Finset.mem_insert_self b s)).mul
        (ih fun c hc ↦ h c (Finset.mem_insert_of_mem hc))
      simp only [Finset.prod_insert hb]
      exact h1

end Function

namespace exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}

theorem iSup_plucker_le_prod {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (X : Fin k → (ι → K)) :
    (⨆ s : Set.powersetCard ι k, v (plucker k X s)) ≤ ∏ i, ⨆ j, v (X i j) := by
  have hnn : ∀ i, (0 : ℝ) ≤ ⨆ j, v (X i j) := fun i ↦ Real.iSup_nonneg fun j ↦ v.nonneg _
  refine Real.iSup_le (fun s ↦ ?_) (Finset.prod_nonneg fun i _ ↦ hnn i)
  rw [plucker_apply, Matrix.det_apply']
  refine (hv.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ fun σ _ ↦ ?_)
  rw [map_mul]
  have h1 : v ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
  rw [h1, one_mul, map_prod]
  calc ∏ i, v (Matrix.of (fun i j ↦ X i (Set.powersetCard.ofFinEmbEquiv.symm s j)) (σ i) i)
      ≤ ∏ i, ⨆ j, v (X (σ i) j) :=
        Finset.prod_le_prod₀ (fun i _ ↦ v.nonneg _) fun i _ ↦ Finite.le_ciSup_of_le _ le_rfl
    _ = ∏ i, ⨆ j, v (X i j) := Equiv.prod_comp σ fun i ↦ ⨆ j, v (X i j)

end exteriorPower

namespace Matrix

open exteriorPower

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

omit [NumberField K] in

theorem sum_sq_plucker_row_le_prod (v : InfinitePlace K) (A : Matrix (Fin m) ι K) :
    ∑ s : Set.powersetCard ι m, v (plucker m A.row s) ^ 2 ≤ ∏ i, ∑ j, v (A i j) ^ 2 := by
  have h := Matrix.sum_sq_norm_plucker_row_le_prod (A.map v.embedding)
  simpa only [Matrix.plucker_row_map, Matrix.map_apply, InfinitePlace.norm_embedding_eq] using h

omit [NumberField K] in

theorem row_ne_zero_of_plucker_row_ne_zero {A : Matrix (Fin m) ι K}
    (h0 : plucker m A.row ≠ 0) (i : Fin m) : A i ≠ 0 := by
  intro hi
  apply h0
  funext s
  rw [Pi.zero_apply, Matrix.plucker_row_eq_det_submatrix]
  refine Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ ?_
  rw [Matrix.submatrix_apply]
  exact congrFun hi _

theorem arakelovMulHeight_plucker_row_le_prod (A : Matrix (Fin m) ι K) :
    NumberField.arakelovMulHeight (plucker m A.row)
      ≤ ∏ i, NumberField.arakelovMulHeight (A i) := by
  classical
  rcases eq_or_ne (plucker m A.row) 0 with h0 | h0
  · rw [h0, NumberField.arakelovMulHeight_zero]
    exact Finset.one_le_prod₀ fun _ _ ↦ NumberField.one_le_arakelovMulHeight _
  have hrow : ∀ i, A i ≠ 0 := row_ne_zero_of_plucker_row_ne_zero h0
  have hfinp : (fun v : FinitePlace K ↦
      ⨆ s : Set.powersetCard ι m, v (plucker m A.row s)).HasFiniteMulSupport :=
    Height.hasFiniteMulSupport_iSup_nonarchAbsVal_STPort h0
  have hfini : ∀ i, (fun v : FinitePlace K ↦ ⨆ j, v (A i j)).HasFiniteMulSupport :=
    fun i ↦ Height.hasFiniteMulSupport_iSup_nonarchAbsVal_STPort (hrow i)
  have hexp : (∏ i, NumberField.arakelovMulHeight (A i))
      = (∏ i, ∏ v : InfinitePlace K, (∑ j, v (A i j) ^ 2) ^ (v.mult / 2 : ℝ))
        * ∏ i, ∏ᶠ v : FinitePlace K, ⨆ j, v (A i j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ NumberField.arakelovMulHeight_eq (hrow i)
  rw [NumberField.arakelovMulHeight_eq h0, hexp]
  refine mul_le_mul ?_ ?_ ?_ ?_
  · rw [Finset.prod_comm]
    refine Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ ?_
    rw [Real.finsetProd_rpow _ _ (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity) _]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun s _ ↦ by positivity)
      (sum_sq_plucker_row_le_prod v A) (by positivity)
  · rw [← finprod_prod_comm Finset.univ (fun (v : FinitePlace K) i ↦ ⨆ j, v (A i j))
      fun i _ ↦ hfini i]
    refine finprod_le_finprod₀ hfinp (fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
      (Function.hasFiniteMulSupport_prod _ _ fun i _ ↦ hfini i) fun v ↦ ?_
    exact iSup_plucker_le_prod (NumberField.FinitePlace.add_le v) A.row
  · exact _root_.finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  · positivity

theorem arakelovMulHeight_span_range_row_le_prod {A : Matrix (Fin m) ι K}
    (hA : LinearIndependent K A.row) :
    (Submodule.span K (Set.range A.row)).arakelovMulHeight
      ≤ ∏ i, NumberField.arakelovMulHeight (A i) := by
  rw [Matrix.arakelovMulHeight_span_range_row hA]
  refine le_trans (le_of_eq ?_) (arakelovMulHeight_plucker_row_le_prod A)
  exact congrArg _ (_root_.funext fun s ↦ (Matrix.plucker_row_eq_det_submatrix A s).symm)

omit [Fintype ι] [LinearOrder ι] in

theorem mulHeight_row_le [Finite ι] (A : Matrix (Fin m) ι K) (i : Fin m) :
    Height.mulHeight (A i) ≤ Matrix.mulHeight A := by
  rw [Matrix.mulHeight]
  exact Height.mulHeight_comp_le (fun j ↦ (i, j)) fun q : Fin m × ι ↦ A q.1 q.2

omit [LinearOrder ι] in

theorem arakelovMulHeight_row_le [Nonempty ι] (A : Matrix (Fin m) ι K) (i : Fin m) :
    NumberField.arakelovMulHeight (A i)
      ≤ (Fintype.card ι : ℝ) ^ ((Height.totalWeight K : ℝ) / 2) * Matrix.mulHeight A :=
  (NumberField.arakelovMulHeight_le_mulHeight (A i)).trans
    (mul_le_mul_of_nonneg_left (mulHeight_row_le A i) (by positivity))

theorem arakelovMulHeight_span_range_row_le_pow [Nonempty ι] (A : Matrix (Fin m) ι K) :
    (Submodule.span K (Set.range A.row)).arakelovMulHeight
      ≤ ((Fintype.card ι : ℝ) ^ ((Height.totalWeight K : ℝ) / 2) * Matrix.mulHeight A) ^ A.rank
    := by
  obtain ⟨R, f, hR, hind, hspan⟩ := Matrix.exists_submatrix_row_linearIndependent A
  rw [← hspan, hR]
  refine (arakelovMulHeight_span_range_row_le_prod hind).trans ?_
  calc ∏ i : Fin R, NumberField.arakelovMulHeight ((A.submatrix f id) i)
      ≤ ∏ _i : Fin R, (Fintype.card ι : ℝ) ^ ((Height.totalWeight K : ℝ) / 2)
          * Matrix.mulHeight A :=
        Finset.prod_le_prod₀ (fun i _ ↦ (NumberField.arakelovMulHeight_pos _).le)
          fun i _ ↦ arakelovMulHeight_row_le A (f i)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Matrix

namespace Submodule

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]

end Submodule

end

end SubspaceVendoredSource38

/- Upstream proof source: ArithmeticHeights.BombieriVaalerEntries; private names suffixed STV39. -/
section SubspaceVendoredSource39

public section

open Finset Matrix Module NumberField Real

namespace Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {m : ℕ}

theorem finrank_ker_mulVecLin {μ : Type*} (A : Matrix μ ι K) :
    finrank K (LinearMap.ker A.mulVecLin) = Fintype.card ι - A.rank := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, ← Matrix.rank] at h
  omega

end Matrix

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

theorem arakelovMulHeight_span_range_row_rpow_le [Nonempty ι] (A : Matrix (Fin m) ι K) :
    (Submodule.span K (Set.range A.row)).arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹
      ≤ (Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹) ^ A.rank := by
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hH : (0 : ℝ) < A.mulHeight := Matrix.mulHeight_pos A
  set X : ℝ := (Fintype.card ι : ℝ) ^ ((Height.totalWeight K : ℝ) / 2) * A.mulHeight with hXdef
  have hX0 : 0 < X := by rw [hXdef]; positivity
  have hXrpow : X ^ (finrank ℚ K : ℝ)⁻¹
      = Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹ := by
    rw [hXdef, Real.mul_rpow (by positivity) hH.le, ← Real.rpow_mul hcard.le,
      totalWeight_eq_finrank, Real.sqrt_eq_rpow]
    congr 2
    have : ((finrank ℚ K : ℝ)) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    field_simp
  have hpow : (X ^ A.rank) ^ (finrank ℚ K : ℝ)⁻¹ = (X ^ (finrank ℚ K : ℝ)⁻¹) ^ A.rank := by
    rw [← Real.rpow_natCast X A.rank, ← Real.rpow_natCast (X ^ (finrank ℚ K : ℝ)⁻¹) A.rank,
      ← Real.rpow_mul hX0.le, ← Real.rpow_mul hX0.le, mul_comm]
  calc (Submodule.span K (Set.range A.row)).arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹
      ≤ (X ^ A.rank) ^ (finrank ℚ K : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Submodule.arakelovMulHeight_pos _).le
          (Matrix.arakelovMulHeight_span_range_row_le_pow A) (by positivity)
    _ = _ := by rw [hpow, hXrpow]

open scoped Classical in

theorem exists_basis_ker_prod_absMulHeight_le_entries [Nonempty ι] (A : Matrix (Fin m) ι K)
    {k : ℕ} (hk : finrank K (LinearMap.ker A.mulVecLin) = k) :
    ∃ b : Basis (Fin k) K ↥(LinearMap.ker A.mulVecLin),
      (∀ l j, IsIntegral ℤ ((b l : ι → K) j)) ∧
      (∏ l, absMulHeight fun j ↦ (b l : ι → K) j) ≤
        |(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K))
          * (Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹) ^ A.rank := by
  obtain ⟨b, hint, hle⟩ := exists_basis_ker_prod_absMulHeight_le A hk
  refine ⟨b, hint, hle.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (arakelovMulHeight_span_range_row_rpow_le A)
    (Real.rpow_nonneg (abs_nonneg _) _)

open scoped Classical in

theorem exists_ne_zero_mem_ker_absMulHeight_le (A : Matrix (Fin m) ι K)
    (hm : A.rank < Fintype.card ι) :
    ∃ x : ι → K, x ≠ 0 ∧ A.mulVec x = 0 ∧ (∀ j, IsIntegral ℤ (x j)) ∧
      absMulHeight x ≤
        |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹
          * (Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹) ^
              ((A.rank : ℝ) / (Fintype.card ι - A.rank)) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (Nat.zero_le A.rank |>.trans_lt hm)
  set k : ℕ := Fintype.card ι - A.rank with hkdef
  have hk : finrank K (LinearMap.ker A.mulVecLin) = k := Matrix.finrank_ker_mulVecLin A
  have hk0 : 0 < k := by omega
  have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk0.ne'
  obtain ⟨b, hint, hle⟩ := exists_basis_ker_prod_absMulHeight_le_entries A hk
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.1 hk0
  obtain ⟨l₀, hl₀⟩ := Finite.exists_min fun l : Fin k ↦ absMulHeight fun j ↦ (b l : ι → K) j
  set C : ℝ := Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹ with hCdef
  have hC0 : 0 < C := by
    rw [hCdef]
    have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hH : (0 : ℝ) < A.mulHeight := Matrix.mulHeight_pos A
    positivity
  set H : ℝ := absMulHeight fun j ↦ (b l₀ : ι → K) j with hHdef
  have hH1 : 1 ≤ H := one_le_absMulHeight _
  have hpow : H ^ k ≤ |(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K)) * C ^ A.rank
      := by
    refine le_trans ?_ hle
    calc H ^ k = ∏ _l : Fin k, H := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ l, absMulHeight fun j ↦ (b l : ι → K) j :=
          Finset.prod_le_prod₀ (fun l _ ↦ by positivity) fun l _ ↦ hl₀ l
  have hfinal : H ≤ |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹
      * C ^ ((A.rank : ℝ) / (Fintype.card ι - A.rank)) := by
    have hstep := Real.rpow_le_rpow (by positivity) hpow
      (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by linarith) hk0.ne'] at hstep
    refine hstep.trans (le_of_eq ?_)
    have hD : (|(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K))) ^ ((k : ℝ)⁻¹)
        = |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹ := by
      rw [← Real.rpow_mul (abs_nonneg _)]
      congr 1
      field_simp
    have hCk : (C ^ A.rank) ^ ((k : ℝ)⁻¹)
        = C ^ ((A.rank : ℝ) / (Fintype.card ι - A.rank)) := by
      rw [← Real.rpow_natCast C A.rank, ← Real.rpow_mul hC0.le]
      congr 1
      rw [hkdef, Nat.cast_sub hm.le]
      field_simp
    rw [Real.mul_rpow (by positivity) (by positivity), hD, hCk]
  refine ⟨fun j ↦ (b l₀ : ι → K) j, ?_, ?_, hint l₀, hfinal⟩
  · intro h0
    refine b.ne_zero l₀ ?_
    ext j
    exact congrFun h0 j
  · have hmem := (b l₀).2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem
    exact hmem

end NumberField

end

end SubspaceVendoredSource39

/- Upstream proof source: ArithmeticHeights.RestrictScalars; private names suffixed STV40. -/
section SubspaceVendoredSource40

public section

open Finset Matrix Module NumberField Real exteriorPower

namespace Matrix

section Defs

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {ι : Type*} [Fintype ι] {m r : ℕ}

@[expose] def restrictScalars (e : Basis (Fin r) K F) (A : Matrix (Fin m) ι F) :
    Matrix (Fin m × Fin r) ι K :=
  Matrix.of fun p j ↦ e.repr (A p.1 j) p.2

omit [Fintype ι] in
theorem restrictScalars_apply (e : Basis (Fin r) K F) (A : Matrix (Fin m) ι F)
    (p : Fin m × Fin r) (j : ι) :
    restrictScalars e A p j = e.repr (A p.1 j) p.2 := rfl

@[expose] noncomputable def mulVecRestrict (A : Matrix (Fin m) ι F) :
    (ι → K) →ₗ[K] (Fin m → F) :=
  (LinearMap.restrictScalars K A.mulVecLin).comp ((Algebra.linearMap K F).compLeft ι)

theorem mulVecRestrict_apply (A : Matrix (Fin m) ι F) (x : ι → K) :
    mulVecRestrict A x = A.mulVec fun j ↦ algebraMap K F (x j) := rfl

end Defs

section Rank

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [FiniteDimensional K F]
variable {ι : Type*} [Fintype ι] {m : ℕ}

end Rank

section Conjugate

variable {K F L : Type*} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
variable {ι : Type*} [Fintype ι] {m r : ℕ}

@[expose] def conjugate (σ : Fin r → (F →ₐ[K] L)) (A : Matrix (Fin m) ι F) :
    Matrix (Fin m × Fin r) ι L :=
  Matrix.of fun p j ↦ σ p.2 (A p.1 j)

@[expose] noncomputable def embMatrix (e : Basis (Fin r) K F) (σ : Fin r → (F →ₐ[K] L)) :
    Matrix (Fin r) (Fin r) L :=
  Matrix.of fun u t ↦ σ u (e t)

@[expose] noncomputable def blockEmbMatrix (e : Basis (Fin r) K F) (σ : Fin r → (F →ₐ[K] L))
    (m : ℕ) : Matrix (Fin m × Fin r) (Fin m × Fin r) L :=
  Matrix.of fun p q ↦ if p.1 = q.1 then embMatrix e σ p.2 q.2 else 0

end Conjugate

end Matrix

namespace Submodule

section BaseChange

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {ι : Type*}

end BaseChange

section Height

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}

end Height

end Submodule

namespace Matrix

section Relative

variable {K F L : Type*} [Field K] [Field F] [Field L]
  [NumberField K] [NumberField F] [NumberField L] [Algebra K F] [Algebra K L]
variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m r : ℕ}

end Relative

section Exists

variable {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m r : ℕ}

end Exists

end Matrix

end

end SubspaceVendoredSource40

/- Upstream proof source: ArithmeticHeights.BombieriVaalerRelative; private names suffixed STV41. -/
section SubspaceVendoredSource41

public section

open Finset Matrix Module NumberField Real

namespace Real

end Real

namespace NumberField

variable {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

end NumberField

end

end SubspaceVendoredSource41

/- Upstream proof source: ArithmeticHeights.Polynomial; private names suffixed STV42. -/
section SubspaceVendoredSource42

public section

namespace Finsupp

open Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {α : Type*}

omit [AdmissibleAbsValues K] in

lemma bddAbove_range_apply (x : α →₀ K) (v : AbsoluteValue K ℝ) :
    BddAbove (Set.range fun i : α ↦ v (x i)) := by
  classical
  refine (Set.Finite.subset (Finset.finite_toSet
    (insert 0 (x.support.image fun a ↦ v (x a)))) ?_).bddAbove
  rintro _ ⟨i, rfl⟩
  rcases eq_or_ne (x i) 0 with h | h
  · simp [h]
  · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr h)))

omit [AdmissibleAbsValues K] in

lemma iSup_apply_eq_iSup_support (x : α →₀ K) (v : AbsoluteValue K ℝ) :
    (⨆ i : α, v (x i)) = ⨆ i : x.support, v (x i.val) := by
  refine le_antisymm (Real.iSup_le (fun i ↦ ?_) (Real.iSup_nonneg fun _ ↦ v.nonneg _))
    (Real.iSup_le (fun i ↦ le_ciSup (bddAbove_range_apply x v) i.val)
      (Real.iSup_nonneg fun _ ↦ v.nonneg _))
  rcases eq_or_ne (x i) 0 with h | h
  · simp only [h, map_zero]
    exact Real.iSup_nonneg fun _ ↦ v.nonneg _
  · exact Finite.le_ciSup_of_le (⟨i, Finsupp.mem_support_iff.mpr h⟩ : x.support) le_rfl

theorem mulHeight_coe_eq (x : α →₀ K) : Height.mulHeight ⇑x = x.mulHeight := by
  rcases eq_or_ne x 0 with rfl | hx
  · have : IsEmpty ((0 : α →₀ K).support : Type _) := by
      simp only [Finsupp.support_zero]; infer_instance
    rw [Finsupp.coe_zero, Height.mulHeight_zero, Finsupp.mulHeight]
    exact (Height.mulHeight_eq_one_of_subsingleton _).symm
  have hx' : ⇑x ≠ 0 := fun h ↦ hx (DFunLike.coe_injective h)
  have hxs : (fun i : x.support ↦ x i.val) ≠ 0 := by
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
    exact Function.ne_iff.mpr ⟨⟨i, hi⟩, Finsupp.mem_support_iff.mp hi⟩
  rw [Height.mulHeight_eq hx', Finsupp.mulHeight, Height.mulHeight_eq hxs]
  congr 1
  · congr 2
    ext1 v
    exact iSup_apply_eq_iSup_support x v
  · exact finprod_congr fun v ↦ iSup_apply_eq_iSup_support x v.val

theorem logHeight_coe_eq (x : α →₀ K) : Height.logHeight ⇑x = x.logHeight := rfl

theorem logHeight_eq (x : α →₀ K) : x.logHeight = Real.log x.mulHeight :=
  congrArg Real.log (mulHeight_coe_eq x)

theorem mulHeight_eq_mulHeight_comp {ι : Type*} [Finite ι] (x : α →₀ K) (f : ι → α)
    (hf : Function.Injective f) (hx : ∀ a ∈ x.support, a ∈ Set.range f) :
    x.mulHeight = Height.mulHeight fun i ↦ x (f i) := by
  have hbij : Function.Bijective
      (fun i : Function.support (fun i ↦ x (f i)) ↦
        (⟨f i.val, Finsupp.mem_support_iff.mpr i.prop⟩ : x.support)) := by
    refine ⟨fun i j h ↦ Subtype.ext (hf (congrArg Subtype.val h)), fun ⟨a, ha⟩ ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hx a ha
    exact ⟨⟨i, Finsupp.mem_support_iff.mp ha⟩, rfl⟩
  rw [Height.mulHeight_eq_mulHeight_restrict_support fun i ↦ x (f i), Finsupp.mulHeight,
    ← Height.mulHeight_comp_equiv (Equiv.ofBijective _ hbij)]
  rfl

theorem mulHeight_eq_mulHeight_subtype {s : Finset α} (x : α →₀ K) (hx : x.support ⊆ s) :
    x.mulHeight = Height.mulHeight fun i : s ↦ x i.val :=
  x.mulHeight_eq_mulHeight_comp Subtype.val Subtype.val_injective fun _ ha ↦ ⟨⟨_, hx ha⟩, rfl⟩

@[simp]
theorem mulHeight_zero : (0 : α →₀ K).mulHeight = 1 := by
  rw [← mulHeight_coe_eq, Finsupp.coe_zero, Height.mulHeight_zero]

@[simp]
theorem logHeight_zero : (0 : α →₀ K).logHeight = 0 := by
  rw [logHeight_eq, mulHeight_zero, Real.log_one]

theorem one_le_mulHeight (x : α →₀ K) : 1 ≤ x.mulHeight :=
  Height.one_le_mulHeight _

theorem mulHeight_pos (x : α →₀ K) : 0 < x.mulHeight :=
  Height.mulHeight_pos _

theorem mulHeight_ne_zero (x : α →₀ K) : x.mulHeight ≠ 0 :=
  Height.mulHeight_ne_zero _

theorem mulHeight_smul (x : α →₀ K) {c : K} (hc : c ≠ 0) : (c • x).mulHeight = x.mulHeight := by
  rw [mulHeight_eq_mulHeight_subtype (c • x) (Finsupp.support_smul_eq hc).subset,
    mulHeight_eq_mulHeight_subtype x subset_rfl,
    ← Height.mulHeight_smul_eq_mulHeight (fun i : x.support ↦ x i.val) hc]
  congr 1

@[simp]
theorem mulHeight_neg (x : α →₀ K) : (-x).mulHeight = x.mulHeight := by
  rw [← neg_one_smul K x, mulHeight_smul x (neg_ne_zero.mpr one_ne_zero)]

@[simp]
theorem logHeight_neg (x : α →₀ K) : (-x).logHeight = x.logHeight := by
  rw [logHeight_eq, logHeight_eq, mulHeight_neg]

@[simp]
theorem mulHeight_single (a : α) (b : K) : (Finsupp.single a b).mulHeight = 1 := by
  rw [mulHeight_eq_mulHeight_comp _ (fun _ : Fin 1 ↦ a) (fun i j _ ↦ Subsingleton.elim i j)
    fun _ ha ↦ ⟨0, (Finset.mem_singleton.mp (Finsupp.support_single_subset ha)).symm⟩]
  exact Height.mulHeight_eq_one_of_subsingleton _

@[simp]
theorem logHeight_single (a : α) (b : K) : (Finsupp.single a b).logHeight = 0 := by
  rw [logHeight_eq, mulHeight_single, Real.log_one]

end Finsupp

namespace Polynomial

open Height

section General

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

@[expose] noncomputable def mulHeight (p : K[X]) : ℝ := Finsupp.mulHeight p.coeff

@[expose] noncomputable def logHeight (p : K[X]) : ℝ := Real.log p.mulHeight

theorem logHeight_eq_log_mulHeight (p : K[X]) : p.logHeight = Real.log p.mulHeight := rfl

theorem mulHeight_eq_mulHeight_coeff (p : K[X]) :
    p.mulHeight = Height.mulHeight fun i : Fin (p.natDegree + 1) ↦ p.coeff i.val :=
  Finsupp.mulHeight_eq_mulHeight_comp _ Fin.val Fin.val_injective fun n hn ↦
    ⟨⟨n, Nat.lt_succ_of_le (le_natDegree_of_mem_supp n hn)⟩, rfl⟩

theorem one_le_mulHeight (p : K[X]) : 1 ≤ p.mulHeight := Finsupp.one_le_mulHeight _

theorem mulHeight_pos (p : K[X]) : 0 < p.mulHeight := Finsupp.mulHeight_pos _

theorem mulHeight_ne_zero (p : K[X]) : p.mulHeight ≠ 0 := Finsupp.mulHeight_ne_zero _

@[simp]
theorem mulHeight_zero : (0 : K[X]).mulHeight = 1 := Finsupp.mulHeight_zero

@[simp]
theorem logHeight_zero : (0 : K[X]).logHeight = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_zero, Real.log_one]

@[simp]
theorem mulHeight_monomial (n : ℕ) (a : K) : (monomial n a).mulHeight = 1 := by
  have hcov : ∀ m ∈ (monomial n a : K[X]).coeff.support, m ∈ Set.range fun _ : Fin 1 ↦ n :=
    fun m hm ↦ ⟨0, (Finset.mem_singleton.mp (support_monomial_subset n a hm)).symm⟩
  rw [Polynomial.mulHeight,
    Finsupp.mulHeight_eq_mulHeight_comp _ _ (fun i j _ ↦ Subsingleton.elim i j) hcov]
  exact Height.mulHeight_eq_one_of_subsingleton _

@[simp]
theorem logHeight_monomial (n : ℕ) (a : K) : (monomial n a).logHeight = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_monomial, Real.log_one]

@[simp]
theorem mulHeight_C (a : K) : (C a).mulHeight = 1 := by
  rw [← monomial_zero_left, mulHeight_monomial]

@[simp]
theorem logHeight_C (a : K) : (C a).logHeight = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_C, Real.log_one]

@[simp]
theorem mulHeight_one : (1 : K[X]).mulHeight = 1 := by rw [← C_1, mulHeight_C]

@[simp]
theorem mulHeight_X_pow (n : ℕ) : ((X : K[X]) ^ n).mulHeight = 1 := by
  rw [X_pow_eq_monomial, mulHeight_monomial]

@[simp]
theorem mulHeight_X : (X : K[X]).mulHeight = 1 := by
  rw [← monomial_one_one_eq_X, mulHeight_monomial]

theorem mulHeight_smul (p : K[X]) {c : K} (hc : c ≠ 0) : (c • p).mulHeight = p.mulHeight := by
  rw [Polynomial.mulHeight, Polynomial.mulHeight,
    show (c • p).coeff = c • p.coeff from Finsupp.ext fun n ↦ by simp,
    Finsupp.mulHeight_smul _ hc]

@[simp]
theorem mulHeight_neg (p : K[X]) : (-p).mulHeight = p.mulHeight := by
  rw [← neg_one_smul K p, mulHeight_smul p (neg_ne_zero.mpr one_ne_zero)]

@[simp]
theorem logHeight_neg (p : K[X]) : (-p).logHeight = p.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_neg]

@[simp]
theorem mulHeight_mul_X_pow (p : K[X]) (n : ℕ) : (p * X ^ n).mulHeight = p.mulHeight := by
  have hinj : Function.Injective fun i : p.support ↦ i.val + n :=
    fun i j h ↦ Subtype.ext (Nat.add_right_cancel h)
  have hcov : ∀ m ∈ (p * X ^ n).coeff.support, m ∈ Set.range fun i : p.support ↦ i.val + n := by
    intro m hm
    have hm' : (p * X ^ n).coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
    rw [coeff_mul_X_pow'] at hm'
    split_ifs at hm' with h
    · exact ⟨⟨m - n, mem_support_iff.mpr hm'⟩, show m - n + n = m by omega⟩
    · exact absurd rfl hm'
  have hfun : (fun i : p.support ↦ (p * X ^ n).coeff (i.val + n))
      = fun i : p.support ↦ p.coeff i.val := by
    funext i
    exact coeff_mul_X_pow p n i.val
  rw [Polynomial.mulHeight, Finsupp.mulHeight_eq_mulHeight_comp _ _ hinj hcov, hfun,
    Polynomial.mulHeight,
    Finsupp.mulHeight_eq_mulHeight_subtype p.coeff (Finset.Subset.refl p.support)]

@[simp]
theorem logHeight_mul_X_pow (p : K[X]) (n : ℕ) : (p * X ^ n).logHeight = p.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_mul_X_pow]

end General

section NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

end NumberField

end Polynomial

namespace MvPolynomial

open Height

section General

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {σ : Type*}

@[expose] noncomputable def mulHeight (p : MvPolynomial σ K) : ℝ := Finsupp.mulHeight p.coeff

@[expose] noncomputable def logHeight (p : MvPolynomial σ K) : ℝ := Real.log p.mulHeight

theorem logHeight_eq_log_mulHeight (p : MvPolynomial σ K) :
    p.logHeight = Real.log p.mulHeight := rfl

theorem one_le_mulHeight (p : MvPolynomial σ K) : 1 ≤ p.mulHeight := Finsupp.one_le_mulHeight _

theorem mulHeight_pos (p : MvPolynomial σ K) : 0 < p.mulHeight := Finsupp.mulHeight_pos _

theorem mulHeight_ne_zero (p : MvPolynomial σ K) : p.mulHeight ≠ 0 := Finsupp.mulHeight_ne_zero _

theorem logHeight_nonneg (p : MvPolynomial σ K) : 0 ≤ p.logHeight :=
  Real.log_nonneg p.one_le_mulHeight

@[simp]
theorem mulHeight_zero : (0 : MvPolynomial σ K).mulHeight = 1 := Finsupp.mulHeight_zero

@[simp]
theorem logHeight_zero : (0 : MvPolynomial σ K).logHeight = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_zero, Real.log_one]

@[simp]
theorem mulHeight_monomial (m : σ →₀ ℕ) (a : K) : (monomial m a).mulHeight = 1 := by
  have hcov : ∀ s ∈ (monomial m a : MvPolynomial σ K).coeff.support,
      s ∈ Set.range fun _ : Fin 1 ↦ m :=
    fun s hs ↦ ⟨0, (Finset.mem_singleton.mp (support_monomial_subset hs)).symm⟩
  rw [MvPolynomial.mulHeight,
    Finsupp.mulHeight_eq_mulHeight_comp _ _ (fun i j _ ↦ Subsingleton.elim i j) hcov]
  exact Height.mulHeight_eq_one_of_subsingleton _

@[simp]
theorem logHeight_monomial (m : σ →₀ ℕ) (a : K) : (monomial m a).logHeight = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_monomial, Real.log_one]

@[simp]
theorem mulHeight_C (a : K) : (C a : MvPolynomial σ K).mulHeight = 1 := by
  rw [← monomial_zero', mulHeight_monomial]

@[simp]
theorem logHeight_C (a : K) : (C a : MvPolynomial σ K).logHeight = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_C, Real.log_one]

@[simp]
theorem mulHeight_one : (1 : MvPolynomial σ K).mulHeight = 1 := by rw [← C_1, mulHeight_C]

theorem mulHeight_smul (p : MvPolynomial σ K) {c : K} (hc : c ≠ 0) :
    (c • p).mulHeight = p.mulHeight := by
  rw [MvPolynomial.mulHeight, MvPolynomial.mulHeight,
    show (c • p).coeff = c • p.coeff from Finsupp.ext fun n ↦ by simp,
    Finsupp.mulHeight_smul _ hc]

@[simp]
theorem mulHeight_neg (p : MvPolynomial σ K) : (-p).mulHeight = p.mulHeight := by
  rw [← neg_one_smul K p, mulHeight_smul p (neg_ne_zero.mpr one_ne_zero)]

@[simp]
theorem logHeight_neg (p : MvPolynomial σ K) : (-p).logHeight = p.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_neg]

end General

section NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable {σ : Type*}

end NumberField

end MvPolynomial

end

end SubspaceVendoredSource42

/- Upstream proof source: DiophantineApproximation.MvHasseDeriv; private names suffixed STV43. -/
section SubspaceVendoredSource43

@[expose] public section

open Nat

noncomputable section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

theorem choose_add_mul_choose (a b c : ℕ) :
    (a + b).choose b * (a + b + c).choose c
      = (b + c).choose b * (a + (b + c)).choose (b + c) := by
  have e1 : (a + b).choose b * a ! * b ! = (a + b)! :=
    Nat.add_choose_mul_factorial_mul_factorial a b
  have e2 : (a + b + c).choose c * (a + b)! * c ! = (a + b + c)! :=
    Nat.add_choose_mul_factorial_mul_factorial (a + b) c
  have e3 : (b + c).choose c * b ! * c ! = (b + c)! :=
    Nat.add_choose_mul_factorial_mul_factorial b c
  have e4 : (a + (b + c)).choose (b + c) * a ! * (b + c)! = (a + (b + c))! :=
    Nat.add_choose_mul_factorial_mul_factorial a (b + c)
  refine Nat.eq_of_mul_eq_mul_right (m := a ! * b ! * c !)
    (Nat.mul_pos (Nat.mul_pos a.factorial_pos b.factorial_pos) c.factorial_pos) ?_
  calc (a + b).choose b * (a + b + c).choose c * (a ! * b ! * c !)
      = ((a + b).choose b * a ! * b !) * ((a + b + c).choose c * c !) := by ring
    _ = (a + b + c).choose c * (a + b)! * c ! := by rw [e1]; ring
    _ = (a + b + c)! := e2
    _ = (a + (b + c))! := by rw [add_assoc]
    _ = (a + (b + c)).choose (b + c) * a ! * (b + c)! := e4.symm
    _ = (a + (b + c)).choose (b + c) * a ! * ((b + c).choose c * b ! * c !) := by rw [e3]
    _ = (b + c).choose c * (a + (b + c)).choose (b + c) * (a ! * b ! * c !) := by ring
    _ = (b + c).choose b * (a + (b + c)).choose (b + c) * (a ! * b ! * c !) := by
        rw [Nat.choose_symm_add]

theorem prod_choose_eq_zero {μ m : σ →₀ ℕ} (h : ¬ μ ≤ m) :
    (μ.prod fun j k ↦ (m j).choose k) = 0 := by
  rw [Finsupp.le_def] at h
  push Not at h
  obtain ⟨j, hj⟩ := h
  exact Finset.prod_eq_zero (i := j) (Finsupp.mem_support_iff.mpr (by omega))
    (Nat.choose_eq_zero_of_lt hj)

def hasseDeriv (μ : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  (basisMonomials σ R).constr R fun m ↦
    monomial (m - μ) ((μ.prod fun j k ↦ (m j).choose k : ℕ) : R)

theorem hasseDeriv_apply (μ : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv μ P = ∑ m ∈ P.support,
      monomial (m - μ) ((μ.prod fun j k ↦ (m j).choose k : ℕ) * P.coeff m) := by
  rw [hasseDeriv, Module.Basis.constr_apply]
  rw [show (basisMonomials σ R).repr P = AddMonoidAlgebra.coeff P from rfl, sum_def]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_monomial, smul_eq_mul, mul_comm]

@[simp]
theorem hasseDeriv_monomial (μ m : σ →₀ ℕ) (a : R) :
    hasseDeriv μ (monomial m a) = monomial (m - μ) ((μ.prod fun j k ↦ (m j).choose k : ℕ) * a) := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [hasseDeriv_apply]
    simp [support_monomial, ha, coeff_monomial]

theorem hasseDeriv_coeff (μ : σ →₀ ℕ) (P : MvPolynomial σ R) (n : σ →₀ ℕ) :
    (hasseDeriv μ P).coeff n
      = ((μ.prod fun j k ↦ (n j + k).choose k : ℕ) : R) * P.coeff (n + μ) := by
  classical
  rw [hasseDeriv_apply, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single (n + μ)]
  · rw [ite_eq_left (add_tsub_cancel_right n μ)]
    have h : (μ.prod fun j k ↦ ((n + μ) j).choose k) = μ.prod fun j k ↦ (n j + k).choose k :=
      Finsupp.prod_congr fun j _ ↦ by rw [Finsupp.add_apply]
    rw [h]
  · intro m _ hne
    by_cases h : m - μ = n
    · rw [ite_eq_left h]
      have hle : ¬ μ ≤ m := fun hle ↦ hne (by rw [← h, tsub_add_cancel_of_le hle])
      rw [prod_choose_eq_zero hle]
      simp
    · rw [ite_eq_right h]
  · intro h
    rw [notMem_support_iff.mp h]
    simp

@[simp]
theorem hasseDeriv_zero : (hasseDeriv 0 : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) = .id := by
  ext P n
  simp [hasseDeriv_coeff]

theorem hasseDeriv_zero_apply (P : MvPolynomial σ R) : hasseDeriv 0 P = P := by
  rw [hasseDeriv_zero]; rfl

theorem prod_choose_comp (μ ν n : σ →₀ ℕ) :
    (μ.prod fun j k ↦ (n j + k).choose k) * (ν.prod fun j k ↦ ((n + μ) j + k).choose k)
      = (μ.prod fun j k ↦ (k + ν j).choose k) * ((μ + ν).prod fun j k ↦ (n j + k).choose k) := by
  classical
  set s : Finset σ := μ.support ∪ ν.support with hs
  have h1 : (μ.prod fun j k ↦ (n j + k).choose k) = ∏ j ∈ s, (n j + μ j).choose (μ j) :=
    Finsupp.prod_of_support_subset _ Finset.subset_union_left _ (by simp)
  have h2 : (ν.prod fun j k ↦ ((n + μ) j + k).choose k)
      = ∏ j ∈ s, (n j + μ j + ν j).choose (ν j) :=
    Finsupp.prod_of_support_subset _ Finset.subset_union_right _ (by simp)
  have h3 : (μ.prod fun j k ↦ (k + ν j).choose k) = ∏ j ∈ s, (μ j + ν j).choose (μ j) :=
    Finsupp.prod_of_support_subset _ Finset.subset_union_left _ (by simp)
  have h4 : ((μ + ν).prod fun j k ↦ (n j + k).choose k)
      = ∏ j ∈ s, (n j + (μ j + ν j)).choose (μ j + ν j) :=
    Finsupp.prod_of_support_subset _
      (Finsupp.support_add.trans (Finset.union_subset_union subset_rfl subset_rfl)) _ (by simp)
  rw [h1, h2, h3, h4, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ choose_add_mul_choose (n j) (μ j) (ν j)

theorem hasseDeriv_comp (μ ν : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv μ (hasseDeriv ν P)
      = (μ.prod fun j k ↦ (k + ν j).choose k) • hasseDeriv (μ + ν) P := by
  ext n
  rw [coeff_smul, hasseDeriv_coeff, hasseDeriv_coeff, hasseDeriv_coeff, nsmul_eq_mul,
    ← add_assoc, ← mul_assoc, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul,
    prod_choose_comp μ ν n]

theorem hasseDeriv_comp_of_disjoint {μ ν : σ →₀ ℕ} (h : Disjoint μ.support ν.support)
    (P : MvPolynomial σ R) :
    hasseDeriv μ (hasseDeriv ν P) = hasseDeriv (μ + ν) P := by
  rw [hasseDeriv_comp]
  have : (μ.prod fun j k ↦ (k + ν j).choose k) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hν : ν j = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h hj)
    simp only [hν, add_zero, Nat.choose_self]
  rw [this, one_smul]

theorem hasseDeriv_single_one (j : σ) (P : MvPolynomial σ R) :
    hasseDeriv (Finsupp.single j 1) P = pderiv j P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
      rw [hasseDeriv_monomial, pderiv_monomial]
      rw [Finsupp.prod_single_index (by simp)]
      rw [Nat.choose_one_right, mul_comm]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

theorem uniqueAlgEquiv_hasseDeriv [Unique σ] (k : ℕ) (P : MvPolynomial σ R) :
    uniqueAlgEquiv R σ (hasseDeriv (Finsupp.single default k) P) =
      Polynomial.hasseDeriv k (uniqueAlgEquiv R σ P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
      rw [hasseDeriv_monomial, uniqueAlgEquiv_monomial, uniqueAlgEquiv_monomial,
        Polynomial.hasseDeriv_monomial, Finsupp.prod_single_index (by simp),
        Finsupp.tsub_apply, Finsupp.single_eq_same]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]

theorem degreeOf_hasseDeriv_le (μ : σ →₀ ℕ) (P : MvPolynomial σ R) (j : σ) :
    (hasseDeriv μ P).degreeOf j ≤ P.degreeOf j - μ j := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  have hne : P.coeff (m + μ) ≠ 0 := by
    intro h
    rw [mem_support_iff, hasseDeriv_coeff, h, mul_zero] at hm
    exact hm rfl
  have := (degreeOf_le_iff).mp (le_refl (P.degreeOf j)) (m + μ) (mem_support_iff.mpr hne)
  rw [Finsupp.add_apply] at this
  omega

end MvPolynomial

end

end

end SubspaceVendoredSource43

/- Upstream proof source: DiophantineApproximation.BoxMonomial; private names suffixed STV44. -/
section SubspaceVendoredSource44

@[expose] public section

open Finsupp

noncomputable section

namespace MvPolynomial

section Monomials

variable {σ : Type*} [Fintype σ] {d : σ → ℕ}

def boxMonomial (d : σ → ℕ) (I : ∀ j, Fin (d j + 1)) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j ↦ (I j : ℕ)

@[simp]
theorem boxMonomial_apply (d : σ → ℕ) (I : ∀ j, Fin (d j + 1)) (j : σ) :
    boxMonomial d I j = (I j : ℕ) := rfl

theorem boxMonomial_injective : Function.Injective (boxMonomial d) := by
  intro I J h
  funext j
  exact Fin.ext (by simpa using congrFun (congrArg (⇑) h) j)

theorem exists_boxMonomial_eq {ν : σ →₀ ℕ} (h : ∀ j, ν j ≤ d j) :
    ∃ I : ∀ j, Fin (d j + 1), boxMonomial d I = ν := by
  refine ⟨fun j ↦ ⟨ν j, Nat.lt_succ_of_le (h j)⟩, ?_⟩
  ext j
  simp

theorem mem_range_boxMonomial_of_mem_support {R : Type*} [CommSemiring R] {P : MvPolynomial σ R}
    (hP : ∀ j, P.degreeOf j ≤ d j) {ν : σ →₀ ℕ} (hν : ν ∈ P.support) :
    ν ∈ Set.range (boxMonomial d) :=
  exists_boxMonomial_eq fun j ↦ le_trans (degreeOf_le_iff.mp le_rfl ν hν) (hP j)

omit [Fintype σ] in

theorem hasseDeriv_eq_zero_of_lt {R : Type*} [CommSemiring R] {P : MvPolynomial σ R} {j : σ}
    {μ : σ →₀ ℕ} (h : P.degreeOf j < μ j) : hasseDeriv μ P = 0 := by
  classical
  rw [hasseDeriv_apply]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hmj : m j < μ j := lt_of_le_of_lt (degreeOf_le_iff.mp le_rfl m hm) h
  rw [prod_choose_eq_zero (fun hle ↦ absurd (hle j) (by omega))]
  simp

end Monomials

section OfBox

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {K : Type*} [Field K] {d : σ → ℕ}

def ofBox (d : σ → ℕ) : ((∀ j, Fin (d j + 1)) → K) →ₗ[K] MvPolynomial σ K :=
  ∑ I : (∀ j, Fin (d j + 1)), (monomial (boxMonomial d I)).comp (LinearMap.proj I)

theorem ofBox_apply (x : (∀ j, Fin (d j + 1)) → K) :
    ofBox d x = ∑ I : (∀ j, Fin (d j + 1)), monomial (boxMonomial d I) (x I) := by
  simp [ofBox, LinearMap.sum_apply]

@[simp]
theorem coeff_ofBox (x : (∀ j, Fin (d j + 1)) → K) (I : ∀ j, Fin (d j + 1)) :
    (ofBox d x).coeff (boxMonomial d I) = x I := by
  classical
  rw [ofBox_apply, MvPolynomial.coeff_sum, Finset.sum_eq_single I ?_ (by simp)]
  · simp [coeff_monomial]
  · intro J _ hJ
    rw [coeff_monomial]
    exact ite_eq_right fun h ↦ absurd (boxMonomial_injective h) hJ

end OfBox

section Row

variable {σ : Type*} [Fintype σ] {R : Type*} [CommSemiring R]

def hasseDerivRow (d : σ → ℕ) (α : σ → R) (μ : σ →₀ ℕ) : (∀ j, Fin (d j + 1)) → R :=
  fun I ↦ ((μ.prod fun j k ↦ (I j : ℕ).choose k : ℕ) : R) * ∏ j, α j ^ ((I j : ℕ) - μ j)

end Row

section Height

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
  {d : σ → ℕ}

theorem mulHeight_eq_mulHeight_coeff_box (P : MvPolynomial σ K) (hP : ∀ j, P.degreeOf j ≤ d j) :
    P.mulHeight = Height.mulHeight fun I : (∀ j, Fin (d j + 1)) ↦ P.coeff (boxMonomial d I) :=
  Finsupp.mulHeight_eq_mulHeight_comp _ (boxMonomial d) boxMonomial_injective
    fun _ ha ↦ mem_range_boxMonomial_of_mem_support hP ha

end Height

section Absolute

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K] [NumberField K] {d : σ → ℕ}

end Absolute

section Acceptance

end Acceptance

end MvPolynomial

end

end

end SubspaceVendoredSource44

/- Upstream proof source: DiophantineApproximation.CountingVolume; private names suffixed STV45. -/
section SubspaceVendoredSource45

@[expose] public section

noncomputable section

open Set
open scoped Pointwise ENNReal Nat

namespace Nat

end Nat

namespace Real

end Real

namespace MeasureTheory

variable {m : ℕ}

def cubeSimplex (m : ℕ) (t : ℝ) : Set (Fin m → ℝ) :=
  (univ.pi fun _ ↦ Icc (0 : ℝ) 1) ∩ {x | ∑ j, x j ≤ t}

def cubeSimplexVolume (m : ℕ) (t : ℝ) : ℝ := (volume (cubeSimplex m t)).toReal

def latticePoints (d : Fin m → ℕ) (t : ℝ) : Finset (Fin m → ℕ) :=
  {i ∈ Fintype.piFinset fun j ↦ Finset.range (d j + 1) | ∑ j, (i j : ℝ) / (d j : ℝ) ≤ t}

@[simp] theorem mem_latticePoints {d : Fin m → ℕ} {t : ℝ} {i : Fin m → ℕ} :
    i ∈ latticePoints d t ↔ (∀ j, i j ≤ d j) ∧ ∑ j, (i j : ℝ) / (d j : ℝ) ≤ t := by
  simp [latticePoints]

def latticeBox (d : Fin m → ℕ) (i : Fin m → ℕ) : Set (Fin m → ℝ) :=
  univ.pi fun j ↦ Ico ((i j : ℝ) / (d j : ℝ)) (((i j : ℝ) + 1) / (d j : ℝ))

def simplexCoordDensity (n : ℕ) : ℝ → ℝ :=
  Set.indicator (Icc (0 : ℝ) 1) fun x ↦ (n : ℝ) * (1 - x) ^ (n - 1)

end MeasureTheory

end

end

end SubspaceVendoredSource45

/- Upstream proof source: DiophantineApproximation.MvHasseDerivTaylor; private names suffixed STV46. -/
section SubspaceVendoredSource46

@[expose] public section

open Nat

noncomputable section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

theorem choose_pascal_aux {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a + b).choose b = (a - 1 + b).choose b + (a + (b - 1)).choose (b - 1) := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show a + 1 + (b + 1) = a + b + 1 + 1 by ring, Nat.choose_succ_succ,
    show a + (b + 1) = a + b + 1 by ring, show a + 1 + b = a + b + 1 by ring]
  exact add_comm _ _

theorem sub_single_apply_of_ne (n : σ →₀ ℕ) {j i : σ} (h : i ≠ j) :
    (n - (Finsupp.single j 1 : σ →₀ ℕ)) i = n i := by
  rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne h, Nat.sub_zero]

theorem add_sub_single_left {n μ : σ →₀ ℕ} {j : σ} (h : n j ≠ 0) :
    n + μ - (Finsupp.single j 1 : σ →₀ ℕ) = n - (Finsupp.single j 1 : σ →₀ ℕ) + μ := by
  ext i
  rcases eq_or_ne i j with rfl | hij
  · simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  · have h1 : (Finsupp.single j 1 : σ →₀ ℕ) i = 0 := Finsupp.single_eq_of_ne hij
    simp only [Finsupp.tsub_apply, Finsupp.add_apply, h1]
    omega

theorem add_sub_single_right {n μ : σ →₀ ℕ} {j : σ} (h : μ j ≠ 0) :
    n + μ - (Finsupp.single j 1 : σ →₀ ℕ) = n + (μ - (Finsupp.single j 1 : σ →₀ ℕ)) := by
  ext i
  rcases eq_or_ne i j with rfl | hij
  · simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  · have h1 : (Finsupp.single j 1 : σ →₀ ℕ) i = 0 := Finsupp.single_eq_of_ne hij
    simp only [Finsupp.tsub_apply, Finsupp.add_apply, h1]
    omega

theorem prod_choose_sub_single_left {μ n : σ →₀ ℕ} {j : σ} (hm : μ j = 0) :
    (μ.prod fun i k ↦ (n i + k).choose k)
      = μ.prod fun i k ↦ ((n - (Finsupp.single j 1 : σ →₀ ℕ)) i + k).choose k :=
  Finsupp.prod_congr fun i hi ↦ by
    have hij : i ≠ j := by
      rintro rfl
      exact (Finsupp.mem_support_iff.mp hi) hm
    rw [sub_single_apply_of_ne n hij]

theorem prod_choose_sub_single_right {μ n : σ →₀ ℕ} {j : σ} (hn : n j = 0) (hμ : μ j ≠ 0) :
    (μ.prod fun i k ↦ (n i + k).choose k)
      = (μ - (Finsupp.single j 1 : σ →₀ ℕ)).prod fun i k ↦ (n i + k).choose k := by
  classical
  have hjs : j ∈ μ.support := Finsupp.mem_support_iff.mpr hμ
  have hsub : (μ - (Finsupp.single j 1 : σ →₀ ℕ)).support ⊆ μ.support := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi ⊢
    rw [Finsupp.tsub_apply] at hi
    omega
  rw [Finsupp.prod_of_support_subset _ hsub _ (by simp),
    show (μ.prod fun i k ↦ (n i + k).choose k)
      = (n j + μ j).choose (μ j) * ∏ i ∈ μ.support.erase j, (n i + μ i).choose (μ i) from
      (Finset.mul_prod_erase _ _ hjs).symm,
    ← Finset.mul_prod_erase _ _ hjs, Finsupp.tsub_apply, Finsupp.single_eq_same, hn]
  congr 1
  · rw [Nat.zero_add, Nat.zero_add, Nat.choose_self, Nat.choose_self]
  · exact Finset.prod_congr rfl fun i hi ↦ by
      rw [sub_single_apply_of_ne μ (Finset.ne_of_mem_erase hi)]

theorem prod_choose_pascal {μ n : σ →₀ ℕ} {j : σ} (hn : n j ≠ 0) (hμ : μ j ≠ 0) :
    (μ.prod fun i k ↦ (n i + k).choose k)
      = (μ.prod fun i k ↦ ((n - (Finsupp.single j 1 : σ →₀ ℕ)) i + k).choose k)
        + ((μ - (Finsupp.single j 1 : σ →₀ ℕ)).prod fun i k ↦ (n i + k).choose k) := by
  classical
  have hjs : j ∈ μ.support := Finsupp.mem_support_iff.mpr hμ
  have hA : (μ.prod fun i k ↦ (n i + k).choose k)
      = (n j + μ j).choose (μ j) * ∏ i ∈ μ.support.erase j, (n i + μ i).choose (μ i) :=
    (Finset.mul_prod_erase _ _ hjs).symm
  have hB : (μ.prod fun i k ↦ ((n - (Finsupp.single j 1 : σ →₀ ℕ)) i + k).choose k)
      = (n j - 1 + μ j).choose (μ j) * ∏ i ∈ μ.support.erase j, (n i + μ i).choose (μ i) := by
    have h0 : (μ.prod fun i k ↦ ((n - (Finsupp.single j 1 : σ →₀ ℕ)) i + k).choose k)
        = ((n - (Finsupp.single j 1 : σ →₀ ℕ)) j + μ j).choose (μ j)
          * ∏ i ∈ μ.support.erase j,
              ((n - (Finsupp.single j 1 : σ →₀ ℕ)) i + μ i).choose (μ i) :=
      (Finset.mul_prod_erase _ _ hjs).symm
    rw [h0, Finsupp.tsub_apply, Finsupp.single_eq_same]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [sub_single_apply_of_ne n (Finset.ne_of_mem_erase hi)]
  have hsub : (μ - (Finsupp.single j 1 : σ →₀ ℕ)).support ⊆ μ.support := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi ⊢
    rw [Finsupp.tsub_apply] at hi
    omega
  have hC : ((μ - (Finsupp.single j 1 : σ →₀ ℕ)).prod fun i k ↦ (n i + k).choose k)
      = (n j + (μ j - 1)).choose (μ j - 1)
        * ∏ i ∈ μ.support.erase j, (n i + μ i).choose (μ i) := by
    rw [Finsupp.prod_of_support_subset _ hsub _ (by simp),
      ← Finset.mul_prod_erase _ _ hjs, Finsupp.tsub_apply, Finsupp.single_eq_same]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [sub_single_apply_of_ne μ (Finset.ne_of_mem_erase hi)]
  rw [hA, hB, hC, ← add_mul, choose_pascal_aux hn hμ]

theorem coeff_add_apply (p q : MvPolynomial σ R) (n : σ →₀ ℕ) :
    (p + q).coeff n = p.coeff n + q.coeff n := by simp

theorem hasseDeriv_mul_X (μ : σ →₀ ℕ) (P : MvPolynomial σ R) (j : σ) :
    hasseDeriv μ (P * X j)
      = hasseDeriv μ P * X j
        + if μ j = 0 then 0 else hasseDeriv (μ - (Finsupp.single j 1 : σ →₀ ℕ)) P := by
  classical
  by_cases hm : μ j = 0
  · rw [ite_eq_left hm, add_zero]
    ext n
    rw [hasseDeriv_coeff, coeff_mul_X', coeff_mul_X']
    by_cases hn : n j = 0
    · have h1 : j ∉ (n + μ).support := by
        simp [Finsupp.mem_support_iff, Finsupp.add_apply, hn, hm]
      rw [ite_eq_right h1, ite_eq_right (by simpa using hn), mul_zero]
    · have h1 : j ∈ (n + μ).support := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply]; omega
      rw [ite_eq_left h1, ite_eq_left (by simpa using hn), hasseDeriv_coeff,
        add_sub_single_left hn, prod_choose_sub_single_left (n := n) hm]
  · rw [ite_eq_right hm]
    ext n
    have h1 : j ∈ (n + μ).support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply]; omega
    rw [coeff_add_apply, hasseDeriv_coeff, coeff_mul_X', coeff_mul_X', ite_eq_left h1]
    by_cases hn : n j = 0
    · rw [ite_eq_right (by simpa using hn), zero_add, hasseDeriv_coeff,
        add_sub_single_right hm, prod_choose_sub_single_right hn hm]
    · rw [ite_eq_left (by simpa using hn), hasseDeriv_coeff, hasseDeriv_coeff,
        prod_choose_pascal hn hm, Nat.cast_add, add_mul]
      congr 1
      · rw [add_sub_single_left hn]
      · rw [add_sub_single_right hm]

theorem coeff_taylor (P : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (aeval (fun j ↦ C (X j) + X j) P : MvPolynomial σ (MvPolynomial σ R)).coeff μ
      = hasseDeriv μ P := by
  classical
  induction P using MvPolynomial.induction_on generalizing μ with
  | C a =>
      rw [aeval_C, show algebraMap R (MvPolynomial σ (MvPolynomial σ R)) a = C (C a) from rfl,
        coeff_C, ← monomial_zero', hasseDeriv_monomial]
      by_cases h : μ = 0
      · subst h; simp
      · rw [ite_eq_right (fun hz ↦ h hz.symm),
          prod_choose_eq_zero (m := 0) (by simpa using h),
          Nat.cast_zero, zero_mul, monomial_zero]
  | add p q hp hq => rw [map_add, coeff_add_apply, hp, hq, map_add]
  | mul_X p j hp =>
      rw [map_mul, aeval_X, mul_add, coeff_add_apply, mul_comm (aeval _ p) (C (X j)),
        coeff_C_mul, coeff_mul_X', hp, hasseDeriv_mul_X, mul_comm (X j) (hasseDeriv μ p)]
      congr 1
      by_cases h : μ j = 0
      · rw [ite_eq_right (by simpa using h), ite_eq_left h]
      · rw [ite_eq_left (Finsupp.mem_support_iff.mpr h), ite_eq_right h, hp]

theorem hasseDeriv_mul [DecidableEq σ] (μ : σ →₀ ℕ) (P Q : MvPolynomial σ R) :
    hasseDeriv μ (P * Q)
      = ∑ x ∈ Finset.antidiagonal μ, hasseDeriv x.1 P * hasseDeriv x.2 Q := by
  classical
  rw [← coeff_taylor, map_mul, coeff_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [coeff_taylor, coeff_taylor]

end MvPolynomial

end

end

end SubspaceVendoredSource46

/- Upstream proof source: DiophantineApproximation.WeightedOrder; private names suffixed STV47. -/
section SubspaceVendoredSource47

@[expose] public section

noncomputable section

open scoped ENNReal

namespace Finsupp

theorem weight_ne_top {σ : Type*} {w : σ → ℝ≥0∞} (hw : ∀ j, w j ≠ ⊤) (μ : σ →₀ ℕ) :
    Finsupp.weight w μ ≠ ⊤ := by
  rw [Finsupp.weight_apply, Finsupp.sum, ← lt_top_iff_ne_top, ENNReal.sum_lt_top]
  exact fun j _ ↦ lt_top_iff_ne_top.mpr
    (by rw [nsmul_eq_mul]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hw j))

end Finsupp

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R] {w : σ → ℝ≥0∞} {μ : σ →₀ ℕ} {P Q : MvPolynomial σ R}

def weightedOrder (w : σ → ℝ≥0∞) (P : MvPolynomial σ R) : ℝ≥0∞ :=
  P.support.inf (Finsupp.weight w)

theorem weightedOrder_le_of_coeff_ne_zero (h : P.coeff μ ≠ 0) :
    weightedOrder w P ≤ Finsupp.weight w μ :=
  Finset.inf_le (mem_support_iff.mpr h)

theorem le_weightedOrder {c : ℝ≥0∞} (h : ∀ μ, P.coeff μ ≠ 0 → c ≤ Finsupp.weight w μ) :
    c ≤ weightedOrder w P :=
  Finset.le_inf fun _ hμ ↦ h _ (mem_support_iff.mp hμ)

theorem exists_coeff_ne_zero_weightedOrder_eq (w : σ → ℝ≥0∞) (hP : P ≠ 0) :
    ∃ μ, P.coeff μ ≠ 0 ∧ weightedOrder w P = Finsupp.weight w μ := by
  obtain ⟨μ, hμ, h⟩ :=
    Finset.exists_mem_eq_inf P.support (support_nonempty.mpr hP) (Finsupp.weight w)
  exact ⟨μ, mem_support_iff.mp hμ, h⟩

@[simp]
theorem weightedOrder_zero : weightedOrder w (0 : MvPolynomial σ R) = ⊤ := by
  rw [weightedOrder, support_zero, Finset.inf_empty]

theorem weightedOrder_monomial {a : R} (ha : a ≠ 0) :
    weightedOrder w (monomial μ a) = Finsupp.weight w μ := by
  classical
  rw [weightedOrder, support_monomial, ite_eq_right ha, Finset.inf_singleton]

@[simp]
theorem weightedOrder_one [Nontrivial R] : weightedOrder w (1 : MvPolynomial σ R) = 0 := by
  have h1 : (1 : MvPolynomial σ R) = monomial 0 1 := by rw [monomial_zero', C_1]
  rw [h1, weightedOrder_monomial (one_ne_zero (α := R)), map_zero]

theorem le_weightedOrder_add (w : σ → ℝ≥0∞) (P Q : MvPolynomial σ R) :
    min (weightedOrder w P) (weightedOrder w Q) ≤ weightedOrder w (P + Q) := by
  refine le_weightedOrder fun μ hμ ↦ ?_
  have hor : P.coeff μ ≠ 0 ∨ Q.coeff μ ≠ 0 := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    exact hμ (by simp [hc.1, hc.2])
  rcases hor with h | h
  · exact le_trans (min_le_left _ _) (weightedOrder_le_of_coeff_ne_zero h)
  · exact le_trans (min_le_right _ _) (weightedOrder_le_of_coeff_ne_zero h)

theorem le_weightedOrder_add_const {c A : ℝ≥0∞}
    (h : ∀ μ, Q.coeff μ ≠ 0 → A ≤ Finsupp.weight w μ + c) : A ≤ weightedOrder w Q + c := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · rw [weightedOrder_zero, top_add]; exact le_top
  · obtain ⟨μ, hμ, hval⟩ := exists_coeff_ne_zero_weightedOrder_eq w hQ
    rw [hval]
    exact h μ hμ

theorem add_le_weightedOrder_mul (w : σ → ℝ≥0∞) (P Q : MvPolynomial σ R) :
    weightedOrder w P + weightedOrder w Q ≤ weightedOrder w (P * Q) := by
  classical
  refine le_weightedOrder fun μ hμ ↦ ?_
  rw [coeff_mul] at hμ
  obtain ⟨⟨a, b⟩, hab, H⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  rw [Finset.mem_antidiagonal] at hab
  calc weightedOrder w P + weightedOrder w Q
      ≤ Finsupp.weight w a + Finsupp.weight w b :=
        add_le_add (weightedOrder_le_of_coeff_ne_zero (left_ne_zero_of_mul H))
          (weightedOrder_le_of_coeff_ne_zero (right_ne_zero_of_mul H))
    _ = Finsupp.weight w μ := by rw [← map_add, hab]

theorem weightedOrder_mul [NoZeroDivisors R] (hw : ∀ j, w j ≠ ⊤) (P Q : MvPolynomial σ R) :
    weightedOrder w (P * Q) = weightedOrder w P + weightedOrder w Q := by
  classical
  rcases eq_or_ne P 0 with rfl | hP
  · rw [zero_mul, weightedOrder_zero, top_add]
  rcases eq_or_ne Q 0 with rfl | hQ
  · rw [mul_zero, weightedOrder_zero, add_top]
  refine le_antisymm ?_ (add_le_weightedOrder_mul w P Q)
  obtain ⟨ν, hν, hmν⟩ := exists_coeff_ne_zero_weightedOrder_eq w hP
  obtain ⟨ρ, hρ, hmρ⟩ := exists_coeff_ne_zero_weightedOrder_eq w hQ
  set m := weightedOrder w P with hm
  set n := weightedOrder w Q with hn
  have hmtop : m ≠ ⊤ := hmν ▸ Finsupp.weight_ne_top hw ν
  have hntop : n ≠ ⊤ := hmρ ▸ Finsupp.weight_ne_top hw ρ
  have hP₀ : weightedHomogeneousComponent w m P ≠ 0 := fun h ↦ hν <| by
    have h2 := coeff_weightedHomogeneousComponent (w := w) m P ν
    rw [h, ite_eq_left hmν.symm] at h2
    simpa using h2.symm
  have hQ₀ : weightedHomogeneousComponent w n Q ≠ 0 := fun h ↦ hρ <| by
    have h2 := coeff_weightedHomogeneousComponent (w := w) n Q ρ
    rw [h, ite_eq_left hmρ.symm] at h2
    simpa using h2.symm
  obtain ⟨μ, hμ⟩ := ne_zero_iff.mp (mul_ne_zero hP₀ hQ₀)
  have hdeg : Finsupp.weight w μ = m + n :=
    IsWeightedHomogeneous.mul (weightedHomogeneousComponent_isWeightedHomogeneous m P)
      (weightedHomogeneousComponent_isWeightedHomogeneous n Q) hμ
  have key : ∀ p : (σ →₀ ℕ) × (σ →₀ ℕ), p.1 + p.2 = μ → P.coeff p.1 ≠ 0 → Q.coeff p.2 ≠ 0 →
      Finsupp.weight w p.1 = m ∧ Finsupp.weight w p.2 = n := by
    intro p hp h1 h2
    have e1 : m ≤ Finsupp.weight w p.1 := weightedOrder_le_of_coeff_ne_zero h1
    have e2 : n ≤ Finsupp.weight w p.2 := weightedOrder_le_of_coeff_ne_zero h2
    have esum : Finsupp.weight w p.1 + Finsupp.weight w p.2 = m + n := by
      rw [← map_add, hp, hdeg]
    exact ⟨(ENNReal.add_left_inj hntop).mp (le_antisymm
        (le_trans (add_le_add le_rfl e2) (le_of_eq esum)) (add_le_add e1 le_rfl)),
      (ENNReal.add_right_inj hmtop).mp (le_antisymm
        (le_trans (add_le_add e1 le_rfl) (le_of_eq esum)) (add_le_add le_rfl e2))⟩
  have hcoeff : (P * Q).coeff μ = (weightedHomogeneousComponent w m P *
      weightedHomogeneousComponent w n Q).coeff μ := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
    by_cases h1 : P.coeff p.1 = 0
    · rw [h1]; simp
    by_cases h2 : Q.coeff p.2 = 0
    · rw [h2]; simp
    obtain ⟨e1, e2⟩ := key p hp h1 h2
    rw [ite_eq_left e1, ite_eq_left e2]
  calc weightedOrder w (P * Q)
      ≤ Finsupp.weight w μ := weightedOrder_le_of_coeff_ne_zero (hcoeff ▸ hμ)
    _ = m + n := hdeg

theorem weightedOrder_const_mul {c : ℝ≥0∞} (hc : c ≠ 0) (w : σ → ℝ≥0∞) (P : MvPolynomial σ R) :
    weightedOrder (fun j ↦ c * w j) P = c * weightedOrder w P := by
  have hweight : ∀ μ : σ →₀ ℕ,
      Finsupp.weight (fun j ↦ c * w j) μ = c * Finsupp.weight w μ := by
    intro μ
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [nsmul_eq_mul, nsmul_eq_mul, mul_left_comm]
  rcases eq_or_ne P 0 with rfl | hP
  · rw [weightedOrder_zero, weightedOrder_zero, ENNReal.mul_top hc]
  obtain ⟨μ, hμ, hval⟩ := exists_coeff_ne_zero_weightedOrder_eq w hP
  refine le_antisymm ?_ (le_weightedOrder fun ν hν ↦ ?_)
  · rw [hval, ← hweight μ]
    exact weightedOrder_le_of_coeff_ne_zero hμ
  · rw [hweight ν]
    gcongr
    exact weightedOrder_le_of_coeff_ne_zero hν

end MvPolynomial

end

end

end SubspaceVendoredSource47

/- Upstream proof source: DiophantineApproximation.PolynomialIndex; private names suffixed STV48. -/
section SubspaceVendoredSource48

@[expose] public section

noncomputable section

open scoped ENNReal

namespace MvPolynomial

variable {σ R : Type*} [CommRing R]

def taylorAt (α : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun j ↦ X j + C (α j)

@[simp]
theorem taylorAt_X (α : σ → R) (j : σ) : taylorAt α (X j) = X j + C (α j) :=
  aeval_X _ _

theorem taylorAt_C (α : σ → R) (a : R) : taylorAt α (C a) = C a :=
  aeval_C _ _

theorem taylorAt_comp (α β : σ → R) : (taylorAt α).comp (taylorAt β) = taylorAt (α + β) := by
  refine MvPolynomial.algHom_ext fun j ↦ ?_
  rw [AlgHom.comp_apply, taylorAt_X, map_add, taylorAt_X, taylorAt_C, taylorAt_X, add_assoc,
    ← C_add]
  rfl

theorem taylorAt_taylorAt (α β : σ → R) (P : MvPolynomial σ R) :
    taylorAt α (taylorAt β P) = taylorAt (α + β) P :=
  AlgHom.congr_fun (taylorAt_comp α β) P

@[simp]
theorem taylorAt_zero (P : MvPolynomial σ R) : taylorAt (0 : σ → R) P = P := by
  have h : taylorAt (0 : σ → R) = AlgHom.id R (MvPolynomial σ R) :=
    MvPolynomial.algHom_ext fun j ↦ by simp
  rw [h, AlgHom.id_apply]

theorem taylorAt_eq_zero_iff {α : σ → R} {P : MvPolynomial σ R} :
    taylorAt α P = 0 ↔ P = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have h2 := congrArg (taylorAt (-α)) h
  rwa [map_zero, taylorAt_taylorAt, neg_add_cancel, taylorAt_zero] at h2

theorem map_eval_aeval (α : σ → R) (P : MvPolynomial σ R) :
    map (eval α) (aeval (fun j ↦ C (X j) + X j) P : MvPolynomial σ (MvPolynomial σ R))
      = taylorAt α P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      rw [aeval_C, show algebraMap R (MvPolynomial σ (MvPolynomial σ R)) a = C (C a) from rfl,
        map_C, eval_C, taylorAt_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp =>
      simp only [map_mul, aeval_X, taylorAt_X, map_add, map_C, eval_X, map_X, hp]
      ring

theorem coeff_taylorAt (α : σ → R) (P : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (taylorAt α P).coeff μ = eval α (hasseDeriv μ P) := by
  rw [← map_eval_aeval, coeff_map, coeff_taylor]

variable (d : σ → ℝ)

def index (d : σ → ℝ) (α : σ → R) (P : MvPolynomial σ R) : ℝ≥0∞ :=
  ⨅ (μ : σ →₀ ℕ) (_ : eval α (hasseDeriv μ P) ≠ 0), ENNReal.ofReal (μ.sum fun j k ↦ k / d j)

theorem index_le {α : σ → R} {P : MvPolynomial σ R} {μ : σ →₀ ℕ}
    (h : eval α (hasseDeriv μ P) ≠ 0) :
    index d α P ≤ ENNReal.ofReal (μ.sum fun j k ↦ k / d j) :=
  iInf_le_of_le μ (iInf_le _ h)

theorem le_index {α : σ → R} {P : MvPolynomial σ R} {c : ℝ≥0∞}
    (h : ∀ μ : σ →₀ ℕ, eval α (hasseDeriv μ P) ≠ 0 →
      c ≤ ENNReal.ofReal (μ.sum fun j k ↦ k / d j)) : c ≤ index d α P :=
  le_iInf fun μ ↦ le_iInf fun hμ ↦ h μ hμ

@[simp]
theorem index_zero (α : σ → R) : index d α (0 : MvPolynomial σ R) = ⊤ := by
  simp [index]

end MvPolynomial

namespace Finsupp

theorem weight_ofReal_inv {σ : Type*} (d : σ → ℝ) (hd : ∀ j, 0 ≤ d j) (μ : σ →₀ ℕ) :
    Finsupp.weight (fun j ↦ ENNReal.ofReal (d j)⁻¹) μ
      = ENNReal.ofReal (μ.sum fun j k ↦ k / d j) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    ENNReal.ofReal_sum_of_nonneg fun j _ ↦ div_nonneg (Nat.cast_nonneg _) (hd j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    div_eq_mul_inv]

end Finsupp

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] (d : σ → ℝ)

theorem index_eq_weightedOrder (hd : ∀ j, 0 ≤ d j) (α : σ → R) (P : MvPolynomial σ R) :
    index d α P = weightedOrder (fun j ↦ ENNReal.ofReal (d j)⁻¹) (taylorAt α P) := by
  refine le_antisymm (le_weightedOrder fun μ hμ ↦ ?_) (le_index d fun μ hμ ↦ ?_)
  · rw [Finsupp.weight_ofReal_inv d hd]
    exact index_le d (by rwa [coeff_taylorAt] at hμ)
  · rw [← Finsupp.weight_ofReal_inv d hd]
    exact weightedOrder_le_of_coeff_ne_zero (by rwa [coeff_taylorAt])

theorem le_index_add (hd : ∀ j, 0 ≤ d j) (α : σ → R) (P Q : MvPolynomial σ R) :
    min (index d α P) (index d α Q) ≤ index d α (P + Q) := by
  rw [index_eq_weightedOrder d hd, index_eq_weightedOrder d hd, index_eq_weightedOrder d hd,
    map_add]
  exact le_weightedOrder_add _ _ _

theorem index_mul [NoZeroDivisors R] (hd : ∀ j, 0 ≤ d j) (α : σ → R) (P Q : MvPolynomial σ R) :
    index d α (P * Q) = index d α P + index d α Q := by
  rw [index_eq_weightedOrder d hd, index_eq_weightedOrder d hd, index_eq_weightedOrder d hd,
    map_mul, weightedOrder_mul fun _ ↦ ENNReal.ofReal_ne_top]

theorem index_le_hasseDeriv_add (hd : ∀ j, 0 ≤ d j) (α : σ → R) (P : MvPolynomial σ R)
    (μ : σ →₀ ℕ) :
    index d α P
      ≤ index d α (hasseDeriv μ P) + ENNReal.ofReal (μ.sum fun j k ↦ k / d j) := by
  rw [index_eq_weightedOrder d hd, index_eq_weightedOrder d hd, ← Finsupp.weight_ofReal_inv d hd]
  refine le_weightedOrder_add_const fun ν hν ↦ ?_
  rw [coeff_taylorAt, hasseDeriv_comp, map_nsmul] at hν
  have hne : eval α (hasseDeriv (ν + μ) P) ≠ 0 := fun h ↦ hν (by rw [h, smul_zero])
  calc weightedOrder (fun j ↦ ENNReal.ofReal (d j)⁻¹) (taylorAt α P)
      ≤ Finsupp.weight (fun j ↦ ENNReal.ofReal (d j)⁻¹) (ν + μ) :=
        weightedOrder_le_of_coeff_ne_zero (by rw [coeff_taylorAt]; exact hne)
    _ = _ := map_add _ _ _

theorem index_const_mul_weights {c : ℝ} (hc : 0 < c) (hd : ∀ j, 0 ≤ d j) (α : σ → R)
    (P : MvPolynomial σ R) :
    index (fun j ↦ c * d j) α P = ENNReal.ofReal c⁻¹ * index d α P := by
  have hcd : ∀ j, 0 ≤ c * d j := fun j ↦ mul_nonneg hc.le (hd j)
  have hw : (fun j ↦ ENNReal.ofReal (c * d j)⁻¹)
      = fun j ↦ ENNReal.ofReal c⁻¹ * ENNReal.ofReal (d j)⁻¹ := by
    funext j
    rw [mul_inv, ENNReal.ofReal_mul (by positivity)]
  rw [index_eq_weightedOrder _ hcd, index_eq_weightedOrder d hd, hw,
    weightedOrder_const_mul (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc)).ne' _ _]

theorem eval_eq_polynomial_eval [Unique σ] (a : R) (P : MvPolynomial σ R) :
    eval (fun _ ↦ a) P = Polynomial.eval a (uniqueAlgEquiv R σ P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

theorem index_of_unique [Unique σ] (a : R) {P : MvPolynomial σ R} (hP : P ≠ 0) :
    index (fun _ ↦ 1) (fun _ ↦ a) P
      = ((uniqueAlgEquiv R σ P).rootMultiplicity a : ℝ≥0∞) := by
  set p : Polynomial R := uniqueAlgEquiv R σ P with hpdef
  have hp0 : p ≠ 0 := fun h ↦ hP ((uniqueAlgEquiv R σ).injective (by rw [← hpdef, h, map_zero]))
  have htp : Polynomial.taylor a p ≠ 0 := fun h ↦ hp0 (Polynomial.taylor_injective a
    (by rw [h, map_zero]))
  set m : ℕ := (Polynomial.taylor a p).natTrailingDegree with hmdef
  have hroot : p.rootMultiplicity a = m := by
    rw [hmdef, Polynomial.taylor_apply, Polynomial.rootMultiplicity_eq_natTrailingDegree]
  have hkey : ∀ k : ℕ, eval (fun _ ↦ a) (hasseDeriv (Finsupp.single default k) P)
      = (Polynomial.taylor a p).coeff k := by
    intro k
    rw [eval_eq_polynomial_eval, uniqueAlgEquiv_hasseDeriv, Polynomial.taylor_coeff, ← hpdef]
  have hweight : ∀ k : ℕ,
      ((Finsupp.single (default : σ) k).sum fun _ e ↦ (e : ℝ) / 1) = (k : ℝ) := by
    intro k
    rw [Finsupp.sum_single_index (by norm_num), div_one]
  rw [hroot]
  refine le_antisymm ?_ (le_index _ fun μ hμ ↦ ?_)
  · have hne : eval (fun _ ↦ a) (hasseDeriv (Finsupp.single (default : σ) m) P) ≠ 0 := by
      rw [hkey m, hmdef]
      exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr htp
    have := index_le (fun _ ↦ (1 : ℝ)) hne
    rwa [hweight m, ENNReal.ofReal_natCast] at this
  · obtain ⟨k, rfl⟩ : ∃ k, μ = Finsupp.single (default : σ) k :=
      ⟨μ default, Finsupp.unique_single μ⟩
    rw [hweight k, ENNReal.ofReal_natCast, Nat.cast_le]
    rw [hkey k] at hμ
    exact Polynomial.natTrailingDegree_le_of_ne_zero hμ

end MvPolynomial

end

end

end SubspaceVendoredSource48

/- Upstream proof source: DiophantineApproximation.IndexConditions; private names suffixed STV49. -/
section SubspaceVendoredSource49

@[expose] public section

noncomputable section

open scoped ENNReal

namespace MvPolynomial

section Conditions

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R]

end Conditions

section Index

variable {σ : Type*} {R : Type*} [CommRing R]

end Index

section Counting

open MeasureTheory

variable {m : ℕ}

end Counting

section Acceptance

end Acceptance

end MvPolynomial

end

end

end SubspaceVendoredSource49

/- Upstream proof source: DiophantineApproximation.MvHasseDerivHeight; private names suffixed STV50. -/
section SubspaceVendoredSource50

@[expose] public section

open Nat

noncomputable section

namespace AbsoluteValue

variable {K : Type*} [Field K]

theorem apply_natCast_le (v : AbsoluteValue K ℝ) (n : ℕ) : v (n : K) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h1 : ((n + 1 : ℕ) : K) = (n : K) + 1 := by push_cast; ring
      have h2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [h1, h2]
      calc v ((n : K) + 1) ≤ v (n : K) + v 1 := v.add_le _ _
        _ ≤ (n : ℝ) + 1 := by rw [v.map_one]; linarith

end AbsoluteValue

namespace MvPolynomial

variable {σ K : Type*} [Field K]

theorem prod_choose_le_two_pow (μ m : σ →₀ ℕ) :
    (μ.prod fun j k ↦ (m j).choose k) ≤ 2 ^ (m.sum fun _ k ↦ k) := by
  classical
  calc (μ.prod fun j k ↦ (m j).choose k) ≤ ∏ j ∈ μ.support, 2 ^ m j :=
        Finset.prod_le_prod fun j _ ↦ Nat.choose_le_two_pow (m j) (μ j)
    _ = 2 ^ ∑ j ∈ μ.support, m j := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ 2 ^ ∑ j ∈ μ.support ∪ m.support, m j :=
        Nat.pow_le_pow_right (by norm_num)
          (Finset.sum_le_sum_of_subset Finset.subset_union_left)
    _ = 2 ^ (m.sum fun _ k ↦ k) := by
        rw [Finsupp.sum]
        congr 1
        exact (Finset.sum_subset Finset.subset_union_right fun j _ hj ↦
          Finsupp.notMem_support_iff.mp hj).symm

theorem sum_le_totalDegree_of_coeff_ne_zero {P : MvPolynomial σ K} {m : σ →₀ ℕ}
    (h : P.coeff m ≠ 0) : (m.sum fun _ k ↦ k) ≤ P.totalDegree :=
  le_totalDegree (mem_support_iff.mpr h)

theorem iSup_coeff_hasseDeriv_le (v : AbsoluteValue K ℝ) (μ : σ →₀ ℕ) (P : MvPolynomial σ K) :
    (⨆ n : σ →₀ ℕ, v ((hasseDeriv μ P).coeff n))
      ≤ 2 ^ P.totalDegree * ⨆ n : σ →₀ ℕ, v (P.coeff n) := by
  have hnn : (0 : ℝ) ≤ ⨆ n : σ →₀ ℕ, v (P.coeff n) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  refine Real.iSup_le (fun n ↦ ?_) (by positivity)
  rw [hasseDeriv_coeff, map_mul]
  rcases eq_or_ne (P.coeff (n + μ)) 0 with h | h
  · rw [h, map_zero, mul_zero]
    positivity
  · have hc : v ((μ.prod fun j k ↦ (n j + k).choose k : ℕ) : K) ≤ 2 ^ P.totalDegree := by
      refine (v.apply_natCast_le _).trans ?_
      have h1 : (μ.prod fun j k ↦ (n j + k).choose k) ≤ 2 ^ ((n + μ).sum fun _ k ↦ k) := by
        refine le_trans (le_of_eq ?_) (prod_choose_le_two_pow μ (n + μ))
        exact Finsupp.prod_congr fun j _ ↦ by rw [Finsupp.add_apply]
      have h2 : ((n + μ).sum fun _ k ↦ k) ≤ P.totalDegree := sum_le_totalDegree_of_coeff_ne_zero h
      calc ((μ.prod fun j k ↦ (n j + k).choose k : ℕ) : ℝ)
          ≤ ((2 ^ ((n + μ).sum fun _ k ↦ k) : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ ((2 ^ P.totalDegree : ℕ) : ℝ) := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) h2
        _ = 2 ^ P.totalDegree := by push_cast; ring
    exact mul_le_mul hc (le_ciSup (Finsupp.bddAbove_range_apply P.coeff v) (n + μ))
      (v.nonneg _) (by positivity)

theorem iSup_coeff_hasseDeriv_le_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (μ : σ →₀ ℕ) (P : MvPolynomial σ K) :
    (⨆ n : σ →₀ ℕ, v ((hasseDeriv μ P).coeff n)) ≤ ⨆ n : σ →₀ ℕ, v (P.coeff n) := by
  have hnn : (0 : ℝ) ≤ ⨆ n : σ →₀ ℕ, v (P.coeff n) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  refine Real.iSup_le (fun n ↦ ?_) hnn
  rw [hasseDeriv_coeff, map_mul]
  have hc : v ((μ.prod fun j k ↦ (n j + k).choose k : ℕ) : K) ≤ 1 :=
    hv.apply_natCast_le_one (by simp) (by simp)
  calc v ((μ.prod fun j k ↦ (n j + k).choose k : ℕ) : K) * v (P.coeff (n + μ))
      ≤ 1 * v (P.coeff (n + μ)) := by gcongr
    _ = v (P.coeff (n + μ)) := one_mul _
    _ ≤ ⨆ n : σ →₀ ℕ, v (P.coeff n) :=
        le_ciSup (Finsupp.bddAbove_range_apply P.coeff v) (n + μ)

end MvPolynomial

end

end

end SubspaceVendoredSource50

/- Upstream proof source: DiophantineApproximation.MonomialHeight; private names suffixed STV51. -/
section SubspaceVendoredSource51

@[expose] public section

open Height Height.AdmissibleAbsValues Real

noncomputable section

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι ι' : Type*} [Finite ι] [Finite ι']

end Height

namespace MvPolynomial

open Height

variable {σ : Type*} [Fintype σ] {F : Type*} [Field F] [Height.AdmissibleAbsValues F]

section Acceptance

end Acceptance

end MvPolynomial

end

end

end SubspaceVendoredSource51

/- Upstream proof source: DiophantineApproximation.AuxiliaryPolynomial; private names suffixed STV52. -/
section SubspaceVendoredSource52

@[expose] public section

open Finset Height MeasureTheory Module MvPolynomial NumberField Real

noncomputable section

namespace Real

end Real

namespace MvPolynomial

end MvPolynomial

namespace NumberField

end NumberField

namespace MvPolynomial

end MvPolynomial

end

end

end SubspaceVendoredSource52

/- Upstream proof source: DiophantineApproximation.HeightTransport; private names suffixed STV53. -/
section SubspaceVendoredSource53

@[expose] public section

open Height AdmissibleAbsValues

namespace Finsupp

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {α γ : Type*}

theorem hasFiniteMulSupport_iSup_apply {x : α →₀ K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := K) ↦ ⨆ i : α, v.val (x i)).HasFiniteMulSupport := by
  classical
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hx
  have hne : Nonempty x.support := ⟨⟨i₀, hi₀⟩⟩
  refine Set.Finite.subset (Set.Finite.biUnion x.support.finite_toSet fun i hi ↦
    AdmissibleAbsValues.hasFiniteMulSupport (Finsupp.mem_support_iff.mp hi)) ?_
  intro v hv
  by_contra hmem
  refine hv ?_
  have h1 : ∀ i : x.support, v.val (x i.val) = 1 := fun i ↦ by
    by_contra hne'
    exact hmem (Set.mem_biUnion (Finset.mem_coe.mpr i.prop) hne')
  change (⨆ i : α, v.val (x i)) = 1
  rw [iSup_apply_eq_iSup_support x v.val]
  simp only [h1, ciSup_const]

theorem mulHeight_le_pow_of_forall_iSup_le {x : α →₀ K} {z : γ →₀ K} {C : ℝ} {p : ℕ}
    (hx : x ≠ 0) (hC : 1 ≤ C)
    (harch : ∀ v ∈ archAbsVal (K := K), (⨆ i : γ, v (z i)) ≤ C * (⨆ i : α, v (x i)) ^ p)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), (⨆ i : γ, v (z i)) ≤ (⨆ i : α, v (x i)) ^ p) :
    z.mulHeight ≤ C ^ totalWeight K * x.mulHeight ^ p := by
  have hCtw : (1 : ℝ) ≤ C ^ totalWeight K := one_le_pow₀ hC
  have hxh : (1 : ℝ) ≤ x.mulHeight ^ p := one_le_pow₀ x.one_le_mulHeight
  rcases eq_or_ne z 0 with rfl | hz
  · rw [Finsupp.mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le hCtw hxh
  have hzc : ⇑z ≠ 0 := fun h ↦ hz (DFunLike.coe_injective h)
  have hxc : ⇑x ≠ 0 := fun h ↦ hx (DFunLike.coe_injective h)
  have hFnn : ∀ v : AbsoluteValue K ℝ, 0 ≤ ⨆ i : α, v (x i) :=
    fun v ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hGnn : ∀ v : AbsoluteValue K ℝ, 0 ≤ ⨆ i : γ, v (z i) :=
    fun v ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _
  rw [← Finsupp.mulHeight_coe_eq z, ← Finsupp.mulHeight_coe_eq x, Height.mulHeight_eq hzc,
    Height.mulHeight_eq hxc]
  have harchprod :
      (archAbsVal.map fun v ↦ ⨆ i : γ, v (z i)).prod
        ≤ C ^ totalWeight K * (archAbsVal.map fun v ↦ ⨆ i : α, v (x i)).prod ^ p := by
    calc (archAbsVal.map fun v ↦ ⨆ i : γ, v (z i)).prod
        ≤ (archAbsVal.map fun v ↦ C * (⨆ i : α, v (x i)) ^ p).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ hGnn v) harch
      _ = (archAbsVal.map fun _ : AbsoluteValue K ℝ ↦ C).prod
            * (archAbsVal.map fun v ↦ (⨆ i : α, v (x i)) ^ p).prod := Multiset.prod_map_mul
      _ = C ^ totalWeight K * (archAbsVal.map fun v ↦ ⨆ i : α, v (x i)).prod ^ p := by
          rw [Multiset.map_const', Multiset.prod_replicate, ← Multiset.prod_map_pow]
          rfl
  have hnonprod :
      (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i : γ, v.val (z i))
        ≤ (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i : α, v.val (x i)) ^ p := by
    have hFp : (fun v : nonarchAbsVal (K := K) ↦ (⨆ i : α, v.val (x i)) ^ p).HasFiniteMulSupport :=
      Set.Finite.subset (hasFiniteMulSupport_iSup_apply hx) fun v hv ↦ by
        simp only [Function.mem_mulSupport] at hv ⊢
        exact fun h ↦ hv (by rw [h, one_pow])
    rw [finprod_pow (hasFiniteMulSupport_iSup_apply hx)]
    exact finprod_le_finprod₀ (hasFiniteMulSupport_iSup_apply hz) (fun v ↦ hGnn v.val)
      hFp fun v ↦ hnon v.val v.prop
  have hXnn : (0 : ℝ) ≤ (archAbsVal.map fun v ↦ ⨆ i : α, v (x i)).prod :=
    Multiset.prod_nonneg fun a ha ↦ by
      obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp ha
      exact hFnn v
  calc (archAbsVal.map fun v ↦ ⨆ i : γ, v (z i)).prod
          * ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i : γ, v.val (z i)
      ≤ (C ^ totalWeight K * (archAbsVal.map fun v ↦ ⨆ i : α, v (x i)).prod ^ p)
          * (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i : α, v.val (x i)) ^ p :=
        mul_le_mul harchprod hnonprod (finprod_nonneg fun v ↦ hGnn v.val)
          (mul_nonneg (by positivity) (pow_nonneg hXnn p))
    _ = C ^ totalWeight K * ((archAbsVal.map fun v ↦ ⨆ i : α, v (x i)).prod
          * ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i : α, v.val (x i)) ^ p := by
        rw [mul_pow, mul_assoc]

end Finsupp

namespace MvPolynomial

open Height AdmissibleAbsValues

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {σ : Type*}

theorem mulHeight_le_pow_of_forall_iSup_le {P Q : MvPolynomial σ K} {C : ℝ} {p : ℕ}
    (hP : P ≠ 0) (hC : 1 ≤ C)
    (harch : ∀ v ∈ archAbsVal (K := K),
      (⨆ ν, v (Q.coeff ν)) ≤ C * (⨆ ν, v (P.coeff ν)) ^ p)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K),
      (⨆ ν, v (Q.coeff ν)) ≤ (⨆ ν, v (P.coeff ν)) ^ p) :
    Q.mulHeight ≤ C ^ totalWeight K * P.mulHeight ^ p :=
  Finsupp.mulHeight_le_pow_of_forall_iSup_le
    (fun h ↦ hP (by ext ν; exact congrFun (congrArg DFunLike.coe h) ν)) hC harch hnon

end MvPolynomial

end

end SubspaceVendoredSource53

/- Upstream proof source: DiophantineApproximation.MvPolynomialEvalBound; private names suffixed STV54. -/
section SubspaceVendoredSource54

@[expose] public section

open Finset

namespace MvPolynomial

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K]

theorem card_support_le {d : σ → ℕ} {P : MvPolynomial σ K} (hP : ∀ j, P.degreeOf j ≤ d j) :
    #P.support ≤ ∏ j, (d j + 1) := by
  classical
  have hsub : P.support ⊆ Finset.image (boxMonomial d) Finset.univ := fun ν hν ↦ by
    obtain ⟨I, rfl⟩ := mem_range_boxMonomial_of_mem_support hP hν
    exact Finset.mem_image_of_mem _ (Finset.mem_univ I)
  calc #P.support ≤ #(Finset.image (boxMonomial d) (Finset.univ : Finset (∀ j, Fin (d j + 1)))) :=
        Finset.card_le_card hsub
    _ ≤ #(Finset.univ : Finset (∀ j, Fin (d j + 1))) := Finset.card_image_le
    _ = ∏ j, (d j + 1) := by simp [Fintype.card_pi]

theorem iSup_coeff_boxMonomial (v : AbsoluteValue K ℝ) {d : σ → ℕ} {P : MvPolynomial σ K}
    (hP : ∀ j, P.degreeOf j ≤ d j) :
    (⨆ I : (∀ j, Fin (d j + 1)), v (P.coeff (boxMonomial d I))) = ⨆ ν, v (P.coeff ν) := by
  refine le_antisymm (Real.iSup_le (fun I ↦ le_ciSup (Finsupp.bddAbove_range_apply P.coeff v) _)
    (Real.iSup_nonneg fun _ ↦ v.nonneg _)) ?_
  refine Real.iSup_le (fun ν ↦ ?_) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
  rcases eq_or_ne (P.coeff ν) 0 with h | h
  · rw [h, AbsoluteValue.map_zero]
    exact Real.iSup_nonneg fun _ ↦ v.nonneg _
  · obtain ⟨I, rfl⟩ := mem_range_boxMonomial_of_mem_support hP (mem_support_iff.mpr h)
    exact le_ciSup (Set.Finite.bddAbove (Set.finite_range
      fun I : (∀ j, Fin (d j + 1)) ↦ v (P.coeff (boxMonomial d I)))) I

section Taylor

variable {F : Type*} [Field F]

end Taylor

end MvPolynomial

end

end SubspaceVendoredSource54

/- Upstream proof source: DiophantineApproximation.DisjointVariables; private names suffixed STV55. -/
section SubspaceVendoredSource55

@[expose] public section

noncomputable section

namespace Finsupp

open Height

variable {K : Type*} [Field K] {α β γ : Type*}

theorem restrict_ne_zero {x : α →₀ K} (hx : x ≠ 0) : (fun i : x.support ↦ x i.val) ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
  exact Function.ne_iff.mpr ⟨⟨i, hi⟩, Finsupp.mem_support_iff.mp hi⟩

variable [AdmissibleAbsValues K]

theorem mulHeight_eq_mulHeight_mul_mulHeight {x : α →₀ K} {y : β →₀ K} {z : γ →₀ K}
    {e : α × β → γ} (he : Function.Injective e) (hmul : ∀ p : α × β, z (e p) = x p.1 * y p.2)
    (hzero : ∀ c, c ∉ Set.range e → z c = 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    z.mulHeight = x.mulHeight * y.mulHeight := by
  have hinj : Function.Injective fun p : x.support × y.support ↦ e (p.1.val, p.2.val) := by
    intro p q h
    have h' := he h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h')) (Subtype.ext (congrArg Prod.snd h'))
  have hcov : ∀ c ∈ z.support,
      c ∈ Set.range fun p : x.support × y.support ↦ e (p.1.val, p.2.val) := by
    intro c hc
    have hc' : z c ≠ 0 := Finsupp.mem_support_iff.mp hc
    obtain ⟨p, rfl⟩ : c ∈ Set.range e := by
      by_contra h
      exact hc' (hzero c h)
    rw [hmul p] at hc'
    exact ⟨⟨⟨p.1, mem_support_iff.mpr (left_ne_zero_of_mul hc')⟩,
      ⟨p.2, mem_support_iff.mpr (right_ne_zero_of_mul hc')⟩⟩, rfl⟩
  have h1 : z.mulHeight
      = Height.mulHeight fun p : x.support × y.support ↦ z (e (p.1.val, p.2.val)) :=
    mulHeight_eq_mulHeight_comp z _ hinj hcov
  have h2 : (fun p : x.support × y.support ↦ z (e (p.1.val, p.2.val)))
      = fun p : x.support × y.support ↦ x p.1.val * y p.2.val :=
    _root_.funext fun p ↦ hmul _
  have h3 : Height.mulHeight (fun p : x.support × y.support ↦ x p.1.val * y p.2.val)
      = Height.mulHeight (fun i : x.support ↦ x i.val)
        * Height.mulHeight (fun i : y.support ↦ y i.val) :=
    Height.mulHeight_fun_mul_eq (restrict_ne_zero hx) (restrict_ne_zero hy)
  rw [h1, h2, h3, ← mulHeight_eq_mulHeight_subtype x (Finset.Subset.refl _),
    ← mulHeight_eq_mulHeight_subtype y (Finset.Subset.refl _)]

end Finsupp

namespace Finsupp

variable {M : Type*} [AddCommMonoid M] {α β : Type*}

theorem mapDomain_inl_apply_inr (m : α →₀ M) (b : β) :
    Finsupp.mapDomain (Sum.inl : α → α ⊕ β) m (Sum.inr b) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨a, ha⟩; simp at ha)

theorem mapDomain_inr_apply_inl (n : β →₀ M) (a : α) :
    Finsupp.mapDomain (Sum.inr : β → α ⊕ β) n (Sum.inl a) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨b, hb⟩; simp at hb)

theorem sumElim_eq_mapDomain_add (m : α →₀ M) (n : β →₀ M) :
    Finsupp.sumElim m n
      = Finsupp.mapDomain (Sum.inl : α → α ⊕ β) m + Finsupp.mapDomain (Sum.inr : β → α ⊕ β) n := by
  ext c
  cases c with
  | inl a =>
      rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        mapDomain_inr_apply_inl, add_zero]
      rfl
  | inr b =>
      rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
        mapDomain_inl_apply_inr, zero_add]
      rfl

theorem sumElim_inj {m m' : α →₀ M} {n n' : β →₀ M}
    (h : Finsupp.sumElim m n = Finsupp.sumElim m' n') : m = m' ∧ n = n' :=
  ⟨by ext a; exact congrArg (fun t : α ⊕ β →₀ M ↦ t (Sum.inl a)) h,
    by ext b; exact congrArg (fun t : α ⊕ β →₀ M ↦ t (Sum.inr b)) h⟩

theorem sumElim_injective :
    Function.Injective fun p : (α →₀ M) × (β →₀ M) ↦ Finsupp.sumElim p.1 p.2 :=
  fun _ _ h ↦ Prod.ext (sumElim_inj h).1 (sumElim_inj h).2

theorem sumElim_surjective :
    Function.Surjective fun p : (α →₀ M) × (β →₀ M) ↦ Finsupp.sumElim p.1 p.2 := by
  intro k
  refine ⟨⟨k.comapDomain Sum.inl Sum.inl_injective.injOn,
    k.comapDomain Sum.inr Sum.inr_injective.injOn⟩, ?_⟩
  ext c
  cases c <;> simp

end Finsupp

namespace MvPolynomial

open Height

variable {σ τ υ : Type*}

section Coeff

variable {R : Type*} [CommSemiring R]

theorem coeff_sumElim_rename_mul_rename (f : MvPolynomial σ R) (g : MvPolynomial τ R)
    (m : σ →₀ ℕ) (n : τ →₀ ℕ) :
    (rename Sum.inl f * rename Sum.inr g).coeff (Finsupp.sumElim m n) = f.coeff m * g.coeff n := by
  classical
  have hsum : Finsupp.mapDomain (Sum.inl : σ → σ ⊕ τ) m
      + Finsupp.mapDomain (Sum.inr : τ → σ ⊕ τ) n = Finsupp.sumElim m n :=
    (Finsupp.sumElim_eq_mapDomain_add m n).symm
  have key : ∀ p ∈ Finset.antidiagonal (Finsupp.sumElim m n),
      p ≠ (Finsupp.mapDomain (Sum.inl : σ → σ ⊕ τ) m,
        Finsupp.mapDomain (Sum.inr : τ → σ ⊕ τ) n) →
      (rename Sum.inl f).coeff p.1 * (rename Sum.inr g).coeff p.2 = 0 := by
    intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    by_contra hc
    obtain ⟨u, hu, -⟩ := coeff_rename_ne_zero (Sum.inl : σ → σ ⊕ τ) f p.1 (left_ne_zero_of_mul hc)
    obtain ⟨w, hw, -⟩ := coeff_rename_ne_zero (Sum.inr : τ → σ ⊕ τ) g p.2 (right_ne_zero_of_mul hc)
    rw [← hu, ← hw, ← Finsupp.sumElim_eq_mapDomain_add] at hp
    obtain ⟨rfl, rfl⟩ := Finsupp.sumElim_inj hp
    exact hne (Prod.ext hu.symm hw.symm)
  rw [coeff_mul, Finset.sum_eq_single_of_mem
      (f := fun p : (σ ⊕ τ →₀ ℕ) × (σ ⊕ τ →₀ ℕ) ↦
        (rename Sum.inl f).coeff p.1 * (rename Sum.inr g).coeff p.2)
      _ (Finset.mem_antidiagonal.mpr hsum) key,
    coeff_rename_mapDomain _ Sum.inl_injective, coeff_rename_mapDomain _ Sum.inr_injective]

theorem coeff_ne_zero_of_ne_zero {p : MvPolynomial σ R} (hp : p ≠ 0) : p.coeff ≠ 0 :=
  fun h ↦ hp (MvPolynomial.ext _ _ fun m ↦ by rw [h]; simp)

theorem rename_mul_rename_eq_rename_sumElim {u : σ → υ} {w : τ → υ} (f : MvPolynomial σ R)
    (g : MvPolynomial τ R) :
    rename u f * rename w g = rename (Sum.elim u w) (rename Sum.inl f * rename Sum.inr g) := by
  rw [map_mul, rename_rename, rename_rename, Sum.elim_comp_inl, Sum.elim_comp_inr]

theorem sumElim_injective_of_disjoint {u : σ → υ} {w : τ → υ} (hu : Function.Injective u)
    (hw : Function.Injective w) (hd : Disjoint (Set.range u) (Set.range w)) :
    Function.Injective (Sum.elim u w) :=
  Sum.elim_injective.mpr ⟨hu, hw, fun a b h ↦ Set.disjoint_left.mp hd ⟨a, rfl⟩ ⟨b, h.symm⟩⟩

end Coeff

section LocalFactor

variable {K : Type*} [Field K]

end LocalFactor

section Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

theorem mulHeight_rename_inl_mul_rename_inr {f : MvPolynomial σ K} {g : MvPolynomial τ K}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (rename Sum.inl f * rename Sum.inr g).mulHeight = f.mulHeight * g.mulHeight := by
  change Finsupp.mulHeight (rename Sum.inl f * rename Sum.inr g).coeff
    = Finsupp.mulHeight f.coeff * Finsupp.mulHeight g.coeff
  exact Finsupp.mulHeight_eq_mulHeight_mul_mulHeight
    (e := fun p : (σ →₀ ℕ) × (τ →₀ ℕ) ↦ Finsupp.sumElim p.1 p.2) Finsupp.sumElim_injective
    (fun p ↦ coeff_sumElim_rename_mul_rename f g p.1 p.2)
    (fun c hc ↦ absurd (Finsupp.sumElim_surjective c) (by simpa using hc))
    (coeff_ne_zero_of_ne_zero hf) (coeff_ne_zero_of_ne_zero hg)

theorem mulHeight_rename_of_injective {e : σ → τ} (he : Function.Injective e)
    (P : MvPolynomial σ K) : (rename e P).mulHeight = P.mulHeight := by
  have hinj : Function.Injective fun m : P.coeff.support ↦ Finsupp.mapDomain e m.val :=
    fun m n h ↦ Subtype.ext (Finsupp.mapDomain_injective he h)
  have hcov : ∀ d ∈ (rename e P).coeff.support,
      d ∈ Set.range fun m : P.coeff.support ↦ Finsupp.mapDomain e m.val := by
    intro d hd
    obtain ⟨u, hu, hu0⟩ := coeff_rename_ne_zero e P d (Finsupp.mem_support_iff.mp hd)
    exact ⟨⟨u, Finsupp.mem_support_iff.mpr hu0⟩, hu⟩
  have hfun : (fun m : P.coeff.support ↦ (rename e P).coeff (Finsupp.mapDomain e m.val))
      = fun m : P.coeff.support ↦ P.coeff m.val :=
    _root_.funext fun m ↦ coeff_rename_mapDomain e he P m.val
  change Finsupp.mulHeight (rename e P).coeff = Finsupp.mulHeight P.coeff
  rw [Finsupp.mulHeight_eq_mulHeight_comp _ _ hinj hcov, hfun,
    Finsupp.mulHeight_eq_mulHeight_subtype P.coeff (Finset.Subset.refl _)]

theorem logHeight_rename_of_injective {e : σ → τ} (he : Function.Injective e)
    (P : MvPolynomial σ K) : (rename e P).logHeight = P.logHeight :=
  congrArg Real.log (mulHeight_rename_of_injective he P)

theorem mulHeight_rename_mul_rename_of_disjoint {u : σ → υ} {w : τ → υ}
    (hu : Function.Injective u) (hw : Function.Injective w)
    (hd : Disjoint (Set.range u) (Set.range w)) {f : MvPolynomial σ K} {g : MvPolynomial τ K}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (rename u f * rename w g).mulHeight = f.mulHeight * g.mulHeight := by
  rw [rename_mul_rename_eq_rename_sumElim,
    mulHeight_rename_of_injective (sumElim_injective_of_disjoint hu hw hd),
    mulHeight_rename_inl_mul_rename_inr hf hg]

theorem logHeight_rename_mul_rename_of_disjoint {u : σ → υ} {w : τ → υ}
    (hu : Function.Injective u) (hw : Function.Injective w)
    (hd : Disjoint (Set.range u) (Set.range w)) {f : MvPolynomial σ K} {g : MvPolynomial τ K}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (rename u f * rename w g).logHeight = f.logHeight + g.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    mulHeight_rename_mul_rename_of_disjoint hu hw hd hf hg,
    Real.log_mul (mulHeight_ne_zero f) (mulHeight_ne_zero g)]

end Height

end MvPolynomial

end

end

end SubspaceVendoredSource55

/- Upstream proof source: ArithmeticHeights.GaussLemma; private names suffixed STV56. -/
section SubspaceVendoredSource56

public section

namespace Finsupp

open Height AdmissibleAbsValues

variable {K : Type*} [Field K] {α β γ : Type*}

lemma exists_min_eq_iSup_apply {δ : Type*} [LinearOrder δ] (f : α → δ) {x : α →₀ K} (hx : x ≠ 0)
    (v : AbsoluteValue K ℝ) :
    ∃ i, v (x i) = (⨆ m : α, v (x m)) ∧ ∀ a, f a < f i → v (x a) < ⨆ m : α, v (x m) := by
  classical
  obtain ⟨i₁, hi₁⟩ := Finsupp.support_nonempty_iff.mpr hx
  have hpos : 0 < ⨆ m : α, v (x m) :=
    lt_of_lt_of_le (v.pos (Finsupp.mem_support_iff.mp hi₁))
      (le_ciSup (bddAbove_range_apply x v) i₁)
  have hne : Nonempty x.support := ⟨⟨i₁, hi₁⟩⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i : x.support, v (x i.val) = ⨆ i : x.support, v (x i.val) :=
    exists_eq_ciSup_of_finite
  have hSne : (x.support.filter fun m ↦ v (x m) = ⨆ m : α, v (x m)).Nonempty :=
    ⟨i₀.val, by simp [i₀.prop, hi₀, iSup_apply_eq_iSup_support x]⟩
  obtain ⟨i, hiS, hmin⟩ := Finset.exists_min_image _ f hSne
  refine ⟨i, (Finset.mem_filter.mp hiS).2, fun a ha ↦ ?_⟩
  rcases eq_or_lt_of_le (le_ciSup (bddAbove_range_apply x v) a) with h | h
  · refine absurd (hmin a (Finset.mem_filter.mpr ⟨?_, h⟩)) ha.not_ge
    refine Finsupp.mem_support_iff.mpr fun hc ↦ ?_
    rw [hc, map_zero] at h
    exact hpos.ne h
  · exact h

variable [AdmissibleAbsValues K]

private lemma prod_le_prod_of_forall_STV56 {F G : AbsoluteValue K ℝ → ℝ} {C : ℝ}
    (hF : ∀ v, 0 ≤ F v) (hG : ∀ v, 0 ≤ G v)
    (harch : ∀ v ∈ archAbsVal (K := K), G v ≤ C * F v)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), G v = F v) :
    (archAbsVal.map G).prod * ∏ᶠ v : nonarchAbsVal (K := K), G v.val
      ≤ C ^ totalWeight K * ((archAbsVal.map F).prod * ∏ᶠ v : nonarchAbsVal (K := K), F v.val) := by
  have hfin : ∏ᶠ v : nonarchAbsVal (K := K), G v.val = ∏ᶠ v : nonarchAbsVal (K := K), F v.val :=
    finprod_congr fun v ↦ hnon v.val v.prop
  have harch' : (archAbsVal.map G).prod ≤ C ^ totalWeight K * (archAbsVal.map F).prod := by
    calc (archAbsVal.map G).prod
        ≤ (archAbsVal.map fun v ↦ C * F v).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ hG v) harch
      _ = (archAbsVal.map fun _ : AbsoluteValue K ℝ ↦ C).prod * (archAbsVal.map F).prod :=
          Multiset.prod_map_mul
      _ = C ^ totalWeight K * (archAbsVal.map F).prod := by
          rw [Multiset.map_const', Multiset.prod_replicate]
          rfl
  rw [hfin, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right harch' (finprod_nonneg fun v ↦ hF v.val)

omit [AdmissibleAbsValues K] in
private lemma iSup_fun_mul_eq_STV56 (x : α →₀ K) (y : β →₀ K) (v : AbsoluteValue K ℝ) :
    (⨆ a : x.support × y.support, v (x a.1.val * y a.2.val))
      = (⨆ i : α, v (x i)) * ⨆ i : β, v (y i) := by
  rw [Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg v (fun i : x.support ↦ x i.val)
    (fun i : y.support ↦ y i.val), ← iSup_apply_eq_iSup_support x v,
    ← iSup_apply_eq_iSup_support y v]

omit [AdmissibleAbsValues K] in
private lemma ne_zero_restrict_STV56 {x : α →₀ K} (hx : x ≠ 0) : (fun i : x.support ↦ x i.val) ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
  exact Function.ne_iff.mpr ⟨⟨i, hi⟩, Finsupp.mem_support_iff.mp hi⟩

omit [AdmissibleAbsValues K] in
private lemma ne_zero_table_STV56 {x : α →₀ K} {y : β →₀ K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (fun a : x.support × y.support ↦ x a.1.val * y a.2.val) ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hy
  exact Function.ne_iff.mpr ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩,
    mul_ne_zero (Finsupp.mem_support_iff.mp hi) (Finsupp.mem_support_iff.mp hj)⟩

theorem mulHeight_mul_mulHeight_le_of_forall_le_iSup {x : α →₀ K} {y : β →₀ K} {z : γ →₀ K}
    {C : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (harch : ∀ v ∈ archAbsVal (K := K),
      ((⨆ i : α, v (x i)) * ⨆ i : β, v (y i)) ≤ C * ⨆ i : γ, v (z i))
    (hnon : ∀ v ∈ nonarchAbsVal (K := K),
      (⨆ i : γ, v (z i)) = (⨆ i : α, v (x i)) * ⨆ i : β, v (y i)) :
    x.mulHeight * y.mulHeight ≤ C ^ totalWeight K * z.mulHeight := by
  have hzc : ⇑z ≠ 0 := fun h ↦ hz (DFunLike.coe_injective h)
  rw [← Finsupp.mulHeight_coe_eq z, Height.mulHeight_eq hzc, Finsupp.mulHeight, Finsupp.mulHeight,
    ← Height.mulHeight_fun_mul_eq (ne_zero_restrict_STV56 hx) (ne_zero_restrict_STV56 hy),
    Height.mulHeight_eq (ne_zero_table_STV56 hx hy)]
  simp only [iSup_fun_mul_eq_STV56 x y]
  exact prod_le_prod_of_forall_STV56 (fun v ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _)
    (fun v ↦ mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _)
      (Real.iSup_nonneg fun _ ↦ v.nonneg _)) harch fun v hv ↦ (hnon v hv).symm

end Finsupp

namespace Polynomial

open Height AdmissibleAbsValues

section LocalFactor

variable {K : Type*} [Field K]

theorem iSup_coeff_eq_gaussNorm (v : AbsoluteValue K ℝ) (p : K[X]) :
    (⨆ n : ℕ, v (p.coeff n)) = p.gaussNorm v 1 := by
  rw [← Polynomial.gaussNorm_coe_powerSeries v p zero_le_one, PowerSeries.gaussNorm_eq]
  simp

theorem iSup_coeff_mul {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (p q : K[X]) :
    (⨆ n : ℕ, v ((p * q).coeff n)) = (⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n) := by
  simp only [iSup_coeff_eq_gaussNorm]
  exact Polynomial.gaussNorm_mul hv one_pos p q

end LocalFactor

section Heights

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

omit [AdmissibleAbsValues K] in
private lemma coeff_ne_zero_STV56 {p : K[X]} (hp : p ≠ 0) : p.coeff ≠ 0 :=
  Finsupp.support_nonempty_iff.mp (Polynomial.support_nonempty.mpr hp)

theorem mulHeight_mul_mulHeight_le_of_forall_le_iSup {p q : K[X]} {C : ℝ} (hp : p ≠ 0)
    (hq : q ≠ 0)
    (harch : ∀ v ∈ archAbsVal (K := K),
      ((⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n)) ≤ C * ⨆ n : ℕ, v ((p * q).coeff n)) :
    p.mulHeight * q.mulHeight ≤ C ^ totalWeight K * (p * q).mulHeight :=
  Finsupp.mulHeight_mul_mulHeight_le_of_forall_le_iSup (coeff_ne_zero_STV56 hp) (coeff_ne_zero_STV56 hq)
    (coeff_ne_zero_STV56 (mul_ne_zero hp hq)) harch
    fun v hv ↦ iSup_coeff_mul (AdmissibleAbsValues.isNonarchimedean v hv) p q

end Heights

end Polynomial

namespace MvPolynomial

open Height AdmissibleAbsValues

section LocalFactor

variable {K : Type*} [Field K] {σ : Type*}

omit [Field K] in
private lemma coeff_ne_zero_STV56 [CommSemiring K] {p : MvPolynomial σ K} (hp : p ≠ 0) :
    p.coeff ≠ 0 :=
  Finsupp.support_nonempty_iff.mp (MvPolynomial.support_nonempty.mpr hp)

theorem iSup_coeff_pos {v : AbsoluteValue K ℝ} {p : MvPolynomial σ K} (hp : p ≠ 0) :
    0 < ⨆ m : σ →₀ ℕ, v (p.coeff m) := by
  obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr (coeff_ne_zero_STV56 hp)
  exact lt_of_lt_of_le (v.pos (Finsupp.mem_support_iff.mp hm))
    (le_ciSup (Finsupp.bddAbove_range_apply p.coeff v) m)

private lemma iSup_coeff_mul_le_STV56 {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (p q : MvPolynomial σ K) :
    (⨆ m : σ →₀ ℕ, v ((p * q).coeff m))
      ≤ (⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m) := by
  classical
  have hbp := Finsupp.bddAbove_range_apply p.coeff v
  have hbq := Finsupp.bddAbove_range_apply q.coeff v
  have hnp : (0 : ℝ) ≤ ⨆ m : σ →₀ ℕ, v (p.coeff m) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hnq : (0 : ℝ) ≤ ⨆ m : σ →₀ ℕ, v (q.coeff m) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  refine Real.iSup_le (fun m ↦ ?_) (by positivity)
  rw [MvPolynomial.coeff_mul]
  refine hv.apply_sum_le.trans (Real.iSup_le ?_ (by positivity))
  rintro ⟨⟨a, b⟩, hab⟩
  rw [map_mul]
  exact mul_le_mul (le_ciSup hbp a) (le_ciSup hbq b) (v.nonneg _) hnp

private lemma le_iSup_coeff_mul_STV56 [LinearOrder σ] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {p q : MvPolynomial σ K} (hp : p ≠ 0) (hq : q ≠ 0) :
    (⨆ m : σ →₀ ℕ, v (p.coeff m)) * (⨆ m : σ →₀ ℕ, v (q.coeff m))
      ≤ ⨆ m : σ →₀ ℕ, v ((p * q).coeff m) := by
  classical
  have hbp := Finsupp.bddAbove_range_apply p.coeff v
  have hbq := Finsupp.bddAbove_range_apply q.coeff v
  have hbpq := Finsupp.bddAbove_range_apply (p * q).coeff v
  obtain ⟨i, hi, hilt⟩ :=
    Finsupp.exists_min_eq_iSup_apply (toLex : (σ →₀ ℕ) → Lex (σ →₀ ℕ)) (coeff_ne_zero_STV56 hp) v
  obtain ⟨j, hj, hjlt⟩ :=
    Finsupp.exists_min_eq_iSup_apply (toLex : (σ →₀ ℕ) → Lex (σ →₀ ℕ)) (coeff_ne_zero_STV56 hq) v
  have key : v ((p * q).coeff (i + j)) = v (p.coeff i * q.coeff j) := by
    rw [MvPolynomial.coeff_mul]
    refine hv.apply_sum_eq_of_lt (fun x : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ p.coeff x.1 * q.coeff x.2)
      v.map_neg (k := (i, j)) (Finset.mem_antidiagonal.mpr rfl) ?_
    rintro ⟨a, b⟩ hab hne
    have hsum : a + b = i + j := Finset.mem_antidiagonal.mp hab
    have hane : a ≠ i := by
      rintro rfl
      exact hne (by simp [add_left_cancel hsum])
    rw [map_mul, map_mul, hi, hj]
    rcases lt_or_gt_of_ne (fun h ↦ hane (toLex.injective h)) with h | h
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_ciSup hbq b) (v.nonneg _))
        (mul_lt_mul_of_pos_right (hilt a h) (iSup_coeff_pos hq))
    · have hb : toLex b < toLex j := by
        have heq : toLex a + toLex b = toLex i + toLex j := by
          rw [← toLex_add, ← toLex_add, hsum]
        by_contra hcon
        exact absurd heq (ne_of_gt (add_lt_add_of_lt_of_le h (not_lt.mp hcon)))
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_ciSup hbp a) (v.nonneg _))
        (mul_lt_mul_of_pos_left (hjlt b hb) (iSup_coeff_pos hp))
  calc (⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m)
      = v ((p * q).coeff (i + j)) := by rw [key, map_mul, hi, hj]
    _ ≤ ⨆ m : σ →₀ ℕ, v ((p * q).coeff m) := le_ciSup hbpq _

theorem iSup_coeff_mul {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (p q : MvPolynomial σ K) :
    (⨆ m : σ →₀ ℕ, v ((p * q).coeff m))
      = (⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  classical
  let _ : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  exact le_antisymm (iSup_coeff_mul_le_STV56 hv p q) (le_iSup_coeff_mul_STV56 hv hp hq)

end LocalFactor

section Heights

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {σ : Type*}

end Heights

end MvPolynomial

end

end SubspaceVendoredSource56
