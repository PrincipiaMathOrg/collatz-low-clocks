/-
Copyright (c) 2026 Ralf Stephan. All rights reserved. Original author: Ralf Stephan.
Apache 2.0; full license retained in RationalSubspaceLibrary01.
https://github.com/rwst/Subspace-Theorems, commit 2fc7bea12d398fbc8ea758ecb8516efe8e3ef33d.
Ported proof dependency for the exact Principia rational Subspace Theorem input.
Unused declarations are omitted based on the final theorem's kernel dependencies.
All retained statements and mathematical proof bodies remain the upstream ones.
-/
module
public import Collatz.Community.Ledger.RationalSubspaceCore02

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

/- Upstream proof source: DiophantineApproximation.RothAuxiliary; private names suffixed STV67. -/
section SubspaceVendoredSource67

@[expose] public section

open Height MeasureTheory MvPolynomial Module

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

end NumberField

end

end SubspaceVendoredSource67

/- Upstream proof source: DiophantineApproximation.ApproximationClass; private names suffixed STV68. -/
section SubspaceVendoredSource68

@[expose] public section

open Finset

namespace Set

end Set

namespace Real

variable {A : Type*}

noncomputable def cellIndex (N : ℕ) (y : A → ℝ) (a : A) : ℕ := ⌊(N : ℝ) * y a⌋₊

theorem cellIndex_apply (N : ℕ) (y : A → ℝ) (a : A) :
    cellIndex N y a = ⌊(N : ℝ) * y a⌋₊ := rfl

variable [Fintype A]

noncomputable def logProfile (f : A → ℝ) (a : A) : ℝ := log (f a) / log (∏ b, f b)

theorem logProfile_apply (f : A → ℝ) (a : A) :
    logProfile f a = log (f a) / log (∏ b, f b) := rfl

end Real

namespace Set

end Set

end

end SubspaceVendoredSource68

/- Upstream proof source: DiophantineApproximation.IndependentHeights; private names suffixed STV69. -/
section SubspaceVendoredSource69

@[expose] public section

open Height

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

def IsHeightIndependent (L M : ℝ) (β : ℕ → K) : Prop :=
  L ≤ logHeight₁ (β 0) ∧ ∀ j, M * logHeight₁ (β j) ≤ logHeight₁ (β (j + 1))

end NumberField

end

end SubspaceVendoredSource69

/- Upstream proof source: DiophantineApproximation.RothClass; private names suffixed STV70. -/
section SubspaceVendoredSource70

@[expose] public section

open Height

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {A : Type*} [Fintype A]

end NumberField

end

end SubspaceVendoredSource70

/- Upstream proof source: DiophantineApproximation.FundamentalInequality; private names suffixed STV71. -/
section SubspaceVendoredSource71

public section

open Height

namespace NumberField

section Finprod

variable {α : Type*}

private theorem hasFiniteMulSupport_mulIndicator_STV71 (s : Finset α) (f : α → ℝ) :
    Function.HasFiniteMulSupport ((s : Set α).mulIndicator f) := by
  refine Set.Finite.subset s.finite_toSet fun a ha ↦ ?_
  simp only [Function.mem_mulSupport, Set.mulIndicator_apply_ne_one] at ha
  exact ha.1

private theorem finprod_mulIndicator_eq_prod_STV71 (s : Finset α) (f : α → ℝ) :
    (∏ᶠ a, (s : Set α).mulIndicator f a) = ∏ a ∈ s, f a := by
  rw [← finprod_mem_def, finprod_mem_coe_finset]

private theorem prod_le_finprod_of_one_le_STV71 {f : α → ℝ} (s : Finset α) (hf : ∀ a, 1 ≤ f a)
    (hfin : Function.HasFiniteMulSupport f) : ∏ a ∈ s, f a ≤ ∏ᶠ a, f a := by
  rw [← finprod_mulIndicator_eq_prod_STV71 s f]
  exact finprod_le_finprod₀ (hasFiniteMulSupport_mulIndicator_STV71 s f)
    (fun a ↦ le_trans zero_le_one (Set.one_le_mulIndicator (fun b _ ↦ hf b) a)) hfin
    (Set.mulIndicator_le_self' fun b _ ↦ hf b)

end Finprod

variable {K : Type*} [Field K] [NumberField K]

theorem FinitePlace.hasFiniteMulSupport_max_one {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport fun v : FinitePlace K ↦ max (v x) 1 :=
  Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) fun v hv ↦ by
    simp only [Function.mem_mulSupport] at hv ⊢
    exact fun h ↦ hv (by rw [h, max_self])

variable (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))

theorem prod_apply_le_mulHeight₁ {x : K} (hx : x ≠ 0) :
    (∏ v ∈ Sinf, v x ^ v.mult) * ∏ v ∈ Sfin, v x ≤ mulHeight₁ x := by
  rw [mulHeight₁_eq]
  have hinf : (∏ v ∈ Sinf, v x ^ v.mult) ≤ ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult :=
    calc (∏ v ∈ Sinf, v x ^ v.mult) ≤ ∏ v ∈ Sinf, max (v x) 1 ^ v.mult :=
          Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (apply_nonneg _ _) _)
            fun v _ ↦ pow_le_pow_left₀ (apply_nonneg _ _) (le_max_left _ _) _
      _ ≤ ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult :=
          Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
            (fun v _ ↦ pow_nonneg (le_trans (apply_nonneg _ _) (le_max_left _ _)) _)
            fun v _ _ ↦ one_le_pow₀ (le_max_right _ _)
  have hfin : (∏ v ∈ Sfin, v x) ≤ ∏ᶠ v : FinitePlace K, max (v x) 1 :=
    calc (∏ v ∈ Sfin, v x) ≤ ∏ v ∈ Sfin, max (v x) 1 :=
          Finset.prod_le_prod₀ (fun v _ ↦ apply_nonneg _ _) fun v _ ↦ le_max_left _ _
      _ ≤ ∏ᶠ v : FinitePlace K, max (v x) 1 :=
          prod_le_finprod_of_one_le_STV71 _ (fun _ ↦ le_max_right _ _)
            (FinitePlace.hasFiniteMulSupport_max_one hx)
  exact mul_le_mul hinf hfin (Finset.prod_nonneg fun v _ ↦ apply_nonneg _ _)
    (Finset.prod_nonneg fun v _ ↦ pow_nonneg (le_trans (apply_nonneg _ _) (le_max_left _ _)) _)

section OnePlace

variable {F : Type*} [Field F] [NumberField F]

variable [Algebra K F]

end OnePlace

end NumberField

end

end SubspaceVendoredSource71

/- Upstream proof source: ArithmeticHeights.UnitHeight; private names suffixed STV72. -/
section SubspaceVendoredSource72

public section

open Height Module NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem Real

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem FinitePlace.apply_units_eq_one (v : FinitePlace K) (u : (𝓞 K)ˣ) :
    v ((u : 𝓞 K) : K) = 1 := by
  have hmul : v ((u : 𝓞 K) : K) * v (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
    rw [← map_mul]; norm_num
  have hu := FinitePlace.apply_le_one v (u : 𝓞 K)
  have hu' := FinitePlace.apply_le_one v ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
  nlinarith [v.pos_iff.mpr (Units.coe_ne_zero u), v.pos_iff.mpr (Units.coe_ne_zero u⁻¹)]

namespace Units

end Units

end NumberField

end

end SubspaceVendoredSource72

/- Upstream proof source: ArithmeticHeights.SUnit; private names suffixed STV73. -/
section SubspaceVendoredSource73

public section

open Function Height IsDedekindDomain Module Real

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

namespace FinitePlace

theorem mk_apply_le_one_iff (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    mk v x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  rw [mk_apply, norm_embedding, HeightOneSpectrum.adicAbv_def,
    show (1 : ℝ) = ((1 : NNReal) : ℝ) from rfl, NNReal.coe_le_coe]
  exact WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal v)

theorem mk_apply_eq_one_iff (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    mk v x = 1 ↔ v.valuation K x = 1 := by
  rw [mk_apply, norm_embedding, HeightOneSpectrum.adicAbv_def,
    show (1 : ℝ) = ((1 : NNReal) : ℝ) from rfl, NNReal.coe_inj]
  exact WithZeroMulInt.toNNReal_eq_one_iff _ (HeightOneSpectrum.absNorm_ne_zero v)
    (HeightOneSpectrum.one_lt_absNorm_nnreal v).ne'

end FinitePlace

theorem _root_.Set.mem_unit_iff_finitePlace (S : Set (HeightOneSpectrum (𝓞 K))) (x : Kˣ) :
    x ∈ S.unit K ↔ ∀ v ∉ S, FinitePlace.mk v (x : K) = 1 :=
  forall₂_congr fun v _ ↦ (FinitePlace.mk_apply_eq_one_iff v (x : K)).symm

theorem _root_.Set.mem_integer_of_mem_unit {S : Set (HeightOneSpectrum (𝓞 K))} {x : Kˣ}
    (hx : x ∈ S.unit K) : (x : K) ∈ S.integer K :=
  fun v hv ↦ (hx v hv).le

section Height

variable (S : Set (HeightOneSpectrum (𝓞 K)))

private theorem max_mk_apply_one_eq_one_STV73 {x : K} (hx : x ∈ S.integer K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) : max (FinitePlace.mk v x) 1 = 1 :=
  max_eq_right ((FinitePlace.mk_apply_le_one_iff v x).mpr (hx v hv))

theorem logHeight₁_eq_of_mem_integer {x : K} (hx : x ∈ S.integer K) :
    logHeight₁ x
      = (∑ w : InfinitePlace K, w.mult * log⁺ (w x))
        + ∑ᶠ v ∈ S, log⁺ (FinitePlace.mk v x) := by
  rw [NumberField.logHeight₁_eq]
  congr 1
  rw [← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm]
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, ← FinitePlace.mk_apply]
  rw [← finsum_mem_univ]
  refine finsum_mem_inter_support_eq' _ Set.univ S fun v hv ↦ ?_
  simp only [Set.mem_univ, true_iff]
  by_contra hvS
  refine hv ?_
  change log⁺ (FinitePlace.mk v x) = 0
  rw [posLog_eq_log_max_one (apply_nonneg _ _), max_comm,
    max_mk_apply_one_eq_one_STV73 S hx hvS, log_one]

end Height

namespace Units

theorem valuation_eq_one (v : HeightOneSpectrum (𝓞 K)) (u : (𝓞 K)ˣ) :
    v.valuation K ((u : 𝓞 K) : K) = 1 :=
  (FinitePlace.mk_apply_eq_one_iff v _).mp (FinitePlace.apply_units_eq_one (FinitePlace.mk v) u)

end Units

theorem _root_.Set.mem_unit_empty_iff {x : Kˣ} :
    x ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).unit K ↔ ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) = (x : K) := by
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K (x : K)
      fun v ↦ (hx v (Set.notMem_empty v)).le
    obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K ((x⁻¹ : Kˣ) : K)
      fun v ↦ ((inv_mem hx) v (Set.notMem_empty v)).le
    have hab : a * b = 1 := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      rw [map_mul, ha, hb, map_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩
  · rintro ⟨u, hu⟩ v -
    rw [← hu]
    exact Units.valuation_eq_one v u

namespace FinitePlace

end FinitePlace

end NumberField

end

end SubspaceVendoredSource73

/- Upstream proof source: ArithmeticHeights.SUnitTheorem; private names suffixed STV74. -/
section SubspaceVendoredSource74

public section

open IsDedekindDomain Module
open scoped nonZeroDivisors

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

@[expose] noncomputable def _root_.Set.unitValuation : Additive ↥(S.unit K) →+ (↥S → ℤ) :=
  AddMonoidHom.mk'
    (fun x v => Multiplicative.toAdd ((v : HeightOneSpectrum (𝓞 K)).valuationOfNeZero
      ((Additive.toMul x : ↥(S.unit K)) : Kˣ)))
    (fun x y => by funext v; simp [map_mul])

theorem _root_.Set.unitValuation_apply (x : ↥(S.unit K)) (v : ↥S) :
    S.unitValuation (Additive.ofMul x) v =
      Multiplicative.toAdd ((v : HeightOneSpectrum (𝓞 K)).valuationOfNeZero (x : Kˣ)) := rfl

theorem _root_.Set.unitValuation_apply_eq_zero_iff (x : ↥(S.unit K)) (v : ↥S) :
    S.unitValuation (Additive.ofMul x) v = 0 ↔
      (v : HeightOneSpectrum (𝓞 K)).valuation K ((x : Kˣ) : K) = 1 := by
  have h : S.unitValuation (Additive.ofMul x) v = 0 ↔
      (v : HeightOneSpectrum (𝓞 K)).valuationOfNeZero (x : Kˣ) = 1 := Iff.rfl
  rw [h, ← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq, WithZero.coe_one]

@[expose] noncomputable def _root_.Set.unitValuationₗ : Additive ↥(S.unit K) →ₗ[ℤ] (↥S → ℤ) :=
  (S.unitValuation).toIntLinearMap

@[expose] noncomputable def _root_.Set.unitOfUnits : (𝓞 K)ˣ →* ↥(S.unit K) :=
  MonoidHom.codRestrict (Units.map (algebraMap (𝓞 K) K : (𝓞 K) →* K)) (S.unit K)
    fun u _ _ => NumberField.Units.valuation_eq_one _ u

@[simp]
theorem _root_.Set.unitOfUnits_apply (u : (𝓞 K)ˣ) :
    ((S.unitOfUnits u : ↥(S.unit K)) : Kˣ)
      = Units.map (algebraMap (𝓞 K) K : (𝓞 K) →* K) u := rfl

theorem _root_.Set.unitOfUnits_injective : Function.Injective (S.unitOfUnits) := by
  intro u u' h
  have hK := congrArg (fun y => ((y : ↥(S.unit K)) : Kˣ)) h
  simp only [Set.unitOfUnits_apply] at hK
  exact Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K) hK

noncomputable def _root_.Set.unitOfUnitsₗ : Additive (𝓞 K)ˣ →ₗ[ℤ] Additive ↥(S.unit K) :=
  (MonoidHom.toAdditive (S.unitOfUnits)).toIntLinearMap

theorem _root_.Set.unitOfUnitsₗ_injective : Function.Injective (S.unitOfUnitsₗ) :=
  fun _ _ h => S.unitOfUnits_injective h

theorem _root_.Set.range_unitOfUnitsₗ :
    LinearMap.range (S.unitOfUnitsₗ) = LinearMap.ker (S.unitValuationₗ) := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨u, rfl⟩
    funext v
    exact (S.unitValuation_apply_eq_zero_iff _ v).mpr
      (NumberField.Units.valuation_eq_one _ (Additive.toMul u))
  · intro hx
    have hall : ∀ v : HeightOneSpectrum (𝓞 K),
        v.valuation K ((((Additive.toMul x : ↥(S.unit K)) : Kˣ) : K)) = 1 := by
      intro v
      by_cases hv : v ∈ S
      · exact (S.unitValuation_apply_eq_zero_iff _ ⟨v, hv⟩).mp (congrFun hx ⟨v, hv⟩)
      · exact (Additive.toMul x).2 v hv
    obtain ⟨u, hu⟩ := Set.mem_unit_empty_iff.mp fun v _ => hall v
    exact ⟨Additive.ofMul u, Additive.toMul.injective (Subtype.ext (Units.ext hu))⟩

noncomputable def _root_.Set.unitKerEquiv :
    Additive (𝓞 K)ˣ ≃ₗ[ℤ] ↥(LinearMap.ker (S.unitValuationₗ)) :=
  (LinearEquiv.ofInjective _ S.unitOfUnitsₗ_injective).trans
    (LinearEquiv.ofEq _ _ S.range_unitOfUnitsₗ)

theorem exists_mem_asIdeal_iff_eq (v₀ : HeightOneSpectrum (𝓞 K)) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ ∀ w : HeightOneSpectrum (𝓞 K), a ∈ w.asIdeal ↔ w = v₀ := by
  have hI0 : v₀.asIdeal ≠ 0 := v₀.ne_bot
  have hImem : v₀.asIdeal ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hI0
  set c := ClassGroup.mk0 (⟨v₀.asIdeal, hImem⟩ : (Ideal (𝓞 K))⁰) with hc
  have hpos : 0 < orderOf c := orderOf_pos c
  have hprin : (v₀.asIdeal ^ orderOf c).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem hImem (orderOf c)), ← SubmonoidClass.mk_pow, map_pow]
    exact pow_orderOf_eq_one c
  obtain ⟨a, ha⟩ := hprin
  have hpowne : v₀.asIdeal ^ orderOf c ≠ ⊥ := pow_ne_zero _ hI0
  have hane : a ≠ 0 := by
    rintro rfl
    rw [Submodule.span_singleton_eq_bot.mpr rfl] at ha
    exact hpowne ha
  refine ⟨a, hane, fun w ↦ ⟨fun hmem ↦ ?_, fun hw ↦ ?_⟩⟩
  · have hle : v₀.asIdeal ^ orderOf c ≤ w.asIdeal := by
      rw [ha]; exact (Submodule.span_singleton_le_iff_mem _ _).mpr hmem
    exact HeightOneSpectrum.ext
      (v₀.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hle)).symm
  · subst hw
    have hle : (𝓞 K ∙ a) ≤ w.asIdeal := by
      rw [← ha]; exact Ideal.pow_le_self hpos.ne'
    exact hle (Submodule.mem_span_singleton_self a)

theorem _root_.Set.exists_unitValuation_apply_ne_zero (v₀ : ↥S) :
    ∃ y : Additive ↥(S.unit K), S.unitValuation y v₀ ≠ 0 ∧
      ∀ v : ↥S, v ≠ v₀ → S.unitValuation y v = 0 := by
  obtain ⟨a, hane, ha⟩ := exists_mem_asIdeal_iff_eq (K := K) (v₀ : HeightOneSpectrum (𝓞 K))
  have hmem : a ∈ (v₀ : HeightOneSpectrum (𝓞 K)).asIdeal := (ha _).mpr rfl
  have hnot : ∀ w : HeightOneSpectrum (𝓞 K), w ≠ (v₀ : HeightOneSpectrum (𝓞 K)) →
      a ∉ w.asIdeal := fun w hw hw' ↦ hw ((ha w).mp hw')
  have hK : algebraMap (𝓞 K) K a ≠ 0 :=
    fun h => hane ((injective_iff_map_eq_zero _).mp
      (FaithfulSMul.algebraMap_injective (𝓞 K) K) a h)
  have hx : (Units.mk0 (algebraMap (𝓞 K) K a) hK) ∈ S.unit K := fun w hw =>
    (HeightOneSpectrum.valuation_eq_one_iff_notMem _).mpr (hnot w fun h => hw (h ▸ v₀.2))
  refine ⟨Additive.ofMul ⟨_, hx⟩, ?_, ?_⟩
  · rw [Ne, S.unitValuation_apply_eq_zero_iff ⟨_, hx⟩ v₀]
    exact fun h => ((HeightOneSpectrum.valuation_eq_one_iff_notMem _).mp h) hmem
  · intro v hv
    rw [S.unitValuation_apply_eq_zero_iff ⟨_, hx⟩ v]
    exact (HeightOneSpectrum.valuation_eq_one_iff_notMem _).mpr
      (hnot v fun h => hv (Subtype.ext h))

theorem _root_.Set.exists_mem_unit_finitePlace (v₀ : ↥S) :
    ∃ y : ↥(S.unit K),
      NumberField.FinitePlace.mk (v₀ : HeightOneSpectrum (𝓞 K)) ((y : Kˣ) : K) ≠ 1 ∧
      ∀ v : ↥S, v ≠ v₀ →
        NumberField.FinitePlace.mk (v : HeightOneSpectrum (𝓞 K)) ((y : Kˣ) : K) = 1 := by
  obtain ⟨y, hy0, hy⟩ := S.exists_unitValuation_apply_ne_zero v₀
  refine ⟨Additive.toMul y, ?_, ?_⟩
  · exact fun h => hy0 ((S.unitValuation_apply_eq_zero_iff _ v₀).mpr
      ((FinitePlace.mk_apply_eq_one_iff _ _).mp h))
  · exact fun v hv => (FinitePlace.mk_apply_eq_one_iff _ _).mpr
      ((S.unitValuation_apply_eq_zero_iff _ v).mp (hy v hv))

end NumberField

end

end SubspaceVendoredSource74

/- Upstream proof source: ArithmeticHeights.SRegulator; private names suffixed STV75. -/
section SubspaceVendoredSource75

public section

open Height IsDedekindDomain MeasureTheory Module NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem Real

namespace NumberField.SUnit

variable {K : Type*} [Field K] [NumberField K]
  (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

abbrev logSpace : Type _ := ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S) → ℝ

@[expose] noncomputable def logHom : Additive Kˣ →+ logSpace S :=
  AddMonoidHom.mk'
    (fun x => Sum.elim (fun w => (w.1.mult : ℝ) * Real.log (w.1 ((x.toMul : Kˣ) : K)))
      (fun v => Real.log (FinitePlace.mk v.1 ((x.toMul : Kˣ) : K))))
    (fun x y => by
      have hx : (x.toMul : Kˣ).val ≠ 0 := Units.ne_zero _
      have hy : (y.toMul : Kˣ).val ≠ 0 := Units.ne_zero _
      funext i
      cases i with
      | inl w =>
        simp only [Sum.elim_inl, Pi.add_apply]
        rw [show ((x + y).toMul : Kˣ) = (x.toMul : Kˣ) * (y.toMul : Kˣ) from rfl,
          Units.val_mul, map_mul,
          Real.log_mul (InfinitePlace.pos_iff.mpr hx).ne' (InfinitePlace.pos_iff.mpr hy).ne',
          mul_add]
      | inr v =>
        simp only [Sum.elim_inr, Pi.add_apply]
        rw [show ((x + y).toMul : Kˣ) = (x.toMul : Kˣ) * (y.toMul : Kˣ) from rfl,
          Units.val_mul, map_mul,
          Real.log_mul (FinitePlace.pos_iff.mpr hx).ne' (FinitePlace.pos_iff.mpr hy).ne'])

@[expose] noncomputable def logEmbedding :
    Additive ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K) →+ logSpace S :=
  (logHom S).comp
    (MonoidHom.toAdditive ((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K).subtype)

variable {S}

@[simp]
theorem logEmbedding_apply_inl
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K))
    (w : {w : InfinitePlace K // w ≠ w₀}) :
    logEmbedding S (Additive.ofMul x) (Sum.inl w)
      = (w.1.mult : ℝ) * Real.log (w.1 ((x : Kˣ) : K)) := rfl

@[simp]
theorem logEmbedding_apply_inr
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K))
    (v : ↥S) :
    logEmbedding S (Additive.ofMul x) (Sum.inr v)
      = Real.log (FinitePlace.mk v.1 ((x : Kˣ) : K)) := rfl

theorem logEmbedding_unitOfUnits (u : (𝓞 K)ˣ) :
    logEmbedding S
        (Additive.ofMul ((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unitOfUnits u))
      = Sum.elim (Units.logEmbedding K (Additive.ofMul u)) 0 := by
  funext i
  cases i with
  | inl w =>
    rw [logEmbedding_apply_inl, Sum.elim_inl,
      Units.dirichletUnitTheorem.logEmbedding_component]
    rfl
  | inr v =>
    rw [logEmbedding_apply_inr, Sum.elim_inr, Pi.zero_apply,
      show FinitePlace.mk v.1
          (((((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unitOfUnits u) :
            ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) : Kˣ) : K)
        = FinitePlace.mk v.1 ((u : 𝓞 K) : K) from rfl,
      NumberField.FinitePlace.apply_units_eq_one _ u, Real.log_one]

theorem finprod_apply_eq_prod
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    ∏ᶠ w : FinitePlace K, w ((x : Kˣ) : K)
      = ∏ v ∈ S, FinitePlace.mk v ((x : Kˣ) : K) := by
  rw [← finprod_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm]
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, ← FinitePlace.mk_apply]
  rw [← finprod_mem_univ, finprod_mem_inter_mulSupport_eq' _ Set.univ
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) ?_, finprod_mem_coe_finset]
  intro v hv
  simp only [Set.mem_univ, true_iff]
  by_contra hvS
  exact hv ((FinitePlace.mk_apply_eq_one_iff v _).mpr (x.2 v hvS))

theorem sum_mult_mul_log_add_sum_log
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w ((x : Kˣ) : K)))
      + ∑ v ∈ S, Real.log (FinitePlace.mk v ((x : Kˣ) : K)) = 0 := by
  have hx : (((x : Kˣ) : K)) ≠ 0 := Units.ne_zero _
  have key := NumberField.prod_abs_eq_one hx
  rw [finprod_apply_eq_prod x] at key
  have h1 : (∏ w : InfinitePlace K, w ((x : Kˣ) : K) ^ w.mult) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne'
  have h2 : (∏ v ∈ S, FinitePlace.mk v ((x : Kˣ) : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => (FinitePlace.pos_iff.mpr hx).ne'
  have hlog := congrArg Real.log key
  rw [Real.log_mul h1 h2, Real.log_one,
    Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne'),
    Real.log_prod (fun v _ => (FinitePlace.pos_iff.mpr hx).ne')] at hlog
  simpa only [Real.log_pow] using hlog

theorem logHeight₁_eq_sum (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    logHeight₁ ((x : Kˣ) : K)
      = (∑ w : InfinitePlace K, (w.mult : ℝ) * log⁺ (w ((x : Kˣ) : K)))
        + ∑ v ∈ S, log⁺ (FinitePlace.mk v ((x : Kˣ) : K)) := by
  rw [NumberField.logHeight₁_eq_of_mem_integer _ (Set.mem_integer_of_mem_unit x.2),
    finsum_mem_coe_finset]

private theorem mul_posLog_eq_posPart_STV75 {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    c * log⁺ t = (c * Real.log t)⁺ := by
  rw [posLog_apply, posPart_def, mul_max_of_nonneg _ _ hc, mul_zero, max_comm]

private theorem two_mul_posPart_STV75 (a : ℝ) : 2 * a⁺ = |a| + a := by
  rw [posPart_def]
  rcases le_total 0 a with h | h
  · rw [sup_eq_left.mpr h, abs_of_nonneg h]; ring
  · rw [sup_eq_right.mpr h, abs_of_nonpos h]; ring

theorem two_mul_logHeight₁_eq_sum_abs
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    2 * logHeight₁ ((x : Kˣ) : K)
      = (∑ w : InfinitePlace K, |(w.mult : ℝ) * Real.log (w ((x : Kˣ) : K))|)
        + ∑ v ∈ S, |Real.log (FinitePlace.mk v ((x : Kˣ) : K))| := by
  have hinf : ∀ w : InfinitePlace K,
      2 * ((w.mult : ℝ) * log⁺ (w ((x : Kˣ) : K)))
        = |(w.mult : ℝ) * Real.log (w ((x : Kˣ) : K))|
          + (w.mult : ℝ) * Real.log (w ((x : Kˣ) : K)) := fun w => by
    rw [mul_posLog_eq_posPart_STV75 (Nat.cast_nonneg w.mult), two_mul_posPart_STV75]
  have hfin : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      2 * log⁺ (FinitePlace.mk v ((x : Kˣ) : K))
        = |Real.log (FinitePlace.mk v ((x : Kˣ) : K))|
          + Real.log (FinitePlace.mk v ((x : Kˣ) : K)) := fun v => by
    rw [show log⁺ (FinitePlace.mk v ((x : Kˣ) : K))
        = 1 * log⁺ (FinitePlace.mk v ((x : Kˣ) : K)) from (one_mul _).symm,
      mul_posLog_eq_posPart_STV75 zero_le_one, two_mul_posPart_STV75, one_mul]
  rw [logHeight₁_eq_sum, mul_add, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_congr rfl fun w _ => hinf w, Finset.sum_congr rfl fun v _ => hfin v,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hzero := sum_mult_mul_log_add_sum_log x
  linarith

open scoped Classical in

theorem sum_logEmbedding_eq
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    ∑ i, logEmbedding S (Additive.ofMul x) i
      = -((w₀ : InfinitePlace K).mult : ℝ) * Real.log (w₀ ((x : Kˣ) : K)) := by
  rw [Fintype.sum_sum_type]
  simp only [logEmbedding_apply_inl, logEmbedding_apply_inr]
  rw [Finset.sum_coe_sort S (fun v => Real.log (FinitePlace.mk v ((x : Kˣ) : K)))]
  have h := sum_mult_mul_log_add_sum_log x
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K)] at h
  linarith

open scoped Classical in

theorem two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    2 * logHeight₁ ((x : Kˣ) : K)
      = (∑ i, |logEmbedding S (Additive.ofMul x) i|)
        + |∑ i, logEmbedding S (Additive.ofMul x) i| := by
  rw [two_mul_logHeight₁_eq_sum_abs, Fintype.sum_sum_type]
  simp only [logEmbedding_apply_inl, logEmbedding_apply_inr]
  rw [Finset.sum_coe_sort S (fun v => |Real.log (FinitePlace.mk v ((x : Kˣ) : K))|),
    sum_logEmbedding_eq, neg_mul, abs_neg,
    Fintype.sum_eq_add_sum_subtype_ne
      (fun w : InfinitePlace K => |(w.mult : ℝ) * Real.log (w ((x : Kˣ) : K))|)
      (w₀ : InfinitePlace K)]
  ring

open scoped Classical in

theorem logHeight₁_le_sum_abs_logEmbedding
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    logHeight₁ ((x : Kˣ) : K) ≤ ∑ i, |logEmbedding S (Additive.ofMul x) i| := by
  have htri := Finset.abs_sum_le_sum_abs
    (fun i => logEmbedding S (Additive.ofMul x) i) Finset.univ
  have h := two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum x
  linarith

open scoped Classical in

theorem logHeight₁_le_card_mul_norm_logEmbedding
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    logHeight₁ ((x : Kˣ) : K)
      ≤ (Fintype.card ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S) : ℝ)
          * ‖logEmbedding S (Additive.ofMul x)‖ := by
  refine (logHeight₁_le_sum_abs_logEmbedding x).trans ?_
  have h := Finset.sum_le_card_nsmul
    (Finset.univ : Finset ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S))
    (fun i => |logEmbedding S (Additive.ofMul x) i|) ‖logEmbedding S (Additive.ofMul x)‖
    fun i _ => by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (logEmbedding S (Additive.ofMul x)) i
  rwa [Finset.card_univ, nsmul_eq_mul] at h

noncomputable def unitLattice (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    Submodule ℤ (logSpace S) :=
  Submodule.map (logEmbedding S).toIntLinearMap ⊤

theorem mem_unitLattice_iff {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))}
    {z : logSpace S} : z ∈ unitLattice S ↔ ∃ x, logEmbedding S x = z := by
  rw [unitLattice, Submodule.map_top]
  rfl

theorem finite_setOf_logHeight₁_le (B : ℝ) :
    {x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K) |
      logHeight₁ ((x : Kˣ) : K) ≤ B}.Finite := by
  refine Set.Finite.of_finite_image
    (f := fun x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K) =>
      ((x : Kˣ) : K)) ?_ ?_
  · exact (NumberField.finite_setOfPred_logHeight₁_le K B).subset
      (by rintro _ ⟨x, hx, rfl⟩; exact hx)
  · exact Set.injOn_of_injective fun a b h => Subtype.ext (Units.ext h)

open scoped Classical in

theorem unitLattice_inter_ball_finite (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (r : ℝ) :
    ((unitLattice S : Set (logSpace S)) ∩ Metric.closedBall 0 r).Finite := by
  obtain hr | hr := lt_or_ge r 0
  · convert! Set.finite_empty
    rw [Metric.closedBall_eq_empty.mpr hr]
    exact Set.inter_empty _
  refine ((finite_setOf_logHeight₁_le
    ((Fintype.card ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S) : ℝ) * r)).image
      (fun x => logEmbedding S (Additive.ofMul x))).subset ?_
  rintro z ⟨⟨y, -, rfl⟩, hz⟩
  refine ⟨Additive.toMul y, ?_, rfl⟩
  refine (logHeight₁_le_card_mul_norm_logEmbedding (Additive.toMul y)).trans ?_
  have hnorm : ‖logEmbedding S (Additive.ofMul (Additive.toMul y))‖ ≤ r :=
    mem_closedBall_zero_iff.mp hz
  have hcard : (0 : ℝ) ≤ (Fintype.card ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S) : ℝ) :=
    Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_left hnorm hcard

open scoped Classical in
instance instDiscrete_unitLattice
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    DiscreteTopology (unitLattice S) := by
  refine discreteTopology_of_isOpen_singleton_zero ?_
  refine isOpen_singleton_of_finite_mem_nhds 0 (s := Metric.closedBall 0 1) ?_ ?_
  · exact Metric.closedBall_mem_nhds _ (by simp)
  · refine Set.Finite.of_finite_image ?_ (Set.injOn_of_injective Subtype.val_injective)
    convert! unitLattice_inter_ball_finite S 1
    ext z
    refine ⟨?_, fun ⟨h1, h2⟩ => ⟨⟨z, h1⟩, h2, rfl⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact ⟨Subtype.mem y, hy⟩

@[expose] def inlₗ (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    ({w : InfinitePlace K // w ≠ w₀} → ℝ) →ₗ[ℝ] logSpace S where
  toFun a := Sum.elim a 0
  map_add' a b := by funext i; cases i <;> simp
  map_smul' c a := by funext i; cases i <;> simp

@[expose] def inrₗ (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    (↥S → ℝ) →ₗ[ℝ] logSpace S where
  toFun b := Sum.elim 0 b
  map_add' a b := by funext i; cases i <;> simp
  map_smul' c a := by funext i; cases i <;> simp

private theorem inlₗ_mem_span_STV75 (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (a : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
    inlₗ S a ∈ Submodule.span ℝ (unitLattice S : Set (logSpace S)) := by
  have hmap : (inlₗ S) '' (Units.unitLattice K : Set ({w : InfinitePlace K // w ≠ w₀} → ℝ))
      ⊆ (unitLattice S : Set (logSpace S)) := by
    rintro _ ⟨z, ⟨u, -, rfl⟩, rfl⟩
    refine ⟨Additive.ofMul
        ((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unitOfUnits (Additive.toMul u)),
      trivial, ?_⟩
    have h := logEmbedding_unitOfUnits (S := S) (Additive.toMul u)
    exact h
  have hle : Submodule.map (inlₗ S)
        (Submodule.span ℝ (Units.unitLattice K : Set ({w : InfinitePlace K // w ≠ w₀} → ℝ)))
      ≤ Submodule.span ℝ (unitLattice S : Set (logSpace S)) := by
    rw [← Submodule.span_image]
    exact Submodule.span_mono hmap
  rw [NumberField.Units.dirichletUnitTheorem.unitLattice_span_eq_top] at hle
  exact hle ⟨a, trivial, rfl⟩

open scoped Classical in
private theorem inrₗ_single_mem_span_STV75 (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (v₀ : ↥S) :
    inrₗ S (Pi.single v₀ 1) ∈ Submodule.span ℝ (unitLattice S : Set (logSpace S)) := by
  obtain ⟨y, hy0, hy⟩ :=
    Set.exists_mem_unit_finitePlace (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
      ⟨v₀.1, Finset.mem_coe.mpr v₀.2⟩
  set c : ℝ := Real.log (FinitePlace.mk (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    ((y : Kˣ) : K)) with hc
  have hcne : c ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (FinitePlace.pos_iff.mpr (Units.ne_zero _)) hy0
  have hsplit : inrₗ S (Pi.single v₀ c)
      = logEmbedding S (Additive.ofMul y)
        - inlₗ S (fun w => logEmbedding S (Additive.ofMul y) (Sum.inl w)) := by
    funext i
    cases i with
    | inl w =>
      simp only [inrₗ, inlₗ, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Pi.sub_apply,
        Pi.zero_apply, sub_self]
    | inr v =>
      simp only [inrₗ, inlₗ, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, Pi.sub_apply,
        Pi.zero_apply, sub_zero, logEmbedding_apply_inr]
      by_cases hv : v = v₀
      · subst hv; rw [Pi.single_eq_same, hc]
      · rw [Pi.single_eq_of_ne hv,
          hy ⟨v.1, Finset.mem_coe.mpr v.2⟩ (fun h => hv (Subtype.ext (congrArg Subtype.val h))),
          Real.log_one]
  have hmem : logEmbedding S (Additive.ofMul y)
      ∈ Submodule.span ℝ (unitLattice S : Set (logSpace S)) :=
    Submodule.subset_span ⟨Additive.ofMul y, trivial, rfl⟩
  have hdiff : inrₗ S (Pi.single v₀ c)
      ∈ Submodule.span ℝ (unitLattice S : Set (logSpace S)) := by
    rw [hsplit]
    exact Submodule.sub_mem _ hmem (inlₗ_mem_span_STV75 S _)
  have hsm := Submodule.smul_mem _ c⁻¹ hdiff
  rwa [← LinearMap.map_smul, show c⁻¹ • (Pi.single v₀ c : ↥S → ℝ) = Pi.single v₀ 1 by
    rw [← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ hcne]] at hsm

open scoped Classical in

theorem unitLattice_span_eq_top (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    Submodule.span ℝ (unitLattice S : Set (logSpace S)) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have hsplit : f = inlₗ S (fun w => f (Sum.inl w)) + inrₗ S (fun v => f (Sum.inr v)) := by
    funext i; cases i <;> simp [inlₗ, inrₗ]
  have hB : ∀ b : ↥S → ℝ, inrₗ S b ∈ Submodule.span ℝ (unitLattice S : Set (logSpace S)) := by
    intro b
    have hb : b = ∑ v : ↥S, b v • Pi.single v 1 := by
      funext v
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hb, map_sum]
    refine Submodule.sum_mem _ fun v _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (inrₗ_single_mem_span_STV75 S v)
  rw [hsplit]
  exact Submodule.add_mem _ (inlₗ_mem_span_STV75 S _) (hB _)

open scoped Classical in
instance instZLattice_unitLattice (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    IsZLattice ℝ (unitLattice S) where
  span_top := unitLattice_span_eq_top S

open scoped Classical in

noncomputable def regulator (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) : ℝ :=
  ZLattice.covolume (unitLattice S)

open scoped Classical in

@[expose] noncomputable def emptyEquiv :
    ({w : InfinitePlace K // w ≠ w₀} → ℝ)
      ≃L[ℝ] logSpace (∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun a => Sum.elim a 0
      map_add' := fun a b => by funext i; cases i <;> simp
      map_smul' := fun c a => by funext i; cases i <;> simp
      invFun := fun g w => g (Sum.inl w)
      left_inv := fun a => rfl
      right_inv := fun g => by
        funext i
        cases i with
        | inl w => rfl
        | inr v => exact absurd v.2 (Finset.notMem_empty _) }

open scoped Classical in
@[simp] theorem emptyEquiv_apply (a : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
    emptyEquiv a = Sum.elim a 0 := rfl

end NumberField.SUnit

end

end SubspaceVendoredSource75

/- Upstream proof source: DiophantineApproximation.SIntegerLocalization; private names suffixed STV76. -/
section SubspaceVendoredSource76

public section

open IsDedekindDomain
open scoped nonZeroDivisors

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))

def _root_.Set.integerSubmonoid : Submonoid (𝓞 K) where
  carrier := {a | a ≠ 0 ∧ ∀ v ∉ S, a ∉ v.asIdeal}
  mul_mem' := by
    rintro a b ⟨ha0, ha⟩ ⟨hb0, hb⟩
    exact ⟨mul_ne_zero ha0 hb0, fun v hv hmem ↦
      (v.isPrime.mem_or_mem hmem).elim (ha v hv) (hb v hv)⟩
  one_mem' := ⟨one_ne_zero, fun v _ h ↦ v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)⟩

variable {S}

private noncomputable def ord_STV76 (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) : ℤ :=
  Multiplicative.toAdd (v.valuationOfNeZero x)

private theorem ord_mul_STV76 (v : HeightOneSpectrum (𝓞 K)) (x y : Kˣ) :
    ord_STV76 v (x * y) = ord_STV76 v x + ord_STV76 v y := by
  simp only [ord_STV76, map_mul]
  rfl

private theorem ord_pow_STV76 (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) (n : ℕ) :
    ord_STV76 v (x ^ n) = n * ord_STV76 v x := by
  simp only [ord_STV76, map_pow]
  simp

private theorem valuation_le_one_iff_ord_STV76 (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    v.valuation K (x : K) ≤ 1 ↔ ord_STV76 v x ≤ 0 := by
  rw [← v.valuationOfNeZero_eq x, ← WithZero.coe_one, WithZero.coe_le_coe]
  rfl

private theorem valuation_eq_one_iff_ord_STV76 (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    v.valuation K (x : K) = 1 ↔ ord_STV76 v x = 0 := by
  rw [← v.valuationOfNeZero_eq x, ← WithZero.coe_one, WithZero.coe_inj]
  rfl

private theorem valuation_lt_one_iff_ord_STV76 (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    v.valuation K (x : K) < 1 ↔ ord_STV76 v x < 0 := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, valuation_le_one_iff_ord_STV76,
    ne_eq, ne_eq, valuation_eq_one_iff_ord_STV76]

variable (S)

theorem exists_mem_integerSubmonoid (hS : S.Finite) {z : K} (hz : ∀ v ∉ S, v.valuation K z ≤ 1) :
    ∃ m : 𝓞 K, m ∈ S.integerSubmonoid ∧
      ∃ a : 𝓞 K, z * algebraMap (𝓞 K) K m = algebraMap (𝓞 K) K a := by
  classical
  rcases eq_or_ne z 0 with rfl | hz0
  · exact ⟨1, one_mem _, 0, by simp⟩
  choose π hπ0 hπ using exists_mem_asIdeal_iff_eq (K := K)
  have hπK : ∀ v, algebraMap (𝓞 K) K (π v) ≠ 0 := fun v ↦ by
    simpa using (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr (hπ0 v)
  set T := hS.toFinset with hT
  set k : HeightOneSpectrum (𝓞 K) → ℕ := fun v ↦ (ord_STV76 v (Units.mk0 z hz0)).toNat with hk
  set m : 𝓞 K := ∏ v ∈ T, π v ^ k v with hm
  have hprod : ∀ (U : Finset (HeightOneSpectrum (𝓞 K))) (w : HeightOneSpectrum (𝓞 K)),
      w ∉ U → (∏ v ∈ U, π v ^ k v) ∉ w.asIdeal := by
    intro U w hw
    have : (∏ v ∈ U, π v ^ k v) ∈ Ideal.primeCompl w.asIdeal :=
      Submonoid.prod_mem _ fun v hv ↦
        pow_mem (show π v ∉ w.asIdeal from fun h ↦ hw ((hπ v w).mp h ▸ hv)) _
    exact this
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero _ (hπ0 v)
  have hmS : ∀ w ∉ S, m ∉ w.asIdeal := fun w hw ↦ hprod T w (by simpa [hT] using hw)
  refine ⟨m, ⟨hm0, hmS⟩, ?_⟩
  have hint : ∀ w : HeightOneSpectrum (𝓞 K),
      w.valuation K (z * algebraMap (𝓞 K) K m) ≤ 1 := fun w ↦ ?_
  · obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K
      (z * algebraMap (𝓞 K) K m) hint
    exact ⟨a, ha.symm⟩
  by_cases hwS : w ∈ S
  · have hwT : w ∈ T := by simpa [hT] using hwS
    set m' : 𝓞 K := ∏ v ∈ T.erase w, π v ^ k v with hm'
    have hm'mem : m' ∉ w.asIdeal := hprod _ w (Finset.notMem_erase w T)
    have hm'0 : m' ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero _ (hπ0 v)
    have hm'K : algebraMap (𝓞 K) K m' ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr hm'0
    have hsplit : π w ^ k w * m' = m := Finset.mul_prod_erase T (fun v ↦ π v ^ k v) hwT
    set uz := Units.mk0 z hz0
    set up := Units.mk0 (algebraMap (𝓞 K) K (π w)) (hπK w)
    set um' := Units.mk0 (algebraMap (𝓞 K) K m') hm'K
    have hcast : z * algebraMap (𝓞 K) K m = ((uz * up ^ k w * um' : Kˣ) : K) := by
      rw [← hsplit]
      push_cast [Units.val_mul, Units.val_pow_eq_pow_val]
      simp only [uz, up, um', Units.val_mk0]
      ring
    rw [hcast, valuation_le_one_iff_ord_STV76, ord_mul_STV76, ord_mul_STV76, ord_pow_STV76]
    have hup : ord_STV76 w up ≤ -1 := by
      have h1 : w.valuation K ((up : Kˣ) : K) < 1 := by
        simp only [up, Units.val_mk0]
        exact (HeightOneSpectrum.valuation_lt_one_iff_mem (K := K) w (π w)).mpr ((hπ w w).mpr rfl)
      rw [valuation_lt_one_iff_ord_STV76] at h1
      omega
    have hum' : ord_STV76 w um' = 0 := by
      rw [← valuation_eq_one_iff_ord_STV76]
      simpa [um'] using (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) w).mpr hm'mem
    have hkz : ord_STV76 w uz ≤ (k w : ℤ) := by
      simp only [hk, uz]
      exact Int.self_le_toNat _
    have := mul_le_mul_of_nonneg_left hup (Int.natCast_nonneg (k w))
    omega
  · rw [map_mul, (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) w).mpr (hmS w hwS),
      mul_one]
    exact hz w hwS

theorem coe_algebraMap_integer (a : 𝓞 K) :
    ((algebraMap (𝓞 K) ↥(S.integer K) a : ↥(S.integer K)) : K) = algebraMap (𝓞 K) K a := rfl

theorem isUnit_algebraMap_integer {a : 𝓞 K} (ha : a ∈ S.integerSubmonoid) :
    IsUnit (algebraMap (𝓞 K) ↥(S.integer K) a) := by
  have h0 : algebraMap (𝓞 K) K a ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr ha.1
  have hinv : (algebraMap (𝓞 K) K a)⁻¹ ∈ S.integer K := fun v hv ↦ by
    rw [map_inv₀, (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) v).mpr (ha.2 v hv),
      inv_one]
  exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (by
    simpa [coe_algebraMap_integer] using mul_inv_cancel₀ h0))

theorem isLocalization_integer (hS : S.Finite) :
    IsLocalization S.integerSubmonoid ↥(S.integer K) := by
  refine (_root_.isLocalization_iff _ _).mpr ⟨fun m ↦ isUnit_algebraMap_integer S m.2, fun z ↦ ?_,
    ?_⟩
  · obtain ⟨m, hm, a, ha⟩ := exists_mem_integerSubmonoid S hS (z := (z : K)) z.2
    exact ⟨⟨a, ⟨m, hm⟩⟩, Subtype.ext (by simpa [coe_algebraMap_integer] using ha)⟩
  · intro x y h
    refine ⟨1, congrArg _ (FaithfulSMul.algebraMap_injective (𝓞 K) K ?_)⟩
    simpa [coe_algebraMap_integer] using congrArg (fun t : ↥(S.integer K) ↦ (t : K)) h

theorem finite_setOf_mem_asIdeal {g : 𝓞 K} (hg : g ≠ 0) :
    {w : HeightOneSpectrum (𝓞 K) | g ∈ w.asIdeal}.Finite := by
  have h : {w : HeightOneSpectrum (𝓞 K) | g ∈ w.asIdeal}
      = {w : HeightOneSpectrum (𝓞 K) | w.asIdeal ∣ Ideal.span {g}} := by
    ext w
    simp only [Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
  rw [h]
  exact Ideal.finite_factors (by simpa using hg)

theorem exists_finite_superset_isPrincipalIdealRing (S : Set (HeightOneSpectrum (𝓞 K)))
    (hS : S.Finite) :
    ∃ S' : Set (HeightOneSpectrum (𝓞 K)), S ⊆ S' ∧ S'.Finite ∧
      IsPrincipalIdealRing ↥(S'.integer K) := by
  classical
  choose I hI using (ClassGroup.mk0_surjective (R := 𝓞 K))
  have hIne : ∀ c : ClassGroup (𝓞 K), (I c : Ideal (𝓞 K)) ≠ ⊥ := fun c ↦
    nonZeroDivisors.ne_zero (I c).2
  choose g hgmem hgne using fun c : ClassGroup (𝓞 K) ↦
    Submodule.exists_mem_ne_zero_of_ne_bot (p := (I c : Ideal (𝓞 K))) (hIne c)
  set T : Set (HeightOneSpectrum (𝓞 K)) :=
    ⋃ c : ClassGroup (𝓞 K), {w | g c ∈ w.asIdeal} with hT
  have hTfin : T.Finite := Set.finite_iUnion fun c ↦ finite_setOf_mem_asIdeal (hgne c)
  set S' : Set (HeightOneSpectrum (𝓞 K)) := S ∪ T with hS'def
  have hS'fin : S'.Finite := hS.union hTfin
  refine ⟨S', Set.subset_union_left, hS'fin, ?_⟩
  have := isLocalization_integer S' hS'fin
  set f := algebraMap (𝓞 K) ↥(S'.integer K) with hf
  have hgM : ∀ c, g c ∈ S'.integerSubmonoid := fun c ↦
    ⟨hgne c, fun w hw hmem ↦ hw (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨c, hmem⟩))⟩
  have hmapI : ∀ c, Ideal.map f (I c : Ideal (𝓞 K)) = ⊤ := fun c ↦
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem f (hgmem c))
      (isUnit_algebraMap_integer S' (hgM c))
  constructor
  intro 𝔞
  rcases eq_or_ne 𝔞 ⊥ with rfl | h𝔞
  · exact ⟨0, by simp⟩
  obtain ⟨z, hz𝔞, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := 𝔞) h𝔞
  obtain ⟨⟨a, m⟩, hzm⟩ := IsLocalization.surj (M := S'.integerSubmonoid) z
  set J := 𝔞.under (𝓞 K) with hJdef
  have haJ : a ∈ J := by
    rw [hJdef, Ideal.mem_under, ← hzm]
    exact Ideal.mul_mem_right _ _ hz𝔞
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at hzm
    exact hz0 ((mul_eq_zero.mp hzm).resolve_right
      (IsUnit.ne_zero (IsLocalization.map_units ↥(S'.integer K) m)))
  have hJne : J ≠ ⊥ := fun h ↦ ha0 (by simpa [h] using haJ)
  have hJmem : J ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hJne
  set c := (ClassGroup.mk0 (⟨J, hJmem⟩ : (Ideal (𝓞 K))⁰))⁻¹ with hc
  have hprin : (J * (I c : Ideal (𝓞 K))).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (Submonoid.mul_mem _ hJmem (I c).2)]
    have he : (⟨J * (I c : Ideal (𝓞 K)), Submonoid.mul_mem _ hJmem (I c).2⟩ :
        (Ideal (𝓞 K))⁰) = (⟨J, hJmem⟩ : (Ideal (𝓞 K))⁰) * I c := rfl
    rw [he, map_mul, hI c, hc, mul_inv_cancel]
  obtain ⟨b, hb⟩ := hprin
  refine ⟨⟨f b, ?_⟩⟩
  calc 𝔞 = Ideal.map f J := (IsLocalization.map_under (M := S'.integerSubmonoid) _ 𝔞).symm
    _ = Ideal.map f J * ⊤ := (Ideal.mul_top _).symm
    _ = Ideal.map f J * Ideal.map f (I c : Ideal (𝓞 K)) := by rw [hmapI c]
    _ = Ideal.map f (J * (I c : Ideal (𝓞 K))) := (Ideal.map_mul f _ _).symm
    _ = Ideal.map f (Ideal.span {b}) := by rw [hb]
    _ = _ := by rw [Ideal.map_span, Set.image_singleton]

end NumberField

end

end SubspaceVendoredSource76

/- Upstream proof source: DiophantineApproximation.SAdicHeight; private names suffixed STV77. -/
section SubspaceVendoredSource77

public section

open Height IsDedekindDomain
open scoped nonZeroDivisors

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]

theorem FinitePlace.hasFiniteMulSupport_iSup {x : ι → K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport fun v : FinitePlace K ↦ ⨆ i, v (x i) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  refine Set.Finite.subset (Set.Finite.biUnion (s := {i | x i ≠ 0}) (Set.toFinite _)
    (fun i hi ↦ FinitePlace.hasFiniteMulSupport (K := K) hi)) ?_
  intro v hv
  by_contra hcon
  simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hcon
  refine hv (le_antisymm (Real.iSup_le (fun i ↦ ?_) zero_le_one) ?_)
  · rcases eq_or_ne (x i) 0 with h | h
    · simp [h]
    · exact le_of_eq (hcon i h)
  · exact Finite.le_ciSup_of_le i₀ (le_of_eq (hcon i₀ hi₀).symm)

variable (S : Finset (HeightOneSpectrum (𝓞 K)))

omit [Finite ι] in

theorem iSup_mk_le_one {x : ι → K} (hxS : ∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    (⨆ i, FinitePlace.mk v (x i)) ≤ 1 :=
  Real.iSup_le (fun i ↦ (FinitePlace.mk_apply_le_one_iff v (x i)).mpr (hxS i v (by simpa using hv)))
    zero_le_one

omit [Finite ι] in

def _root_.Set.IsPrimitive (S : Set (HeightOneSpectrum (𝓞 K))) (x : ι → K) : Prop :=
  (∀ i, x i ∈ S.integer K) ∧ (1 : K) ∈ Submodule.span ↥(S.integer K) (Set.range x)

omit [Finite ι] in

theorem _root_.Set.isPrimitive_iff [Fintype ι] (S : Set (HeightOneSpectrum (𝓞 K))) (x : ι → K) :
    S.IsPrimitive x ↔ (∀ i, x i ∈ S.integer K) ∧
      ∃ c : ι → K, (∀ i, c i ∈ S.integer K) ∧ ∑ i, c i * x i = 1 := by
  refine and_congr_right fun _ ↦ ?_
  rw [Submodule.mem_span_range_iff_exists_fun ↥(S.integer K)]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun i ↦ (c i : K), fun i ↦ (c i).2, by simpa [Algebra.smul_def] using hc⟩
  · rintro ⟨c, hcmem, hc⟩
    exact ⟨fun i ↦ ⟨c i, hcmem i⟩, by simpa [Algebra.smul_def] using hc⟩

theorem iSup_mk_eq_one_of_isPrimitive {x : ι → K}
    (hprim : (S : Set (HeightOneSpectrum (𝓞 K))).IsPrimitive x)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    (⨆ i, FinitePlace.mk v (x i)) = 1 := by
  let _i : Fintype ι := Fintype.ofFinite ι
  obtain ⟨hxS, c, hcS, hc⟩ := (Set.isPrimitive_iff _ x).mp hprim
  have hι : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    simp at hc
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  refine le_antisymm (iSup_mk_le_one S hxS hv) ?_
  have hna : IsNonarchimedean (FinitePlace.mk v : K → ℝ) := map_add_le_max _
  have h1 : (1 : ℝ) = FinitePlace.mk v (∑ i, c i * x i) := by rw [hc, map_one]
  obtain ⟨i, -, hi⟩ := hna.finset_image_add_of_nonempty (g := fun i ↦ c i * x i) hne
  rw [← h1] at hi
  refine hi.trans ?_
  rw [map_mul]
  refine le_trans (mul_le_of_le_one_left (apply_nonneg _ _)
    ((FinitePlace.mk_apply_le_one_iff v (c i)).mpr (hcS i v (by simpa using hv)))) ?_
  exact Finite.le_ciSup_of_le i le_rfl

theorem exists_isPrimitive_mul (S : Set (HeightOneSpectrum (𝓞 K)))
    [IsPrincipalIdealRing ↥(S.integer K)] {x : ι → K} (hx : x ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ S.IsPrimitive fun i ↦ c * x i := by
  classical
  let _i : Fintype ι := Fintype.ofFinite ι
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (𝓞 K)⁰ (Finset.univ : Finset ι) x
  set d : K := algebraMap (𝓞 K) K (b : 𝓞 K) with hd
  have hd0 : d ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr
      (nonZeroDivisors.ne_zero b.2)
  have hy : ∀ i, d * x i ∈ S.integer K := fun i ↦ by
    obtain ⟨a, ha⟩ := hb i (Finset.mem_univ i)
    have hdx : d * x i = algebraMap (𝓞 K) K a := by rw [ha, hd, Algebra.smul_def]
    rw [hdx]
    exact Subalgebra.algebraMap_mem _ a
  set Y : ι → ↥(S.integer K) := fun i ↦ ⟨d * x i, hy i⟩ with hY
  obtain ⟨g, hg⟩ := Submodule.IsPrincipal.principal (Ideal.span (Set.range Y))
  have hY0 : Y i₀ ≠ 0 := fun h ↦
    mul_ne_zero hd0 hi₀ (by simpa [hY] using congrArg (fun t : ↥(S.integer K) ↦ (t : K)) h)
  have hgmem : Y i₀ ∈ Ideal.span (Set.range Y) := Submodule.subset_span ⟨i₀, rfl⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [hg, Submodule.span_singleton_eq_bot.mpr rfl] at hgmem
    exact hY0 hgmem
  have hgK : (g : K) ≠ 0 := fun h ↦ hg0 (Subtype.ext h)
  refine ⟨(g : K)⁻¹ * d, mul_ne_zero (inv_ne_zero hgK) hd0, (Set.isPrimitive_iff _ _).mpr ⟨?_, ?_⟩⟩
  · intro i
    have hmem : Y i ∈ (↥(S.integer K) ∙ g) := by
      rw [← hg]; exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have haK : (g : K) * (a : K) = d * x i := by
      simpa [hY, Algebra.smul_def, mul_comm] using congrArg (fun t : ↥(S.integer K) ↦ (t : K)) ha
    have hval : (g : K)⁻¹ * d * x i = (a : K) := by
      have hassoc : (g : K)⁻¹ * d * x i = (g : K)⁻¹ * (d * x i) := by ring
      rw [hassoc, ← haK, ← mul_assoc, inv_mul_cancel₀ hgK, one_mul]
    rw [hval]
    exact a.2
  · have hgspan : g ∈ Ideal.span (Set.range Y) := by
      rw [hg]; exact Submodule.mem_span_singleton_self g
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ↥(S.integer K)).mp hgspan
    refine ⟨fun i ↦ (c i : K), fun i ↦ (c i).2, ?_⟩
    have hcK : ∑ i, (c i : K) * (d * x i) = (g : K) := by
      have := congrArg (fun t : ↥(S.integer K) ↦ (t : K)) hc
      simpa [hY, Algebra.smul_def] using this
    calc ∑ i, (c i : K) * ((g : K)⁻¹ * d * x i)
        = (g : K)⁻¹ * ∑ i, (c i : K) * (d * x i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 1 := by rw [hcK, inv_mul_cancel₀ hgK]

end NumberField

end

end SubspaceVendoredSource77

/- Upstream proof source: DiophantineApproximation.GlobalBound; private names suffixed STV78. -/
section SubspaceVendoredSource78

@[expose] public section

open Height

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem FinitePlace.hasFiniteMulSupport_max_one' (x : K) :
    Function.HasFiniteMulSupport fun v : FinitePlace K ↦ max (v x) 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [map_zero, max_eq_right zero_le_one]
    exact Function.hasFiniteMulSupport_one
  · exact FinitePlace.hasFiniteMulSupport_max_one hx

theorem one_le_of_forall_apply_le
    {y : K} (hy : y ≠ 0) {γ : Type*} [Finite γ] {x : γ → K} (hx : x ≠ 0)
    {ι : Type*} [Fintype ι] (β : ι → K) (e : ι → ℕ)
    {C : ℝ} (hC : 1 ≤ C)
    {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    {s : InfinitePlace K → ℝ} {t : FinitePlace K → ℝ}
    (hs0 : ∀ v, 0 ≤ s v)
    (hs1 : ∀ v ∉ Sinf, s v = 1) (ht1 : ∀ v ∉ Sfin, t v = 1)
    (hinf : ∀ v : InfinitePlace K,
      v y ≤ C * (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * s v)
    (hfin : ∀ v : FinitePlace K,
      v y ≤ (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * t v) :
    1 ≤ C ^ totalWeight K * mulHeight x * (∏ i, mulHeight₁ (β i) ^ e i)
      * ((∏ v ∈ Sinf, s v ^ v.mult) * ∏ v ∈ Sfin, t v) := by
  have hsup : ∀ v : AbsoluteValue K ℝ, 0 ≤ ⨆ i, v (x i) :=
    fun v ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hmax : ∀ (v : AbsoluteValue K ℝ) (i : ι), (0 : ℝ) ≤ max (v (β i)) 1 :=
    fun v i ↦ le_trans zero_le_one (le_max_right _ _)
  have hprodmax : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ∏ i, max (v (β i)) 1 ^ e i :=
    fun v ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hmax v i) _

  have hInf : (∏ v : InfinitePlace K, v y ^ v.mult)
      ≤ C ^ totalWeight K * (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
        * (∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i)
        * ∏ v ∈ Sinf, s v ^ v.mult := by
    calc (∏ v : InfinitePlace K, v y ^ v.mult)
        ≤ ∏ v : InfinitePlace K,
            (C * (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * s v) ^ v.mult :=
          Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (v.1.nonneg _) _)
            fun v _ ↦ pow_le_pow_left₀ (v.1.nonneg _) (hinf v) _
      _ = (∏ _v : InfinitePlace K, C ^ _v.mult)
            * (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
            * (∏ v : InfinitePlace K, (∏ i, max (v (β i)) 1 ^ e i) ^ v.mult)
            * ∏ v : InfinitePlace K, s v ^ v.mult := by
          simp only [mul_pow]
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = C ^ totalWeight K * (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
            * (∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i)
            * ∏ v ∈ Sinf, s v ^ v.mult := by
          congr 1
          · congr 1
            · congr 1
              · rw [Finset.prod_pow_eq_pow_sum, ← totalWeight_eq_sum_mult]
            · calc ∏ v : InfinitePlace K, (∏ i, max (v (β i)) 1 ^ e i) ^ v.mult
                  = ∏ v : InfinitePlace K, ∏ i, (max (v (β i)) 1 ^ v.mult) ^ e i := by
                    refine Finset.prod_congr rfl fun v _ ↦ ?_
                    rw [← Finset.prod_pow]
                    exact Finset.prod_congr rfl fun i _ ↦ by
                      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
                _ = ∏ i, ∏ v : InfinitePlace K, (max (v (β i)) 1 ^ v.mult) ^ e i :=
                    Finset.prod_comm
                _ = ∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i :=
                    Finset.prod_congr rfl fun i _ ↦ Finset.prod_pow _ _ _
          · exact (Finset.prod_subset (Finset.subset_univ Sinf)
              fun v _ hv ↦ by rw [hs1 v hv, one_pow]).symm

  have hfsup : Function.HasFiniteMulSupport fun v : FinitePlace K ↦ ⨆ i, v (x i) :=
    FinitePlace.hasFiniteMulSupport_iSup hx
  have hfmax : ∀ i, Function.HasFiniteMulSupport fun v : FinitePlace K ↦ max (v (β i)) 1 ^ e i :=
    fun i ↦ Set.Finite.subset (FinitePlace.hasFiniteMulSupport_max_one' (β i)) fun v hv ↦ by
      simp only [Function.mem_mulSupport] at hv ⊢
      exact fun h ↦ hv (by rw [h, one_pow])
  have hfprod : Function.HasFiniteMulSupport
      fun v : FinitePlace K ↦ ∏ i, max (v (β i)) 1 ^ e i :=
    Set.Finite.subset ((Finset.univ : Finset ι).finite_toSet.biUnion fun i _ ↦ hfmax i)
      (Finset.mulSupport_prod Finset.univ _)
  have hmulsupp : ∀ {f g : FinitePlace K → ℝ}, Function.HasFiniteMulSupport f →
      Function.HasFiniteMulSupport g → Function.HasFiniteMulSupport fun v ↦ f v * g v :=
    fun {f g} hf hg ↦ Set.Finite.subset (Set.Finite.union hf hg) (Function.mulSupport_mul f g)
  have hft : Function.HasFiniteMulSupport t :=
    Set.Finite.subset Sfin.finite_toSet fun v hv ↦ by
      by_contra hmem
      exact hv (ht1 v hmem)
  have hFin : (∏ᶠ v : FinitePlace K, v y)
      ≤ (∏ᶠ v : FinitePlace K, ⨆ i, v (x i))
        * (∏ i, (∏ᶠ v : FinitePlace K, max (v (β i)) 1) ^ e i)
        * ∏ v ∈ Sfin, t v := by
    calc (∏ᶠ v : FinitePlace K, v y)
        ≤ ∏ᶠ v : FinitePlace K, (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * t v :=
          finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hy) (fun v ↦ v.1.nonneg _)
            (hmulsupp (hmulsupp hfsup hfprod) hft) hfin
      _ = (∏ᶠ v : FinitePlace K, ⨆ i, v (x i))
            * (∏ᶠ v : FinitePlace K, ∏ i, max (v (β i)) 1 ^ e i)
            * ∏ᶠ v : FinitePlace K, t v := by
          rw [finprod_mul_distrib (hmulsupp hfsup hfprod) hft,
            finprod_mul_distrib hfsup hfprod]
      _ = (∏ᶠ v : FinitePlace K, ⨆ i, v (x i))
            * (∏ i, (∏ᶠ v : FinitePlace K, max (v (β i)) 1) ^ e i)
            * ∏ v ∈ Sfin, t v := by
          congr 1
          · congr 1
            rw [finprod_prod_comm _ _ fun i _ ↦ hfmax i]
            exact Finset.prod_congr rfl fun i _ ↦
              (finprod_pow (FinitePlace.hasFiniteMulSupport_max_one' (β i)) (e i)).symm
          · exact finprod_eq_prod_of_mulSupport_subset t fun v hv ↦ by
              by_contra hmem
              exact hv (ht1 v hmem)

  have hInf0 : (0 : ℝ) ≤ C ^ totalWeight K * (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
      * (∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i)
      * ∏ v ∈ Sinf, s v ^ v.mult := by
    have h1 : (0 : ℝ) ≤ C ^ totalWeight K := pow_nonneg (le_trans zero_le_one hC) _
    have h2 : (0 : ℝ) ≤ ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult :=
      Finset.prod_nonneg fun v _ ↦ pow_nonneg (hsup v.1) _
    have h3 : (0 : ℝ) ≤ ∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i :=
      Finset.prod_nonneg fun i _ ↦ pow_nonneg
        (Finset.prod_nonneg fun v _ ↦ pow_nonneg (hmax v.1 i) _) _
    have h4 : (0 : ℝ) ≤ ∏ v ∈ Sinf, s v ^ v.mult :=
      Finset.prod_nonneg fun v _ ↦ pow_nonneg (hs0 v) _
    positivity
  calc (1 : ℝ) = (∏ v : InfinitePlace K, v y ^ v.mult) * ∏ᶠ v : FinitePlace K, v y :=
        (prod_abs_eq_one hy).symm
    _ ≤ (C ^ totalWeight K * (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
          * (∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i)
          * ∏ v ∈ Sinf, s v ^ v.mult)
        * ((∏ᶠ v : FinitePlace K, ⨆ i, v (x i))
          * (∏ i, (∏ᶠ v : FinitePlace K, max (v (β i)) 1) ^ e i)
          * ∏ v ∈ Sfin, t v) :=
        mul_le_mul hInf hFin (finprod_nonneg fun v ↦ v.1.nonneg _) hInf0
    _ = C ^ totalWeight K * mulHeight x * (∏ i, mulHeight₁ (β i) ^ e i)
          * ((∏ v ∈ Sinf, s v ^ v.mult) * ∏ v ∈ Sfin, t v) := by
        have hxsplit : (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
            * ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) = mulHeight x := (mulHeight_eq hx).symm
        have hβsplit : (∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i)
            * ∏ i, (∏ᶠ v : FinitePlace K, max (v (β i)) 1) ^ e i
              = ∏ i, mulHeight₁ (β i) ^ e i := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ ↦ by rw [mulHeight₁_eq, mul_pow]
        rw [← hxsplit, ← hβsplit]
        ring

def sPlaceAbsValue {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    (a : ↥Sinf ⊕ ↥Sfin) : AbsoluteValue K ℝ :=
  a.elim (fun v : ↥Sinf ↦ (v : InfinitePlace K).1) fun v : ↥Sfin ↦ (v : FinitePlace K).1

@[simp]
theorem sPlaceAbsValue_inl {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    (v : ↥Sinf) :
    (sPlaceAbsValue (Sfin := Sfin) (Sum.inl v)) = (v : InfinitePlace K).1 := rfl

@[simp]
theorem sPlaceAbsValue_inr {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    (v : ↥Sfin) :
    (sPlaceAbsValue (Sinf := Sinf) (Sum.inr v)) = (v : FinitePlace K).1 := rfl

noncomputable def sPlaceWeight {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    (a : ↥Sinf ⊕ ↥Sfin) : ℕ :=
  a.elim (fun v : ↥Sinf ↦ (v : InfinitePlace K).mult) fun _ : ↥Sfin ↦ 1

@[simp]
theorem sPlaceWeight_inl {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    (v : ↥Sinf) :
    (sPlaceWeight (Sfin := Sfin) (Sum.inl v)) = (v : InfinitePlace K).mult := rfl

@[simp]
theorem sPlaceWeight_inr {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    (v : ↥Sfin) : (sPlaceWeight (Sinf := Sinf) (Sum.inr v)) = 1 := rfl

end NumberField

end

end SubspaceVendoredSource78

/- Upstream proof source: DiophantineApproximation.RothLocalBound; private names suffixed STV79. -/
section SubspaceVendoredSource79

@[expose] public section

namespace MvPolynomial

variable {σ : Type*} [Fintype σ] {K F : Type*} [Field K] [Field F] [Algebra K F]

end MvPolynomial

end

end SubspaceVendoredSource79

/- Upstream proof source: DiophantineApproximation.RothKeyInequality; private names suffixed STV80. -/
section SubspaceVendoredSource80

@[expose] public section

open Height MvPolynomial

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [Algebra K F]

noncomputable def localApprox (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) (α : AbsoluteValue K ℝ → F)
    (a : ↥Sinf ⊕ ↥Sfin) (β : K) : ℝ :=
  min 1 (w (sPlaceAbsValue a) (algebraMap K F β - α (sPlaceAbsValue a))) ^ sPlaceWeight a

end NumberField

end

end SubspaceVendoredSource80

/- Upstream proof source: DiophantineApproximation.RothTheorem; private names suffixed STV81. -/
section SubspaceVendoredSource81

@[expose] public section

open Height MvPolynomial Module

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

noncomputable def rothEps (κ : ℝ) : ℝ := (1 / 2 - 1 / κ) / 16

noncomputable def rothClassSize (κ : ℝ) (s : ℕ) : ℕ := ⌈2 * (s : ℝ) / (1 / 2 - 1 / κ)⌉₊ + 1

noncomputable def rothChainLength (κ : ℝ) (s r : ℕ) : ℕ :=
  ⌈Real.log (2 * (r : ℝ) * s + 1) / (6 * rothEps κ ^ 2)⌉₊

noncomputable def rothRatio (κ : ℝ) (s r : ℕ) : ℝ := 2 / rothEps κ ^ 2 ^ rothChainLength κ s r

noncomputable def rothDelta (κ : ℝ) (s r : ℕ) (rF : ℝ) : ℝ :=
  min (rothEps κ ^ 2 ^ rothChainLength κ s r / (12 * ((rothChainLength κ s r : ℝ) + 1)))
    ((κ * (1 - (s : ℝ) / rothClassSize κ s) * (1 / 2 - 4 * rothEps κ) - 1)
      / (2 * (8 * rF * s + 8)))

noncomputable def rothThreshold (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (α : AbsoluteValue K ℝ → F) (κ : ℝ) : ℝ :=
  (totalWeight K : ℝ) * (1 + ∑ a : ↥Sinf ⊕ ↥Sfin, absLogHeight₁ (α (sPlaceAbsValue a)))
    / rothDelta κ (Sinf.card + Sfin.card) (finrank K F) (finrank ℚ F)

end NumberField

end

end SubspaceVendoredSource81

/- Upstream proof source: DiophantineApproximation.RothInfinity; private names suffixed STV82. -/
section SubspaceVendoredSource82

@[expose] public section

open Height OnePoint

namespace AbsoluteValue

variable {F : Type*} [Field F] (W : AbsoluteValue F ℝ)

noncomputable def onePointApprox : OnePoint F → F → ℝ
  | ∞, β => (max 1 (W β))⁻¹
  | (a : F), β => min 1 (W (β - a))

@[simp] theorem onePointApprox_infty (β : F) :
    W.onePointApprox ∞ β = (max 1 (W β))⁻¹ := rfl

@[simp] theorem onePointApprox_coe (a β : F) :
    W.onePointApprox (a : OnePoint F) β = min 1 (W (β - a)) := rfl

def onePointMobius (c : F) : OnePoint F → F
  | ∞ => 0
  | (a : F) => (a - c)⁻¹

@[simp] theorem onePointMobius_infty (c : F) : onePointMobius c (∞ : OnePoint F) = 0 := rfl

@[simp] theorem onePointMobius_coe (c a : F) :
    onePointMobius c (a : OnePoint F) = (a - c)⁻¹ := rfl

noncomputable def mobiusConst (c : F) : OnePoint F → ℝ
  | ∞ => 1 + W c
  | (a : F) => max (2 / W (a - c) ^ 2) (2 / min 1 (W (a - c)))

@[simp] theorem mobiusConst_infty (c : F) : W.mobiusConst c (∞ : OnePoint F) = 1 + W c := rfl

@[simp] theorem mobiusConst_coe (c a : F) :
    W.mobiusConst c (a : OnePoint F) = max (2 / W (a - c) ^ 2) (2 / min 1 (W (a - c))) := rfl

end AbsoluteValue

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

open AbsoluteValue

end NumberField

end

end SubspaceVendoredSource82

/- Upstream proof source: DiophantineApproximation.ProjectiveTarget; private names suffixed STV83. -/
section SubspaceVendoredSource83

@[expose] public section

open OnePoint

namespace OnePoint

variable {F : Type*} [Field F]

open scoped Classical in

noncomputable def formRoot (a b : F) : OnePoint F :=
  if b = 0 then ∞ else ((-(a / b) : F) : OnePoint F)

end OnePoint

namespace AbsoluteValue

variable {F : Type*} [Field F] (W : AbsoluteValue F ℝ)

open scoped Classical in

noncomputable def formConst (a b : F) : ℝ :=
  if b = 0 then (W a)⁻¹ else (2 + 2 * W (a / b)) / W b

end AbsoluteValue

end

end SubspaceVendoredSource83

/- Upstream proof source: DiophantineApproximation.ApproxProd; private names suffixed STV84. -/
section SubspaceVendoredSource84

@[expose] public section

open Height Module

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

end Height

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
variable {ι : Type*} [Fintype ι]

noncomputable def approxProd (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (x : ι → K) : ℝ :=
  (∏ v ∈ Sinf, (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)) ^ v.mult) *
    ∏ v ∈ Sfin, ∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)

theorem approxProd_smul (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (x : ι → K) {c : K} (hc : c ≠ 0) :
    approxProd Sinf Sfin w L (c • x) = approxProd Sinf Sfin w L x := by
  have hfac : ∀ (v : AbsoluteValue K ℝ) (W : AbsoluteValue F ℝ), W.LiesOver v →
      (∏ i, W (L v i fun j ↦ algebraMap K F ((c • x) j)) / ⨆ j, v ((c • x) j))
        = ∏ i, W (L v i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) := by
    intro v W hW
    have : W.LiesOver v := hW
    have hcv : 0 < v c := v.pos hc
    have hnum : ∀ i, W (L v i fun j ↦ algebraMap K F ((c • x) j))
        = v c * W (L v i fun j ↦ algebraMap K F (x j)) := by
      intro i
      have harg : (fun j ↦ algebraMap K F ((c • x) j))
          = algebraMap K F c • fun j ↦ algebraMap K F (x j) := by
        funext j
        simp
      rw [harg, map_smul, smul_eq_mul, map_mul,
        AbsoluteValue.apply_algebraMap_of_liesOver (v := v) W c]
    have hden : (⨆ j, v ((c • x) j)) = v c * ⨆ j, v (x j) := by
      have : ∀ j, v ((c • x) j) = v c * v (x j) := fun j ↦ by
        simp [smul_eq_mul, map_mul]
      simp only [this]
      exact Real.mul_iSup_of_nonneg (v.nonneg c) _ |>.symm
    simp only [hnum, hden]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [mul_div_mul_left _ _ hcv.ne']
  rw [approxProd, approxProd]
  congr 1
  · exact Finset.prod_congr rfl fun v hv ↦
      congrArg (fun t : ℝ ↦ t ^ v.mult) (hfac v.1 (w v.1) (hwInf v hv))
  · exact Finset.prod_congr rfl fun v hv ↦ hfac v.1 (w v.1) (hwFin v hv)

end NumberField

end

end SubspaceVendoredSource84

/- Upstream proof source: DiophantineApproximation.FinitePlaceValues; private names suffixed STV85. -/
section SubspaceVendoredSource85

@[expose] public section

open Filter IsDedekindDomain

namespace NumberField.FinitePlace

variable {K : Type*} [Field K] [NumberField K]

theorem apply_eq_mk_maximalIdeal (v : FinitePlace K) (x : K) :
    v x = FinitePlace.mk v.maximalIdeal x := by
  rw [FinitePlace.mk_maximalIdeal]

theorem exists_eq_of_forall_apply_le_one {x : K} (hx : ∀ v : FinitePlace K, v x ≤ 1) :
    ∃ z : 𝓞 K, (z : K) = x := by
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x
    fun P ↦ (FinitePlace.mk_le_one_iff P x).1 (hx _)
  exact ⟨z, hz⟩

private theorem exists_pow_le_STV85 {t : K} {T : Finset (FinitePlace K)} (ht : ∀ v ∈ T, v t < 1)
    {ε : FinitePlace K → ℝ} (hε : ∀ v ∈ T, 0 < ε v) : ∃ m : ℕ, ∀ v ∈ T, v (t ^ m) ≤ ε v := by
  have h : ∀ v ∈ T, ∀ᶠ m : ℕ in atTop, v (t ^ m) ≤ ε v := by
    intro v hv
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (apply_nonneg v t) (ht v hv)
    filter_upwards [this.eventually (ge_mem_nhds (hε v hv))] with m hm
    rwa [map_pow]
  exact ((eventually_all_finset T).2 h).exists

theorem exists_apply_eq_one_forall_apply_lt_one (v₀ : FinitePlace K) (T : Finset (FinitePlace K))
    (hv₀ : v₀ ∉ T) : ∃ t : 𝓞 K, v₀ (t : K) = 1 ∧ ∀ v ∈ T, v (t : K) < 1 := by
  have hp : ∀ v : FinitePlace K, ∃ p : 𝓞 K, v ≠ v₀ →
      p ∈ v.maximalIdeal.asIdeal ∧ p ∉ v₀.maximalIdeal.asIdeal := by
    intro v
    by_cases hv : v = v₀
    · exact ⟨0, fun h ↦ (h hv).elim⟩
    have hle : ¬ v.maximalIdeal.asIdeal ≤ v₀.maximalIdeal.asIdeal := by
      intro hle
      have := v.maximalIdeal.isMaximal.eq_of_le v₀.maximalIdeal.isPrime.ne_top hle
      exact hv (FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext this))
    obtain ⟨p, hp, hp'⟩ := IsConcreteLE.not_le_iff_exists.1 hle
    exact ⟨p, fun _ ↦ ⟨hp, hp'⟩⟩
  choose p hp using hp
  have hne : ∀ v ∈ T, v ≠ v₀ := fun v hv h ↦ hv₀ (h ▸ hv)
  refine ⟨∏ v ∈ T, p v, ?_, fun v hv ↦ ?_⟩
  · rw [apply_eq_mk_maximalIdeal, FinitePlace.mk_eq_one_iff_notMem]
    have := v₀.maximalIdeal.isPrime
    rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨v, hv, hmem⟩
    exact (hp v (hne v hv)).2 hmem
  · rw [apply_eq_mk_maximalIdeal, FinitePlace.mk_lt_one_iff_mem]
    have := v.maximalIdeal.isPrime
    exact Ideal.IsPrime.prod_mem_iff.2 ⟨v, hv, (hp v (hne v hv)).1⟩

theorem exists_apply_eq_one_forall_apply_le (v₀ : FinitePlace K) (T : Finset (FinitePlace K))
    (hv₀ : v₀ ∉ T) {ε : FinitePlace K → ℝ} (hε : ∀ v ∈ T, 0 < ε v) :
    ∃ s : 𝓞 K, v₀ (s : K) = 1 ∧ ∀ v ∈ T, v (s : K) ≤ ε v := by
  obtain ⟨t, ht₀, ht⟩ := exists_apply_eq_one_forall_apply_lt_one v₀ T hv₀
  obtain ⟨m, hm⟩ := exists_pow_le_STV85 ht hε
  exact ⟨t ^ m, by push_cast; rw [map_pow, ht₀, one_pow],
    fun v hv ↦ by push_cast; exact hm v hv⟩

theorem exists_ne_zero_forall_apply_le (T : Finset (FinitePlace K)) {ε : FinitePlace K → ℝ}
    (hε : ∀ v ∈ T, 0 < ε v) : ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ v ∈ T, v (d : K) ≤ ε v := by
  have hp : ∀ v : FinitePlace K, ∃ p : 𝓞 K, p ∈ v.maximalIdeal.asIdeal ∧ p ≠ 0 :=
    fun v ↦ Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
  choose p hp hp0 using hp
  have ht : ∀ v ∈ T, v ((∏ w ∈ T, p w : 𝓞 K) : K) < 1 := by
    intro v hv
    rw [apply_eq_mk_maximalIdeal, FinitePlace.mk_lt_one_iff_mem]
    have := v.maximalIdeal.isPrime
    exact Ideal.IsPrime.prod_mem_iff.2 ⟨v, hv, hp v⟩
  obtain ⟨m, hm⟩ := exists_pow_le_STV85 ht hε
  refine ⟨(∏ w ∈ T, p w) ^ m, pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun w _ ↦ hp0 w),
    fun v hv ↦ ?_⟩
  have := hm v hv
  push_cast at this ⊢
  exact this

theorem apply_sum_le_of_forall_le (v : FinitePlace K) {α : Type*} {s : Finset α} {f : α → K} {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ a ∈ s, v (f a) ≤ R) : v (∑ a ∈ s, f a) ≤ R :=
  Finset.sum_induction f (fun y ↦ v y ≤ R) (fun a b ha hb ↦ (v.add_le a b).trans (max_le ha hb))
    (by simpa using hR) h

theorem apply_le_iSup_of_mem_span (v : FinitePlace K) {m : ℕ} (g : Fin m → 𝓞 K) {t : 𝓞 K}
    (ht : t ∈ Ideal.span (Set.range g)) : v (t : K) ≤ ⨆ k, v (g k : K) := by
  obtain ⟨r, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 ht
  have hbdd : BddAbove (Set.range fun k ↦ v (g k : K)) := Set.finite_range _ |>.bddAbove
  have h0 : 0 ≤ ⨆ k, v (g k : K) := Real.iSup_nonneg fun k ↦ apply_nonneg _ _
  push_cast
  refine apply_sum_le_of_forall_le v h0 fun k _ ↦ ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left (apply_nonneg _ _) (apply_le_one v (r k))).trans
    (le_ciSup hbdd k)

theorem one_lt_absNorm (v : FinitePlace K) :
    (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal

theorem exists_apply_eq_zpow (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    ∃ k : ℤ, v x = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ k := by
  rw [apply_eq_mk_maximalIdeal, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def,
    WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).2 hx)]
  exact ⟨_, by push_cast; rfl⟩

theorem zpow_mem_range (v : FinitePlace K) (k : ℤ) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ k ∈ Set.range v := by
  obtain ⟨π, hπ⟩ := v.maximalIdeal.valuation_exists_uniformizer K
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.zero_ne_coe hπ
  have hv : v π = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-1 : ℤ) := by
    rw [apply_eq_mk_maximalIdeal, FinitePlace.mk_apply, FinitePlace.norm_embedding,
      HeightOneSpectrum.adicAbv_def,
      WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).2 hπ0)]
    rw [hπ, WithZero.log_exp]
    push_cast
    rfl
  refine ⟨π ^ (-k), ?_⟩
  rw [map_zpow₀, hv, ← zpow_mul]
  simp

noncomputable def floorValue (v : FinitePlace K) (r : ℝ) : ℝ :=
  (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
    ⌊Real.logb (Ideal.absNorm v.maximalIdeal.asIdeal) r⌋

theorem floorValue_pos (v : FinitePlace K) (r : ℝ) : 0 < v.floorValue r :=
  zpow_pos (zero_lt_one.trans v.one_lt_absNorm) _

theorem floorValue_le (v : FinitePlace K) {r : ℝ} (hr : 0 < r) : v.floorValue r ≤ r := by
  have hN := v.one_lt_absNorm
  unfold floorValue
  rw [← Real.rpow_intCast]
  calc _ ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
        Real.logb (Ideal.absNorm v.maximalIdeal.asIdeal) r :=
        Real.rpow_le_rpow_of_exponent_le hN.le (Int.floor_le _)
    _ = r := Real.rpow_logb (by linarith) hN.ne' hr

theorem lt_mul_floorValue (v : FinitePlace K) {r : ℝ} (hr : 0 < r) :
    r < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) * v.floorValue r := by
  have hN := v.one_lt_absNorm
  unfold floorValue
  rw [← zpow_one_add₀ (by linarith), ← Real.rpow_intCast]
  calc r = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
        Real.logb (Ideal.absNorm v.maximalIdeal.asIdeal) r :=
        (Real.rpow_logb (by linarith) hN.ne' hr).symm
    _ < _ := by
        refine Real.rpow_lt_rpow_of_exponent_lt hN ?_
        push_cast
        linarith [Int.lt_floor_add_one (Real.logb (Ideal.absNorm v.maximalIdeal.asIdeal) r)]

theorem exists_apply_eq_floorValue (v : FinitePlace K) (r : ℝ) :
    ∃ x : K, v x = v.floorValue r :=
  v.zpow_mem_range _

theorem apply_le_floorValue (v : FinitePlace K) {r : ℝ} {x : K} (hx : v x ≤ r) :
    v x ≤ v.floorValue r := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [map_zero]; exact (v.floorValue_pos r).le
  have hN := v.one_lt_absNorm
  obtain ⟨k, hk⟩ := v.exists_apply_eq_zpow hx0
  rw [hk] at hx ⊢
  unfold floorValue
  refine zpow_le_zpow_right₀ hN.le (Int.le_floor.2 ?_)
  rw [Real.le_logb_iff_rpow_le hN (lt_of_lt_of_le (zpow_pos (by linarith) k) hx),
    Real.rpow_intCast]
  exact hx

theorem apply_det_le_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (v : FinitePlace K)
    (N : Matrix ι ι K) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (h : ∀ i k, v (N i k) ≤ r i) :
    v N.det ≤ ∏ i, r i := by
  rw [Matrix.det_apply]
  refine apply_sum_le_of_forall_le v (Finset.prod_nonneg fun i _ ↦ hr i) fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, map_mul]
  have hs : v ((σ.sign : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  rw [hs, one_mul, map_prod, ← Equiv.prod_comp σ r]
  exact Finset.prod_le_prod₀ (fun i _ ↦ apply_nonneg _ _) fun i _ ↦ h (σ i) i

end NumberField.FinitePlace

end

end SubspaceVendoredSource85

/- Upstream proof source: DiophantineApproximation.ModuleCovolume; private names suffixed STV86. -/
section SubspaceVendoredSource86

@[expose] public section

open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open scoped nonZeroDivisors

namespace NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

theorem abs_algebraNorm_eq_norm (z : mixedSpace K) :
    |Algebra.norm ℝ z| = mixedEmbedding.norm z := by
  classical
  rw [norm_mixedSpace, mixedEmbedding.norm_apply, prod_eq_prod_mul_prod, abs_mul,
    Finset.abs_prod, abs_of_nonneg (Finset.prod_nonneg fun w _ ↦ Complex.normSq_nonneg _)]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [normAtPlace_apply_of_isReal w.2, mult_isReal, pow_one, Real.norm_eq_abs]
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [normAtPlace_apply_of_isComplex w.2, mult_isComplex, Complex.normSq_eq_norm_sq]

theorem abs_algebraNorm_mixedEmbedding (x : K) :
    |Algebra.norm ℝ (mixedEmbedding K x)| = |Algebra.norm ℚ x| := by
  rw [abs_algebraNorm_eq_norm, norm_eq_norm]

open scoped Classical in

theorem exists_idealLatticeBasis (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ (a : Fin (finrank ℚ K) → K) (b : Basis (Fin (finrank ℚ K)) ℝ (mixedSpace K)),
      (∀ k, b k = mixedEmbedding K (a k)) ∧
      (∀ x : K, x ∈ Submodule.span ℤ (Set.range a) ↔ x ∈ (I : FractionalIdeal (𝓞 K)⁰ K)) ∧
      MeasureTheory.volume (ZSpan.fundamentalDomain b) =
        ENNReal.ofReal (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K)) *
          MeasureTheory.volume (ZSpan.fundamentalDomain (latticeBasis K)) := by
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ I) = finrank ℚ K := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, fractionalIdeal_rank, RingOfIntegers.rank]
  set e := Fintype.equivFinOfCardEq hcard
  refine ⟨basisOfFractionalIdeal K I ∘ e.symm, (fractionalIdealLatticeBasis K I).reindex e,
    fun k ↦ ?_, fun x ↦ ?_, ?_⟩
  · simp
  · rw [show Set.range (basisOfFractionalIdeal K I ∘ e.symm)
        = Set.range (basisOfFractionalIdeal K I) by
      rw [Set.range_comp, e.symm.range_eq_univ, Set.image_univ]]
    exact mem_span_basisOfFractionalIdeal K
  · rw [ZSpan.fundamentalDomain_reindex, volume_fundamentalDomain_fractionalIdealLatticeBasis]

open MeasureTheory in
open scoped Classical in

instance instBorelSpacePi : @BorelSpace (ι → mixedSpace K)
    (UniformSpace.toTopologicalSpace (self := PseudoMetricSpace.toUniformSpace)) _ := by
  have h : BorelSpace (mixedSpace K) := inferInstance
  exact @Pi.borelSpace ι (fun _ ↦ mixedSpace K) _ _ _ _ (fun _ ↦ h)

open MeasureTheory in
open scoped Classical in

instance instIsAddHaarMeasurePi : (volume : Measure (ι → mixedSpace K)).IsAddHaarMeasure := by
  have h : MeasurableAdd (mixedSpace K) := inferInstance
  exact @Measure.pi.isAddHaarMeasure ι (fun _ ↦ mixedSpace K) _ _ (fun _ ↦ volume) _ _ _ _
    (fun _ ↦ h)

open MeasureTheory in
open scoped Classical in

theorem fundamentalDomain_pi_basis {η : Type*} (b : ι → Basis η ℝ (mixedSpace K)) :
    ZSpan.fundamentalDomain (Pi.basis b) =
      Set.univ.pi fun i ↦ ZSpan.fundamentalDomain (b i) := by
  ext z
  simp only [ZSpan.mem_fundamentalDomain, Pi.basis_repr, Set.mem_pi, Set.mem_univ, true_implies,
    Sigma.forall]

end NumberField.mixedEmbedding

namespace Submodule

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

noncomputable def mixedImage (Λ : Submodule (𝓞 K) (ι → K)) : Submodule ℤ (ι → mixedSpace K) :=
  (Λ.restrictScalars ℤ).map ((mixedEmbedding K).compLeft ι).toAddMonoidHom.toIntLinearMap

omit [NumberField K] [Fintype ι] in

theorem mem_mixedImage {Λ : Submodule (𝓞 K) (ι → K)} {z : ι → mixedSpace K} :
    z ∈ Λ.mixedImage ↔ ∃ x ∈ Λ, (fun j ↦ mixedEmbedding K (x j)) = z := by
  simp [mixedImage]
  rfl

theorem exists_integral_pseudoBasis (Λ : Submodule (𝓞 K) (ι → K)) (hΛ : Λ.FG)
    (hspan : Submodule.span K (Λ : Set (ι → K)) = ⊤) :
    ∃ (y : ι → ι → K) (J : ι → Ideal (𝓞 K)), LinearIndependent K y ∧ (∀ i, J i ≠ ⊥) ∧
      ∀ x, x ∈ Λ ↔ ∃ c : ι → 𝓞 K, (∀ i, c i ∈ J i) ∧ x = ∑ i, (c i : K) • y i := by
  have hk : finrank K (Submodule.span K (Λ : Set (ι → K))) = Fintype.card ι := by
    rw [hspan, finrank_top, Module.finrank_fintype_fun_eq_card]
  obtain ⟨y', 𝔞, hy', h𝔞, hchar⟩ := Submodule.exists_pseudoBasis _ Λ hΛ hk
  set e := Fintype.equivFin ι
  choose a aI ha h𝔞eq using fun i ↦ FractionalIdeal.exists_eq_spanSingleton_mul (𝔞 (e i))
  have haK : ∀ i, (algebraMap (𝓞 K) K (a i)) ≠ 0 := fun i ↦ by
    simpa using ha i
  have hmem : ∀ i (t : K), t ∈ 𝔞 (e i) ↔ ∃ c ∈ aI i, t = (algebraMap (𝓞 K) K (a i))⁻¹ * c := by
    intro i t
    rw [h𝔞eq i, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨c, hc, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
      exact ⟨c, hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨_, (FractionalIdeal.mem_coeIdeal _).2 ⟨c, hc, rfl⟩, rfl⟩
  refine ⟨fun i ↦ (algebraMap (𝓞 K) K (a i))⁻¹ • y' (e i), aI, ?_, fun i ↦ ?_, fun x ↦ ?_⟩
  · have := (hy'.comp e (Equiv.injective e)).units_smul
      (fun i ↦ Units.mk0 ((algebraMap (𝓞 K) K (a i))⁻¹) (inv_ne_zero (haK i)))
    exact this
  · intro hbot
    apply h𝔞 (e i)
    rw [h𝔞eq i, hbot]
    simp
  · rw [hchar]
    constructor
    · rintro ⟨c, hc, rfl⟩
      choose c' hc' hcc' using fun i ↦ (hmem i (c (e i))).1 (hc (e i))
      refine ⟨c', hc', ?_⟩
      rw [← Equiv.sum_comp e (fun k ↦ c k • y' k)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcc' i, smul_smul, mul_comm]
    · rintro ⟨c', hc', rfl⟩
      refine ⟨fun k ↦ (algebraMap (𝓞 K) K (a (e.symm k)))⁻¹ * c' (e.symm k), fun k ↦ ?_, ?_⟩
      · have := (hmem (e.symm k) _).2 ⟨c' (e.symm k), hc' _, rfl⟩
        simpa using this
      · rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Equiv.symm_apply_apply, smul_smul]
        congr 1
        ring

open MeasureTheory in
open scoped Classical in

theorem exists_basis_mixedImage_of_pseudoBasis [DecidableEq ι] (Λ : Submodule (𝓞 K) (ι → K))
    (y : ι → ι → K) (J : ι → Ideal (𝓞 K)) (hy : LinearIndependent K y) (hJ : ∀ i, J i ≠ ⊥)
    (hchar : ∀ x, x ∈ Λ ↔ ∃ c : ι → 𝓞 K, (∀ i, c i ∈ J i) ∧ x = ∑ i, (c i : K) • y i) :
    ∃ b : Basis ((_ : ι) × Fin (finrank ℚ K)) ℝ (ι → mixedSpace K),
      Λ.mixedImage = Submodule.span ℤ (Set.range b) ∧
      ZLattice.covolume (Submodule.span ℤ (Set.range b)) =
        |Algebra.norm ℚ (Matrix.of y).det| * (∏ i, (Ideal.absNorm (J i) : ℝ)) *
          ZLattice.covolume (mixedEmbedding.integerLattice K) ^ Fintype.card ι := by
  have hJ0 : ∀ i, (J i : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := fun i ↦ by
    simpa [FractionalIdeal.coeIdeal_ne_zero] using hJ i
  choose a bI hbI hspan_a hvol using fun i ↦
    mixedEmbedding.exists_idealLatticeBasis (Units.mk0 (J i : FractionalIdeal (𝓞 K)⁰ K) (hJ0 i))
  have ha : ∀ i k, ∃ c : 𝓞 K, c ∈ J i ∧ (c : K) = a i k := fun i k ↦ by
    have := (hspan_a i (a i k)).1 (Submodule.subset_span ⟨k, rfl⟩)
    simpa [FractionalIdeal.mem_coeIdeal] using this
  choose ca hcaJ hca using ha

  set b' : Basis ((_ : ι) × Fin (finrank ℚ K)) ℝ (ι → mixedSpace K) := Pi.basis bI with hb'
  set A : Matrix ι ι (mixedSpace K) := (Matrix.of y)ᵀ.map (mixedEmbedding K) with hA
  set T : (ι → mixedSpace K) →ₗ[ℝ] (ι → mixedSpace K) :=
    (Matrix.toLin' A).restrictScalars ℝ with hT
  have hdetA : A.det = mixedEmbedding K (Matrix.of y).det := by
    rw [hA, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.transpose_map, Matrix.det_transpose]
  have hdetT : LinearMap.det T = Algebra.norm ℝ (mixedEmbedding K (Matrix.of y).det) := by
    rw [hT, LinearMap.det_restrictScalars, LinearMap.det_toLin', hdetA]
  have hdetY : (Matrix.of y).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hy)).ne_zero
  have habs : |LinearMap.det T| = |Algebra.norm ℚ (Matrix.of y).det| := by
    rw [hdetT, mixedEmbedding.abs_algebraNorm_mixedEmbedding]
  have hdet0 : LinearMap.det T ≠ 0 := by
    intro h
    have h' : ((|Algebra.norm ℚ (Matrix.of y).det| : ℚ) : ℝ) = 0 := by
      rw [← habs, h, abs_zero]
    rw [Rat.cast_eq_zero, abs_eq_zero, Algebra.norm_eq_zero_iff] at h'
    exact hdetY h'
  set Te := T.equivOfDetNeZero hdet0 with hTe
  set b := b'.map Te with hb
  have hbq : ∀ i k, b ⟨i, k⟩ = fun j ↦ mixedEmbedding K (a i k * y i j) := by
    intro i k
    funext j
    rw [hb, Basis.map_apply, hb', Pi.basis_apply, hTe]
    change (Matrix.toLin' A) (Pi.single i (bI i k)) j = _
    rw [Matrix.toLin'_apply, Matrix.mulVec_single, hbI, hA]
    simp [mul_comm]

  have hZ : Λ.restrictScalars ℤ = Submodule.span ℤ
      (Set.range fun q : (_ : ι) × Fin (finrank ℚ K) ↦ a q.1 q.2 • y q.1) := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨c, hc, rfl⟩ := (hchar x).1 hx
      have hcj : ∀ i, ∃ n : Fin (finrank ℚ K) → ℤ, ∑ k, n k • a i k = (c i : K) := fun i ↦
        (Submodule.mem_span_range_iff_exists_fun ℤ).1 ((hspan_a i (c i)).2
          ((FractionalIdeal.mem_coeIdeal _).2 ⟨c i, hc i, rfl⟩))
      choose n hn using hcj
      refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨fun q ↦ n q.1 q.2, ?_⟩
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hn i, Finset.sum_smul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_assoc]
    · rintro _ ⟨q, rfl⟩
      refine (hchar _).2 ⟨Pi.single q.1 (ca q.1 q.2), fun i ↦ ?_, ?_⟩
      · rcases eq_or_ne i q.1 with rfl | hne
        · simpa using hcaJ _ _
        · simp [Pi.single_eq_of_ne hne]
      · rw [Finset.sum_eq_single q.1]
        · simp [hca]
        · intro i _ hne; simp [Pi.single_eq_of_ne hne]
        · simp
  have hL : Λ.mixedImage = Submodule.span ℤ (Set.range b) := by
    rw [mixedImage, hZ, Submodule.map_span, ← Set.range_comp]
    congr 1
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q, by rw [hbq]; rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q, by rw [hbq]; rfl⟩
  refine ⟨b, hL, ?_⟩
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain b volume)]
  have hfd : ZSpan.fundamentalDomain b = T '' ZSpan.fundamentalDomain b' := by
    rw [hb, ← ZSpan.map_fundamentalDomain]
    rfl
  have hO : volume (ZSpan.fundamentalDomain (latticeBasis K))
      = ENNReal.ofReal (ZLattice.covolume (mixedEmbedding.integerLattice K)) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
      (fundamentalDomain_integerLattice K), measureReal_def, ENNReal.ofReal_toReal]
    exact (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  rw [measureReal_def, hfd, Measure.addHaar_image_linearMap, hb', fundamentalDomain_pi_basis,
    volume_pi_pi]
  simp_rw [hvol, hO]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_prod, habs]
  simp_rw [ENNReal.toReal_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_assoc]
  congr 2
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Units.val_mk0, FractionalIdeal.coeIdeal_absNorm, ENNReal.toReal_ofReal (by positivity)]
    push_cast
    rfl
  · rw [ENNReal.toReal_ofReal (ZLattice.covolume_pos _ volume).le]

omit [Fintype ι] in

theorem discreteTopology_mixedImage [Finite ι] (Λ : Submodule (𝓞 K) (ι → K)) (hΛ : Λ.FG)
    (hspan : Submodule.span K (Λ : Set (ι → K)) = ⊤) : DiscreteTopology Λ.mixedImage := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨y, J, hy, hJ, hchar⟩ := Λ.exists_integral_pseudoBasis hΛ hspan
  obtain ⟨b, hL, -⟩ := Λ.exists_basis_mixedImage_of_pseudoBasis y J hy hJ hchar
  rw [hL]
  infer_instance

open scoped Classical in

theorem isZLattice_mixedImage (Λ : Submodule (𝓞 K) (ι → K)) (hΛ : Λ.FG)
    (hspan : Submodule.span K (Λ : Set (ι → K)) = ⊤) [DiscreteTopology Λ.mixedImage] :
    IsZLattice ℝ Λ.mixedImage := by
  classical
  obtain ⟨y, J, hy, hJ, hchar⟩ := Λ.exists_integral_pseudoBasis hΛ hspan
  obtain ⟨b, hL, -⟩ := Λ.exists_basis_mixedImage_of_pseudoBasis y J hy hJ hchar
  constructor
  rw [hL]
  exact ZSpan.span_top b

private theorem det_le_and_exists_STV86 [DecidableEq ι] (Λ : Submodule (𝓞 K) (ι → K)) (y : ι → ι → K)
    (J : ι → Ideal (𝓞 K))
    (hchar : ∀ x, x ∈ Λ ↔ ∃ c : ι → 𝓞 K, (∀ i, c i ∈ J i) ∧ x = ∑ i, (c i : K) • y i)
    {m : ι → ℕ} (g : ∀ i, Fin (m i) → 𝓞 K) (hg : ∀ i, Ideal.span (Set.range (g i)) = J i)
    (hgne : ∀ i, Nonempty (Fin (m i))) (v : FinitePlace K) :
    (∀ x : ι → ι → K, (∀ k, x k ∈ Λ) →
      v (Matrix.of x).det ≤ v (Matrix.of y).det * ∏ i, ⨆ k, v (g i k : K)) ∧
    ∃ x : ι → ι → K, (∀ k, x k ∈ Λ) ∧
      v (Matrix.of x).det = v (Matrix.of y).det * ∏ i, ⨆ k, v (g i k : K) := by
  classical
  have hbdd : ∀ i, BddAbove (Set.range fun k ↦ v (g i k : K)) := fun i ↦
    (Set.finite_range _).bddAbove
  have hM0 : ∀ i, 0 ≤ ⨆ k, v (g i k : K) := fun i ↦ Real.iSup_nonneg fun k ↦ apply_nonneg _ _
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · choose c hc hcx using fun k ↦ (hchar (x k)).1 (hx k)
    have hmat : Matrix.of x = Matrix.of (fun k i ↦ (c k i : K)) * Matrix.of y := by
      ext k j
      rw [Matrix.mul_apply, Matrix.of_apply, hcx k, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
    rw [hmat, Matrix.det_mul, map_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (apply_nonneg _ _)
    rw [Matrix.det_apply]
    refine FinitePlace.apply_sum_le_of_forall_le v (Finset.prod_nonneg fun i _ ↦ hM0 i) fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul, map_mul]
    have hs : v ((σ.sign : ℤ) : K) = 1 := by
      rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
    rw [hs, one_mul, map_prod]
    refine Finset.prod_le_prod₀ (fun i _ ↦ apply_nonneg _ _) fun i _ ↦ ?_
    rw [Matrix.of_apply]
    exact FinitePlace.apply_le_iSup_of_mem_span v (g i) (by rw [hg i]; exact hc (σ i) i)
  · have hk : ∀ i, ∃ k, v (g i k : K) = ⨆ k, v (g i k : K) := fun i ↦
      exists_eq_ciSup_of_finite
    choose k hk using hk
    refine ⟨fun i ↦ (g i (k i) : K) • y i, fun i ↦ (hchar _).2 ⟨Pi.single i (g i (k i)),
      fun j ↦ ?_, ?_⟩, ?_⟩
    · rcases eq_or_ne j i with rfl | hne
      · rw [Pi.single_eq_same, ← hg j]
        exact Ideal.subset_span ⟨k j, rfl⟩
      · rw [Pi.single_eq_of_ne hne]
        exact (J j).zero_mem
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne; simp [Pi.single_eq_of_ne hne]
      · simp
    · have hmat : Matrix.of (fun i ↦ (g i (k i) : K) • y i)
          = Matrix.diagonal (fun i ↦ (g i (k i) : K)) * Matrix.of y := by
        ext i j
        simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.diagonal_mul]
      rw [hmat, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_prod, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ hk i

open scoped Classical in

theorem covolume_mixedImage [DecidableEq ι] (Λ : Submodule (𝓞 K) (ι → K)) (hΛ : Λ.FG)
    (hspan : Submodule.span K (Λ : Set (ι → K)) = ⊤) {B : FinitePlace K → ℝ}
    (hle : ∀ (v : FinitePlace K) (x : ι → ι → K), (∀ k, x k ∈ Λ) → v (Matrix.of x).det ≤ B v)
    (hex : ∀ v : FinitePlace K, ∃ x : ι → ι → K, (∀ k, x k ∈ Λ) ∧ v (Matrix.of x).det = B v) :
    ZLattice.covolume Λ.mixedImage =
      (∏ᶠ v, B v)⁻¹ * ZLattice.covolume (mixedEmbedding.integerLattice K) ^ Fintype.card ι := by
  obtain ⟨y, J, hy, hJ, hchar⟩ := Λ.exists_integral_pseudoBasis hΛ hspan
  obtain ⟨b, hL, hcov⟩ := Λ.exists_basis_mixedImage_of_pseudoBasis y J hy hJ hchar
  have hgen : ∀ i, ∃ (m : ℕ) (g : Fin m → 𝓞 K), Ideal.span (Set.range g) = J i := fun i ↦
    Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (J i))
  choose m g hg using hgen
  have hgne : ∀ i, g i ≠ 0 := by
    intro i h
    apply hJ i
    rw [← hg i, h]
    simp
  have hgne' : ∀ i, Nonempty (Fin (m i)) := fun i ↦ by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hgne i (_root_.funext fun k ↦ (IsEmpty.false k).elim)
  have hdetY : (Matrix.of y).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hy)).ne_zero
  have hB : ∀ v : FinitePlace K, B v = v (Matrix.of y).det * ∏ i, ⨆ k, v (g i k : K) := by
    intro v
    obtain ⟨hdle, x', hx', hx'v⟩ := det_le_and_exists_STV86 Λ y J hchar g hg hgne' v
    refine le_antisymm ?_ ?_
    · obtain ⟨x, hx, hxv⟩ := hex v
      rw [← hxv]
      exact hdle x hx
    · rw [← hx'v]
      exact hle v x' hx'
  have hsupp : ∀ i, Function.HasFiniteMulSupport fun v : FinitePlace K ↦ ⨆ k, v (g i k : K) := by
    intro i
    have hne : (fun k ↦ (g i k : K)) ≠ 0 := by
      intro h
      apply hgne i
      funext k
      have := congrFun h k
      simpa using this
    exact FinitePlace.hasFiniteMulSupport_iSup hne
  rw [hL, hcov, finprod_congr hB, finprod_mul_distrib (FinitePlace.hasFiniteMulSupport hdetY)
    (Function.HasFiniteMulSupport.prod hsupp _), FinitePlace.prod_eq_inv_abs_norm hdetY,
    finprod_prod_comm _ _ fun i _ ↦ hsupp i]
  have hN : ∀ i, ∏ᶠ v : FinitePlace K, ⨆ k, v (g i k : K) = ((Ideal.absNorm (J i) : ℝ))⁻¹ := by
    intro i
    have hex' : ∃ k, g i k ≠ 0 := by
      by_contra h
      push Not at h
      exact hgne i (_root_.funext h)
    rw [FinitePlace.finprod_iSup_eq_inv_absNorm hex', hg i]
  simp_rw [hN]
  push_cast
  rw [Finset.prod_inv_distrib, ← mul_inv, inv_inv]

end Submodule

end

end SubspaceVendoredSource86
