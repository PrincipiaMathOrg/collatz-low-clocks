/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Original author of the proof: Ralf Stephan.
Released under Apache 2.0; full license is retained in the imported
RationalSubspaceLibrary01 and the local source provenance archive.
Ported from rwst/Subspace-Theorems, commit
2fc7bea12d398fbc8ea758ecb8516efe8e3ef33d, for Principia's existing HV18 work.
Only needed complete proof portions are retained. No outside arithmetic
statement is assumed. The accepted general Subspace Theorem is imported.
-/
module
public import Collatz.Community.Ledger.RationalSubspaceCore12

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan

Additional complete proof portions from rwst/Subspace-Theorems at commit
2fc7bea12d398fbc8ea758ecb8516efe8e3ef33d.  The Apache 2.0 license is
retained at port/upstream/LICENSE.  These declarations are absent from the
accepted RationalSubspaceCore04 import closure; none is redeclared here.
-/

@[expose] public section
set_option maxHeartbeats 4000000
open IsDedekindDomain Height Module
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]

/- ArithmeticHeights.SUnit: integral membership dictionaries. -/
theorem _root_.Set.mem_integer_iff_finitePlace (S : Set (HeightOneSpectrum (𝓞 K))) (x : K) :
    x ∈ S.integer K ↔ ∀ v ∉ S, FinitePlace.mk v x ≤ 1 :=
  forall₂_congr fun v _ ↦ (FinitePlace.mk_apply_le_one_iff v x).symm

theorem _root_.Set.mem_integer_empty_iff {x : K} :
    x ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).integer K ↔ ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = x :=
  ⟨fun hx ↦ HeightOneSpectrum.mem_integers_of_valuation_le_one K x
      fun v ↦ hx v (Set.notMem_empty v),
    fun ⟨a, ha⟩ v _ ↦ ha ▸ v.valuation_le_one a⟩

/-- Algebraic integers are S-integers, evaluated directly in each valuation. -/
theorem mem_integer_of_isIntegral {S : Set (HeightOneSpectrum (𝓞 K))} {x : K}
    (hx : IsIntegral ℤ x) : x ∈ S.integer K := by
  intro v hv
  exact v.valuation_le_one (⟨x, hx⟩ : 𝓞 K)

variable {ι : Type*} [Finite ι]
/- DiophantineApproximation.SAdicHeight: omitted height bookkeeping. -/
omit [Finite ι] in
theorem finprod_iSup_eq {x : ι → K} :
    ∏ᶠ v : FinitePlace K, (⨆ i, v (x i))
      = ∏ᶠ v : HeightOneSpectrum (𝓞 K), ⨆ i, FinitePlace.mk v (x i) := by
  rw [← finprod_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm]
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, ← FinitePlace.mk_apply]

theorem hasFiniteMulSupport_iSup_mk {x : ι → K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport
      fun v : HeightOneSpectrum (𝓞 K) ↦ ⨆ i, FinitePlace.mk v (x i) := by
  have h := FinitePlace.hasFiniteMulSupport_iSup (K := K) hx
  refine Set.Finite.subset (h.preimage
    (FinitePlace.equivHeightOneSpectrum (K := K)).symm.injective.injOn) fun v hv ↦ ?_
  simp only [Set.mem_preimage, Function.mem_mulSupport] at hv ⊢
  simpa only [FinitePlace.equivHeightOneSpectrum_symm_apply, ← FinitePlace.mk_apply] using hv

variable (S : Finset (HeightOneSpectrum (𝓞 K)))
theorem finprod_iSup_le_prod {x : ι → K} (hx : x ≠ 0)
    (hxS : ∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) :
    ∏ᶠ v : FinitePlace K, (⨆ i, v (x i)) ≤ ∏ v ∈ S, ⨆ i, FinitePlace.mk v (x i) := by
  classical
  rw [finprod_iSup_eq]
  set F : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦ ⨆ i, FinitePlace.mk v (x i) with hF
  set G : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦ if v ∈ S then F v else 1 with hG
  have hF0 : ∀ v, 0 ≤ F v := fun v ↦ Real.iSup_nonneg fun i ↦ AbsoluteValue.nonneg _ _
  have hGv : ∀ v, G v = if v ∈ S then F v else 1 := fun _ ↦ rfl
  have hGsupp : Function.mulSupport G ⊆ (S : Set (HeightOneSpectrum (𝓞 K))) := by
    intro v hv
    by_contra hvS
    have hvS' : v ∉ S := by simpa using hvS
    exact hv (by rw [hGv]; simp [hvS'])
  have hGfin : Function.HasFiniteMulSupport G := (S.finite_toSet).subset hGsupp
  have hFG : F ≤ G := fun v ↦ by
    rw [hGv]
    split_ifs with hv
    · exact le_rfl
    · exact iSup_mk_le_one S hxS hv
  calc ∏ᶠ v, F v ≤ ∏ᶠ v, G v :=
        finprod_le_finprod₀ (hasFiniteMulSupport_iSup_mk hx) hF0 hGfin hFG
    _ = ∏ v ∈ S, G v := finprod_eq_finsetProd_of_mulSupport_subset G (by simpa using hGsupp)
    _ = ∏ v ∈ S, F v := Finset.prod_congr rfl fun v hv ↦ by rw [hGv]; simp [hv]

theorem mulHeight_le_prod_of_forall_mem_integer {x : ι → K} (hx : x ≠ 0)
    (hxS : ∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) :
    mulHeight x ≤ (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
      * ∏ v ∈ S, ⨆ i, FinitePlace.mk v (x i) := by
  rw [NumberField.mulHeight_eq hx]
  refine mul_le_mul_of_nonneg_left (finprod_iSup_le_prod S hx hxS) ?_
  exact Finset.prod_nonneg fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg _ _) _

omit [Finite ι] in
theorem prod_apply_eq_one_of_mem_unit (S : Finset (HeightOneSpectrum (𝓞 K))) {u : Kˣ}
    (hu : u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    ((∏ v : InfinitePlace K, v (u : K) ^ v.mult) * ∏ v ∈ S, FinitePlace.mk v (u : K)) = 1 := by
  have h := NumberField.prod_abs_eq_one (K := K) (x := (u : K)) (Units.ne_zero u)
  rwa [NumberField.SUnit.finprod_apply_eq_prod (S := S) ⟨u, hu⟩] at h

/- DiophantineApproximation.ApproxProd: positivity. -/
variable {F : Type*} [Field F] [Algebra K F] [Fintype ι]
omit [Finite ι] in
theorem approxProd_nonneg (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (x : ι → K) :
    0 ≤ approxProd Sinf Sfin w L x := by
  have hfac : ∀ (v : AbsoluteValue K ℝ) (W : AbsoluteValue F ℝ),
      (0 : ℝ) ≤ ∏ i, W (L v i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) := by
    intro v W
    exact Finset.prod_nonneg fun i _ ↦
      div_nonneg (W.nonneg _) (Real.iSup_nonneg fun j ↦ v.nonneg _)
  exact mul_nonneg (Finset.prod_nonneg fun v _ ↦ pow_nonneg (hfac v.1 (w v.1)) _)
    (Finset.prod_nonneg fun v _ ↦ hfac v.1 (w v.1))
end NumberField
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan

Proof port from rwst/Subspace-Theorems at commit
2fc7bea12d398fbc8ea758ecb8516efe8e3ef33d.
The complete Apache 2.0 license is retained at port/upstream/LICENSE.
The accepted RationalSubspaceCore12 chain supplies its original declarations;
this file adds only the proof portions needed for Evertse's rational corollary.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open IsDedekindDomain Height Module
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
variable {ι : Type*}
omit [NumberField K] in
/-- Minimal subsum; complete proof from upstream UnitEquationSeveral.lean. -/
theorem exists_subset_sum_eq_forall_ne_zero (a : ι → K) (s : Finset ι) :
    ∃ J ⊆ s, ∑ i ∈ J, a i = ∑ i ∈ s, a i ∧
      ∀ I ⊆ J, I.Nonempty → ∑ i ∈ I, a i ≠ 0 := by
  classical
  obtain ⟨J, hJ, hmin⟩ := (s.powerset.filter fun J ↦ ∑ i ∈ J, a i = ∑ i ∈ s, a i).exists_min_image
    Finset.card ⟨s, by simp⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hJ
  refine ⟨J, hJ.1, hJ.2, fun I hIJ hI h0 ↦ ?_⟩
  have hlt : (J \ I).card < J.card := Finset.card_lt_card (Finset.sdiff_ssubset hIJ hI)
  have hsum : ∑ i ∈ J \ I, a i = ∑ i ∈ s, a i := by
    rw [← hJ.2, ← Finset.sum_sdiff hIJ, h0, add_zero]
  exact hlt.not_ge (hmin _ (by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.sdiff_subset.trans hJ.1, hsum⟩))
end NumberField

/- Upstream proof source: DiophantineApproximation.AffineProd. -/
section EvertsePortDiophantineApproximationAffineProd

open Height IsDedekindDomain Module

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
variable {ι : Type*} [Fintype ι]

/-- **The affine central quantity of the Subspace Theorem.** For a finite set `S` of finite
places of `K`, carried as height-one primes of `𝓞 K`, an absolute value `w v` of `F` over each
place of `K`, and linear forms `L v i` over `F`, this is `∏_{v ∈ S∞ ∪ S} ∏ᵢ ‖L_{v,i}(x)‖_v` in
Mathlib's normalisation, for a point `x` of `Kⁿ⁺¹`. Unlike `NumberField.approxProd` it has no
local denominators, so it is not invariant under scaling; the hypothesis that the coordinates are
`S`-integers takes their place. -/
noncomputable def affineProd (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (x : ι → K) : ℝ :=
  (∏ v : InfinitePlace K, (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j))) ^ v.mult) *
    ∏ v ∈ S, ∏ i, w (FinitePlace.mk v).1
      (L (FinitePlace.mk v).1 i fun j ↦ algebraMap K F (x j))

omit [NumberField F] in
/-- The affine quantity is a product of nonnegative reals. -/
theorem affineProd_nonneg (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (x : ι → K) :
    0 ≤ affineProd S w L x :=
  mul_nonneg
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Finset.prod_nonneg fun _ _ ↦ apply_nonneg _ _) _)
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ apply_nonneg _ _)

/-- **Distinct primes give distinct finite places.** Mathlib has the injectivity of
`NumberField.FinitePlace.maximalIdeal`, the other direction of the same equivalence. -/
theorem FinitePlace.mk_injective :
    Function.Injective (FinitePlace.mk : HeightOneSpectrum (𝓞 K) → FinitePlace K) :=
  Function.LeftInverse.injective FinitePlace.maximalIdeal_mk

omit [NumberField F] in
open scoped Classical in
/-- **The affine quantity is the projective one times the `S`-part of the height, `#ι` times
over.** The `#ι` local denominators of `approxProd` at a place are the same number `‖x‖_v`, and
their product over the infinite places and `S` is the `S`-part of the height. -/
theorem affineProd_eq_approxProd_mul (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) {x : ι → K} (hx : x ≠ 0) :
    affineProd S w L x = approxProd Finset.univ (S.image FinitePlace.mk) w L x *
      ((∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) *
        ∏ v ∈ S, ⨆ i, FinitePlace.mk v (x i)) ^ Fintype.card ι := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have hpos : ∀ v : AbsoluteValue K ℝ, 0 < ⨆ i, v (x i) := fun v ↦
    lt_of_lt_of_le (v.pos hi₀) (le_ciSup_of_le (Finite.bddAbove_range _) i₀ le_rfl)
  have hloc : ∀ (d : ℝ) (W : AbsoluteValue F ℝ) (M : ι → Dual F (ι → F)),
      (∏ i, W (M i fun j ↦ algebraMap K F (x j)) / d)
        = (∏ i, W (M i fun j ↦ algebraMap K F (x j))) / d ^ Fintype.card ι := fun d W M ↦ by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  have himg : ∀ f : FinitePlace K → ℝ,
      ∏ v ∈ S.image FinitePlace.mk, f v = ∏ v ∈ S, f (FinitePlace.mk v) :=
    fun f ↦ Finset.prod_image fun a _ b _ h ↦ FinitePlace.mk_injective h
  have hApos : (0 : ℝ) < ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult :=
    Finset.prod_pos fun v _ ↦ pow_pos (hpos v.1) _
  have hBpos : (0 : ℝ) < ∏ v ∈ S, ⨆ i, FinitePlace.mk v (x i) :=
    Finset.prod_pos fun v _ ↦ hpos (FinitePlace.mk v).1
  have hinf : (∏ v : InfinitePlace K,
        (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)) ^ v.mult)
      = (∏ v : InfinitePlace K, (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j))) ^ v.mult)
        / (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) ^ Fintype.card ι := by
    simp only [hloc, div_pow]
    rw [Finset.prod_div_distrib, ← Finset.prod_pow]
    congr 1
    exact Finset.prod_congr rfl fun v _ ↦ by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hfin : (∏ v ∈ S, ∏ i, w (FinitePlace.mk v).1
        (L (FinitePlace.mk v).1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, FinitePlace.mk v (x j))
      = (∏ v ∈ S, ∏ i, w (FinitePlace.mk v).1
          (L (FinitePlace.mk v).1 i fun j ↦ algebraMap K F (x j)))
        / (∏ v ∈ S, ⨆ i, FinitePlace.mk v (x i)) ^ Fintype.card ι := by
    simp only [hloc]
    rw [Finset.prod_div_distrib, ← Finset.prod_pow]
  rw [approxProd, himg, hinf, hfin, affineProd, div_mul_div_comm, mul_pow, div_mul_cancel₀]
  exact (mul_pos (pow_pos hApos _) (pow_pos hBpos _)).ne'

omit [NumberField F] in
omit [NumberField F] in
open scoped Classical in
/-- **The affine inequality implies the projective one, at an `S`-integral point.** This is the
forward half of the equivalence between Bombieri–Gubler's Corollary 7.2.5 and their Theorem 7.2.2,
and it uses `S`-integrality only through the inequality `H(x) ≤ Hs x` of Layer 0.3. -/
theorem approxProd_le_of_affineProd_le (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) {x : ι → K} (hx : x ≠ 0)
    (hxS : ∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) {ε : ℝ}
    (h : affineProd S w L x ≤ mulHeight x ^ (-ε)) :
    approxProd Finset.univ (S.image FinitePlace.mk) w L x
      ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) := by
  have hH0 : (0 : ℝ) < mulHeight x := lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight x)
  have hnn : 0 ≤ approxProd Finset.univ (S.image FinitePlace.mk) w L x :=
    approxProd_nonneg _ _ _ _ _
  have hstep : approxProd Finset.univ (S.image FinitePlace.mk) w L x * mulHeight x ^ Fintype.card ι
      ≤ mulHeight x ^ (-ε) := by
    refine le_trans ?_ (le_trans (le_of_eq (affineProd_eq_approxProd_mul S w L hx).symm) h)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hH0.le (mulHeight_le_prod_of_forall_mem_integer S hx hxS) _) hnn
  rwa [show -(Fintype.card ι : ℝ) - ε = -ε - (Fintype.card ι : ℝ) by ring, Real.rpow_sub hH0,
    Real.rpow_natCast, le_div_iff₀ (pow_pos hH0 _)]


end NumberField

end EvertsePortDiophantineApproximationAffineProd

/- Upstream proof source: DiophantineApproximation.PlaceProd. -/
section EvertsePortDiophantineApproximationPlaceProd

open IsDedekindDomain Height Module

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- **The product over the places of `T` in `S∞ ∪ S`** of `g`, in Evertse's normalization:
`g w ^ mult w` at an infinite place `w`, `g v` at the finite place `v` of a prime of `S`.
Places of `T` outside `S∞ ∪ S` do not count. -/
noncomputable def placeProd (S : Finset (HeightOneSpectrum (𝓞 K))) (T : Set (AbsoluteValue K ℝ))
    (g : AbsoluteValue K ℝ → ℝ) : ℝ :=
  (∏ v : InfinitePlace K, T.mulIndicator g v.1 ^ v.mult) *
    ∏ P ∈ S, T.mulIndicator g (FinitePlace.mk P).1

/-- **The places of `S∞ ∪ S`**, as absolute values of `K`. -/
def relevantPlaces (S : Finset (HeightOneSpectrum (𝓞 K))) : Set (AbsoluteValue K ℝ) :=
  Set.range (fun v : InfinitePlace K ↦ v.1) ∪ (fun P ↦ (FinitePlace.mk P).1) '' (S : Set _)

variable (S : Finset (HeightOneSpectrum (𝓞 K))) (T : Set (AbsoluteValue K ℝ))

/-- There are finitely many places in `S∞ ∪ S`. -/
theorem finite_relevantPlaces : (relevantPlaces S).Finite :=
  (Set.finite_range _).union (S.finite_toSet.image _)

/-- **Only the places of `S∞ ∪ S` count.** -/
theorem placeProd_inter_relevantPlaces (g : AbsoluteValue K ℝ → ℝ) :
    placeProd S (T ∩ relevantPlaces S) g = placeProd S T g := by
  unfold placeProd
  congr 1
  · refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hv : v.1 ∈ relevantPlaces S := by unfold relevantPlaces; exact Or.inl ⟨v, rfl⟩
    by_cases hT : v.1 ∈ T
    · rw [Set.mulIndicator_of_mem (Set.mem_inter hT hv), Set.mulIndicator_of_mem hT]
    · rw [Set.mulIndicator_of_notMem (fun h : v.1 ∈ T ∩ relevantPlaces S ↦ hT h.1), Set.mulIndicator_of_notMem hT]
  · refine Finset.prod_congr rfl fun P hP ↦ ?_
    have hv : (FinitePlace.mk P).1 ∈ relevantPlaces S := by
      unfold relevantPlaces; exact Or.inr ⟨P, hP, rfl⟩
    by_cases hT : (FinitePlace.mk P).1 ∈ T
    · rw [Set.mulIndicator_of_mem (Set.mem_inter hT hv), Set.mulIndicator_of_mem hT]
    · rw [Set.mulIndicator_of_notMem (fun h : (FinitePlace.mk P).1 ∈ T ∩ relevantPlaces S ↦ hT h.1), Set.mulIndicator_of_notMem hT]

/-- The product is multiplicative in the function. -/
theorem placeProd_mul (f g : AbsoluteValue K ℝ → ℝ) :
    placeProd S T (fun v ↦ f v * g v) = placeProd S T f * placeProd S T g := by
  simp only [placeProd, Set.mulIndicator_mul, mul_pow, Finset.prod_mul_distrib]
  ring

/-- Equal on `T`, equal products. -/
theorem placeProd_congr {f g : AbsoluteValue K ℝ → ℝ} (h : ∀ v ∈ T, f v = g v) :
    placeProd S T f = placeProd S T g := by
  unfold placeProd
  rw [Set.mulIndicator_congr h]

omit [NumberField K] in
private theorem mulIndicator_nonneg_EvertsePort {f : AbsoluteValue K ℝ → ℝ} (hf : ∀ v ∈ T, 0 ≤ f v)
    (v : AbsoluteValue K ℝ) : 0 ≤ T.mulIndicator f v := by
  by_cases hv : v ∈ T
  · rw [Set.mulIndicator_of_mem hv]; exact hf v hv
  · rw [Set.mulIndicator_of_notMem hv]; exact zero_le_one

omit [NumberField K] in
private theorem mulIndicator_pos_EvertsePort {f : AbsoluteValue K ℝ → ℝ} (hf : ∀ v ∈ T, 0 < f v)
    (v : AbsoluteValue K ℝ) : 0 < T.mulIndicator f v := by
  by_cases hv : v ∈ T
  · rw [Set.mulIndicator_of_mem hv]; exact hf v hv
  · rw [Set.mulIndicator_of_notMem hv]; exact zero_lt_one

/-- Nonnegative on `T`, nonnegative product. -/
theorem placeProd_nonneg {f : AbsoluteValue K ℝ → ℝ} (hf : ∀ v ∈ T, 0 ≤ f v) :
    0 ≤ placeProd S T f :=
  mul_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (mulIndicator_nonneg_EvertsePort T hf _) _)
    (Finset.prod_nonneg fun _ _ ↦ mulIndicator_nonneg_EvertsePort T hf _)

/-- Positive on `T`, positive product. -/
theorem placeProd_pos {f : AbsoluteValue K ℝ → ℝ} (hf : ∀ v ∈ T, 0 < f v) :
    0 < placeProd S T f :=
  mul_pos (Finset.prod_pos fun _ _ ↦ pow_pos (mulIndicator_pos_EvertsePort T hf _) _)
    (Finset.prod_pos fun _ _ ↦ mulIndicator_pos_EvertsePort T hf _)

/-- **The product is monotone** in a function nonnegative on `T`. -/
theorem placeProd_le_placeProd {f g : AbsoluteValue K ℝ → ℝ} (hf : ∀ v ∈ T, 0 ≤ f v)
    (hfg : ∀ v ∈ T, f v ≤ g v) : placeProd S T f ≤ placeProd S T g := by
  have h0 := mulIndicator_nonneg_EvertsePort T hf
  have h1 : ∀ v, T.mulIndicator f v ≤ T.mulIndicator g v := fun v ↦ by
    by_cases hv : v ∈ T
    · rw [Set.mulIndicator_of_mem hv, Set.mulIndicator_of_mem hv]; exact hfg v hv
    · rw [Set.mulIndicator_of_notMem hv, Set.mulIndicator_of_notMem hv]
  exact mul_le_mul
    (Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (h0 _) _) fun _ _ ↦
      pow_le_pow_left₀ (h0 _) (h1 _) _)
    (Finset.prod_le_prod₀ (fun _ _ ↦ h0 _) fun _ _ ↦ h1 _) (Finset.prod_nonneg fun _ _ ↦ h0 _)
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg ((h0 _).trans (h1 _)) _)

/-- **The product splits along any set `Q`.** -/
theorem placeProd_inter_mul_diff (Q : Set (AbsoluteValue K ℝ)) (g : AbsoluteValue K ℝ → ℝ) :
    placeProd S (T ∩ Q) g * placeProd S (T \ Q) g = placeProd S T g := by
  have h : ∀ v, (T ∩ Q).mulIndicator g v * (T \ Q).mulIndicator g v = T.mulIndicator g v :=
    fun v ↦ by
      by_cases hT : v ∈ T <;> by_cases hQ : v ∈ Q <;> simp [hT, hQ]
  simp only [placeProd, ← h, mul_pow, Finset.prod_mul_distrib]
  ring

/-- **The product formula for a nonzero `S`-integer**: its sizes at the places of `S∞ ∪ S`
multiply to at least `1`. -/
theorem one_le_placeProd_univ_of_mem_integer {a : K}
    (ha : a ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) (ha0 : a ≠ 0) :
    1 ≤ placeProd S Set.univ (fun v ↦ v a) := by
  have h := mulHeight_le_prod_of_forall_mem_integer S (x := fun _ : Unit ↦ a)
    (fun h ↦ ha0 (congrFun h ())) fun _ ↦ ha
  rw [mulHeight_eq_one_of_subsingleton] at h
  refine h.trans_eq ?_
  simp only [ciSup_const, placeProd, Set.mulIndicator_univ]
  rfl

/-- **The product formula for a nonzero algebraic integer**: its sizes at the places of `S∞ ∪ S`
multiply to at least `1`. -/
theorem one_le_placeProd_univ {a : K} (ha : IsIntegral ℤ a) (ha0 : a ≠ 0) :
    1 ≤ placeProd S Set.univ (fun v ↦ v a) :=
  one_le_placeProd_univ_of_mem_integer S (mem_integer_of_isIntegral ha) ha0

/-- **The product of the sup norms of a multiple** `β x` is the product for `β` times that
for `x`. -/
theorem placeProd_univ_iSup_mul {ι : Type*} (β : K) (x : ι → K) :
    placeProd S Set.univ (fun v ↦ ⨆ i, v (β * x i)) =
      placeProd S Set.univ (fun v ↦ v β) * placeProd S Set.univ (fun v ↦ ⨆ i, v (x i)) := by
  rw [← placeProd_mul]
  refine placeProd_congr S _ fun v _ ↦ ?_
  simp only [map_mul]
  exact (Real.mul_iSup_of_nonneg (apply_nonneg _ _) _).symm

/-- **The `S`-product formula** in the notation of `NumberField.placeProd`. -/
theorem placeProd_univ_eq_one_of_mem_unit {u : Kˣ}
    (hu : u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    placeProd S Set.univ (fun v ↦ v (u : K)) = 1 := by
  refine Eq.trans ?_ (prod_apply_eq_one_of_mem_unit S hu)
  simp only [placeProd, Set.mulIndicator_univ]
  rfl

/-- **Multiplying by an `S`-unit does not change the product over `S∞ ∪ S`.** -/
theorem placeProd_univ_mul_unit (a : K) {u : Kˣ}
    (hu : u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    placeProd S Set.univ (fun v ↦ v (a * u)) = placeProd S Set.univ (fun v ↦ v a) := by
  simp only [map_mul]
  rw [placeProd_mul, placeProd_univ_eq_one_of_mem_unit S hu, mul_one]

/-- **The height of a tuple of `S`-integers is at most its product over `S∞ ∪ S`.** -/
theorem mulHeight_le_placeProd_univ {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0)
    (hxS : ∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) :
    mulHeight x ≤ placeProd S Set.univ (fun v ↦ ⨆ i, v (x i)) := by
  refine (mulHeight_le_prod_of_forall_mem_integer S hx hxS).trans_eq ?_
  simp only [placeProd, Set.mulIndicator_univ]
  rfl

/-- **The product over a finite family** of functions is the product of the products. -/
theorem placeProd_prod {α : Type*} (s : Finset α) (f : α → AbsoluteValue K ℝ → ℝ) :
    placeProd S T (fun v ↦ ∏ a ∈ s, f a v) = ∏ a ∈ s, placeProd S T (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [placeProd]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    rw [placeProd_mul, ih]

open scoped Classical in
/-- **The height splits into the product over `S∞ ∪ S` and the primes off `S`.** -/
theorem mulHeight_eq_placeProd_mul_finprod {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    mulHeight x = placeProd S Set.univ (fun v ↦ ⨆ i, v (x i)) *
      ∏ᶠ P : HeightOneSpectrum (𝓞 K), if P ∈ S then 1 else ⨆ i, FinitePlace.mk P (x i) := by
  set F : HeightOneSpectrum (𝓞 K) → ℝ := fun P ↦ ⨆ i, FinitePlace.mk P (x i) with hF
  have h1 : Function.HasFiniteMulSupport fun P ↦ if P ∈ S then F P else 1 :=
    S.finite_toSet.subset fun P hP ↦ by
      by_contra h
      exact hP (by simp [show P ∉ S by simpa using h])
  have h2 : Function.HasFiniteMulSupport fun P ↦ if P ∈ S then 1 else F P :=
    (hasFiniteMulSupport_iSup_mk hx).subset fun P hP ↦ by
      rw [Function.mem_mulSupport] at hP ⊢
      split_ifs at hP
      · exact absurd rfl hP
      · exact hP
  have hS : ∏ᶠ P, (if P ∈ S then F P else 1) = ∏ P ∈ S, F P := by
    rw [finprod_eq_finsetProd_of_mulSupport_subset _ (s := S) fun P hP ↦ ?_]
    · exact Finset.prod_congr rfl fun P hP ↦ by simp [hP]
    · by_contra h
      exact hP (by simp [show P ∉ S by simpa using h])
  have hsplit : ∏ᶠ P, F P = (∏ P ∈ S, F P) * ∏ᶠ P, (if P ∈ S then 1 else F P) := by
    rw [← hS, ← finprod_mul_distrib h1 h2]
    exact finprod_congr fun P ↦ by split_ifs <;> simp
  rw [NumberField.mulHeight_eq hx, finprod_iSup_eq, hsplit, ← mul_assoc]
  simp only [placeProd, Set.mulIndicator_univ]
  rfl

open scoped Classical in
/-- **Multiplying the coordinates by `S`-units changes the height only over `S∞ ∪ S`**: off `S`
the units have absolute value `1`, so `H(α u) / H(α)` is the ratio of the products over
`S∞ ∪ S` of the sup norms. -/
theorem mulHeight_mul_unit_mul_placeProd {ι : Type*} [Finite ι] {α : ι → K} (hα : α ≠ 0)
    (u : ι → Kˣ) (hu : ∀ i, u i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    mulHeight (fun i ↦ α i * u i) * placeProd S Set.univ (fun v ↦ ⨆ i, v (α i)) =
      mulHeight α * placeProd S Set.univ (fun v ↦ ⨆ i, v (α i * u i)) := by
  have hαu : (fun i ↦ α i * (u i : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hα
    exact Function.ne_iff.mpr ⟨i, mul_ne_zero hi (u i).ne_zero⟩
  have hoff : (∏ᶠ P : HeightOneSpectrum (𝓞 K),
      if P ∈ S then 1 else ⨆ i, FinitePlace.mk P (α i * u i)) =
      ∏ᶠ P : HeightOneSpectrum (𝓞 K), if P ∈ S then 1 else ⨆ i, FinitePlace.mk P (α i) :=
    finprod_congr fun P ↦ by
      split_ifs with hP
      · rfl
      · refine iSup_congr fun i ↦ ?_
        have h1 : FinitePlace.mk P (u i : K) = 1 :=
          (FinitePlace.mk_apply_eq_one_iff P _).2
            (Set.unit_valuation_eq_one (S : Set (HeightOneSpectrum (𝓞 K))) K ⟨u i, hu i⟩
              (by simpa using hP))
        rw [map_mul, h1, mul_one]
  rw [mulHeight_eq_placeProd_mul_finprod S hαu, mulHeight_eq_placeProd_mul_finprod S hα, hoff]
  ring

open scoped Classical in
/-- **A tuple with a coordinate `1` has height at least its product over `S∞ ∪ S`**: off `S` its
sup norm is at least `1`. -/
theorem placeProd_iSup_le_mulHeight_of_eq_one {ι : Type*} [Finite ι] {x : ι → K} {i₀ : ι}
    (h : x i₀ = 1) : placeProd S Set.univ (fun v ↦ ⨆ i, v (x i)) ≤ mulHeight x := by
  have hx : x ≠ 0 := fun h0 ↦ one_ne_zero (h.symm.trans (congrFun h0 i₀))
  rw [mulHeight_eq_placeProd_mul_finprod S hx]
  refine le_mul_of_one_le_right
    (placeProd_nonneg S _ fun v _ ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
    (finprod_induction (1 ≤ ·) le_rfl (fun a b ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb)
      fun P ↦ ?_)
  split_ifs
  · exact le_rfl
  · exact Finite.le_ciSup_of_le i₀ (by rw [h, map_one])

/-- The house of a coordinate is at most the size of the tuple. -/
theorem house_le_iSup_house {ι : Type*} [Finite ι] (x : ι → K) (i : ι) :
    house (x i) ≤ ⨆ j, house (x j) :=
  le_ciSup (f := fun j ↦ house (x j)) (Finite.bddAbove_range _) i

/-- **The size of a tuple of algebraic integers with a nonzero coordinate is at least `1`.** -/
theorem one_le_iSup_house {ι : Type*} [Finite ι] {x : ι → K} {i : ι} (hi : IsIntegral ℤ (x i))
    (hi0 : x i ≠ 0) : 1 ≤ ⨆ j, house (x j) :=
  (one_le_house_of_isIntegral hi hi0).trans (house_le_iSup_house x i)

/-- **The height of a tuple of algebraic integers is at most its size to the degree**:
`H(x) ≤ ‖x‖ ^ [K : ℚ]`, Evertse's (4)(ii) in the easy direction. -/
theorem mulHeight_le_iSup_house_pow {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0)
    (hint : ∀ i, IsIntegral ℤ (x i)) :
    mulHeight x ≤ (⨆ i, house (x i)) ^ finrank ℚ K := by
  have h := mulHeight_le_prod_of_forall_mem_integer (∅ : Finset (HeightOneSpectrum (𝓞 K))) hx
    fun i ↦ mem_integer_of_isIntegral (hint i)
  rw [Finset.prod_empty, mul_one] at h
  refine h.trans ?_
  rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  have h0 : ∀ v : InfinitePlace K, 0 ≤ ⨆ i, v (x i) :=
    fun v ↦ Real.iSup_nonneg fun i ↦ apply_nonneg _ _
  refine Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (h0 v) _) fun v _ ↦
    pow_le_pow_left₀ (h0 v) ?_ _
  exact ciSup_mono (Finite.bddAbove_range _) fun i ↦
    (v.norm_embedding_eq (x i)).symm.le.trans (norm_embedding_le_house _ _)

/-- **Finitely many cases, one constant.** If each of finitely many cases admits a positive
constant `C` with `C * f x ≤ g x`, then one positive constant serves them all. -/
theorem exists_pos_forall_le_of_finite {α β : Type*} {s : Set β} (hs : s.Finite)
    {f g : α → ℝ} (hf : ∀ x, 0 ≤ f x) {A : β → α → Prop}
    (hA : ∀ b ∈ s, ∃ C > 0, ∀ x, A b x → C * f x ≤ g x) :
    ∃ C > 0, ∀ x, (∃ b ∈ s, A b x) → C * f x ≤ g x := by
  classical
  obtain ⟨t, rfl⟩ := hs.exists_finset_coe
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun x ⟨b, hb, _⟩ ↦ absurd hb (by simp)⟩
  | insert a t _ ih =>
    obtain ⟨C₁, hC₁, h₁⟩ := ih t.finite_toSet fun b hb ↦ hA b (by simp [Finset.mem_coe.mp hb])
    obtain ⟨C₂, hC₂, h₂⟩ := hA a (by simp)
    refine ⟨min C₁ C₂, lt_min hC₁ hC₂, fun x ⟨b, hb, hbx⟩ ↦ ?_⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (hf x)).trans (h₂ x hbx)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hf x)).trans (h₁ x ⟨b, hb, hbx⟩)

end NumberField

end EvertsePortDiophantineApproximationPlaceProd

/- Upstream proof source: DiophantineApproximation.SumForms. -/
section EvertsePortDiophantineApproximationSumForms

open IsDedekindDomain Height Module

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The forms of Evertse's proof.** At a place `v` with `r v = some a`, the coordinates with the
`a`-th replaced by the sum of all of them; at a place with `r v = none`, the coordinates. -/
noncomputable def sumForms (r : AbsoluteValue K ℝ → Option ι) :
    AbsoluteValue K ℝ → ι → Dual K (ι → K) :=
  fun v ↦ match r v with
  | none => fun i ↦ LinearMap.proj i
  | some a => Function.update (fun i ↦ LinearMap.proj i) a (∑ j, LinearMap.proj j)

omit [NumberField K] in
/-- **The forms are linearly independent at every place.** -/
theorem linearIndependent_sumForms (r : AbsoluteValue K ℝ → Option ι) (v : AbsoluteValue K ℝ) :
    LinearIndependent K (sumForms r v) := by
  unfold sumForms
  cases r v with
  | none =>
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have h := congrArg (fun φ : Dual K (ι → K) ↦ φ (Pi.single k 1)) hg
    simpa [LinearMap.sum_apply, Pi.single_apply] using h
  | some a =>
    set F := Function.update (fun i ↦ (LinearMap.proj i : Dual K (ι → K))) a
      (∑ j, LinearMap.proj j) with hF
    have hval : ∀ i k, F i (Pi.single k 1) = if i = a then 1 else if i = k then 1 else 0 := by
      intro i k
      by_cases hi : i = a
      · subst hi
        simp [hF, Pi.single_apply]
      · simp [hF, hi, Pi.single_apply]
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hev : ∀ k, ∑ i, g i * F i (Pi.single k 1) = 0 := by
      intro k
      have h := congrArg (fun φ : Dual K (ι → K) ↦ φ (Pi.single k 1)) hg
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply] using h
    have h0 : g a = 0 := by
      have h := hev a
      rw [Finset.sum_eq_single a (fun i _ hi ↦ by simp [hval, hi]) (by simp)] at h
      simpa [hval] using h
    intro k
    by_cases hk : k = a
    · rwa [hk]
    · have h := hev k
      rw [Finset.sum_eq_add a k (Ne.symm hk) (fun i _ ⟨hia, hik⟩ ↦ by simp [hval, hia, hik])
        (by simp) (by simp)] at h
      simpa [hval, hk, h0] using h

omit [NumberField K] in
/-- **The forms at one place, at a point.** When `r v = some a` and the `a`-th coordinate is the
largest at `v`, multiplying by it turns the product of the forms into the size of the sum times
the product of the coordinates. -/
theorem prod_sumForms_mul (r : AbsoluteValue K ℝ → Option ι) (x : ι → K)
    (v : AbsoluteValue K ℝ) (hr : ∀ i, r v = some i → v (x i) = ⨆ j, v (x j)) :
    (∏ i, v (sumForms r v i x)) *
        {w | (r w).isSome}.mulIndicator (fun w ↦ ⨆ j, w (x j)) v =
      {w | (r w).isSome}.mulIndicator (fun w ↦ w (∑ j, x j)) v * ∏ i, v (x i) := by
  cases h : r v with
  | none =>
    have hv : v ∉ {w | (r w).isSome} := by simp [h]
    rw [Set.mulIndicator_of_notMem hv, Set.mulIndicator_of_notMem hv]
    simp [sumForms, h]
  | some a =>
    have hv : v ∈ {w | (r w).isSome} := by simp [h]
    rw [Set.mulIndicator_of_mem hv, Set.mulIndicator_of_mem hv, ← hr a h]
    have hfun : (fun i ↦ v (sumForms r v i x)) =
        Function.update (fun i ↦ v (x i)) a (v (∑ j, x j)) := by
      funext i
      by_cases hi : i = a
      · subst hi
        simp [sumForms, h]
      · simp [sumForms, h, hi]
    rw [show (∏ i, v (sumForms r v i x)) = ∏ i, Function.update (fun i ↦ v (x i)) a
      (v (∑ j, x j)) i from congrArg (fun f ↦ ∏ i, f i) hfun,
      Finset.prod_update_of_mem (Finset.mem_univ a), ← Finset.mul_prod_erase _ _
        (Finset.mem_univ a), Finset.sdiff_singleton_eq_erase]
    ring

/-- **The product of Evertse's forms at a point.** With `T` the places where `r` is defined and
`r` choosing the largest coordinate at each of them, the affine product of the forms times the
product over `T` of the largest coordinates is the product over `S∞ ∪ S` of the coordinates times
the product over `T` of the sum. -/
theorem affineProd_sumForms_mul (S : Finset (HeightOneSpectrum (𝓞 K)))
    (r : AbsoluteValue K ℝ → Option ι) (x : ι → K)
    (hr : ∀ v i, r v = some i → v (x i) = ⨆ j, v (x j)) :
    affineProd S (fun v ↦ v) (sumForms r) x *
        placeProd S {w | (r w).isSome} (fun w ↦ ⨆ j, w (x j)) =
      (∏ i, placeProd S Set.univ (fun w ↦ w (x i))) *
        placeProd S {w | (r w).isSome} (fun w ↦ w (∑ j, x j)) := by
  have key := fun v ↦ prod_sumForms_mul r x v (hr v)
  have hU : ∏ i, placeProd S Set.univ (fun w ↦ w (x i)) =
      (∏ v : InfinitePlace K, (∏ i, v.1 (x i)) ^ v.mult) *
        ∏ P ∈ S, ∏ i, (FinitePlace.mk P).1 (x i) := by
    simp only [placeProd, Set.mulIndicator_univ, Finset.prod_mul_distrib]
    congr 1
    · rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun v _ ↦ Finset.prod_pow _ _ _
    · exact Finset.prod_comm
  rw [hU]
  unfold affineProd placeProd
  change (∏ v : InfinitePlace K, (∏ i, v.1 (sumForms r v.1 i x)) ^ v.mult) *
      (∏ P ∈ S, ∏ i, (FinitePlace.mk P).1 (sumForms r (FinitePlace.mk P).1 i x)) *
    ((∏ v : InfinitePlace K, {w | (r w).isSome}.mulIndicator (fun w ↦ ⨆ j, w (x j)) v.1
        ^ v.mult) *
      ∏ P ∈ S, {w | (r w).isSome}.mulIndicator (fun w ↦ ⨆ j, w (x j)) (FinitePlace.mk P).1) = _
  calc _ = (∏ v : InfinitePlace K, ((∏ i, v.1 (sumForms r v.1 i x)) *
            {w | (r w).isSome}.mulIndicator (fun w ↦ ⨆ j, w (x j)) v.1) ^ v.mult) *
          ∏ P ∈ S, ((∏ i, (FinitePlace.mk P).1 (sumForms r (FinitePlace.mk P).1 i x)) *
            {w | (r w).isSome}.mulIndicator (fun w ↦ ⨆ j, w (x j)) (FinitePlace.mk P).1) := by
        simp only [mul_pow, Finset.prod_mul_distrib]
        ring
    _ = (∏ v : InfinitePlace K, ({w | (r w).isSome}.mulIndicator (fun w ↦ w (∑ j, x j)) v.1 *
            ∏ i, v.1 (x i)) ^ v.mult) *
          ∏ P ∈ S, ({w | (r w).isSome}.mulIndicator (fun w ↦ w (∑ j, x j)) (FinitePlace.mk P).1 *
            ∏ i, (FinitePlace.mk P).1 (x i)) := by
        congr 1
        · exact Finset.prod_congr rfl fun v _ ↦ by rw [key]
        · exact Finset.prod_congr rfl fun P _ ↦ key _
    _ = _ := by
        simp only [mul_pow, Finset.prod_mul_distrib]
        ring

omit [NumberField K] in
/-- **The forms at one place on the hyperplane `y₁ + ⋯ + y_{n+1} = 0`.** With `none` the
coordinate `y_{n+1}` and the forms in `y₁, …, yₙ`, the sum form is `−y_{n+1}`, so the forms at `v`
are the `y_o` with `o ≠ r v`: their product times `‖y_{r v}‖_v` is the product of all the
coordinates. No choice of largest coordinate is needed. -/
theorem prod_sumForms_mul_eq_prod_option (r : AbsoluteValue K ℝ → Option ι)
    (v : AbsoluteValue K ℝ) {y : Option ι → K} (hy : ∑ o, y o = 0) :
    (∏ i, v (sumForms r v i fun i ↦ y (some i))) * v (y (r v)) = ∏ o, v (y o) := by
  rw [Fintype.prod_option]
  have hsum : v (∑ j, y (some j)) = v (y none) := by
    rw [Fintype.sum_option, add_comm, add_eq_zero_iff_eq_neg] at hy
    rw [hy, map_neg_eq_map]
  cases h : r v with
  | none => simp [sumForms, h, mul_comm]
  | some a =>
    have hfun : (fun i ↦ v (sumForms r v i fun i ↦ y (some i))) =
        Function.update (fun i ↦ v (y (some i))) a (v (y none)) := by
      funext i
      by_cases hi : i = a
      · subst hi
        simp [sumForms, h, hsum]
      · simp [sumForms, h, hi]
    rw [show (∏ i, v (sumForms r v i fun i ↦ y (some i))) = ∏ i, Function.update
      (fun i ↦ v (y (some i))) a (v (y none)) i from congrArg (fun f ↦ ∏ i, f i) hfun,
      Finset.prod_update_of_mem (Finset.mem_univ a), ← Finset.mul_prod_erase _ _
        (Finset.mem_univ a), Finset.sdiff_singleton_eq_erase]
    ring

/-- **The product of the forms on the hyperplane `y₁ + ⋯ + y_{n+1} = 0`** (Schlickewei's (3.11),
(3.14)). For any choice `r`, the affine product of the sum forms at `(y₁, …, yₙ)` times the product
over `S∞ ∪ S` of `‖y_{r v}‖_v` is the product over `S∞ ∪ S` of all the coordinates. -/
theorem affineProd_sumForms_mul_eq_prod_option (S : Finset (HeightOneSpectrum (𝓞 K)))
    (r : AbsoluteValue K ℝ → Option ι) {y : Option ι → K} (hy : ∑ o, y o = 0) :
    affineProd S (fun v ↦ v) (sumForms r) (fun i ↦ y (some i)) *
        placeProd S Set.univ (fun v ↦ v (y (r v))) =
      ∏ o, placeProd S Set.univ (fun v ↦ v (y o)) := by
  have key := fun v ↦ prod_sumForms_mul_eq_prod_option r v hy
  have hU : ∏ o, placeProd S Set.univ (fun w ↦ w (y o)) =
      (∏ v : InfinitePlace K, (∏ o, v.1 (y o)) ^ v.mult) *
        ∏ P ∈ S, ∏ o, (FinitePlace.mk P).1 (y o) := by
    simp only [placeProd, Set.mulIndicator_univ, Finset.prod_mul_distrib]
    congr 1
    · rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun v _ ↦ Finset.prod_pow _ _ _
    · exact Finset.prod_comm
  rw [hU]
  unfold affineProd placeProd
  simp only [Set.mulIndicator_univ, Algebra.algebraMap_self, RingHom.id_apply]
  calc _ = (∏ v : InfinitePlace K, ((∏ i, v.1 (sumForms r v.1 i fun i ↦ y (some i))) *
            v.1 (y (r v.1))) ^ v.mult) *
          ∏ P ∈ S, ((∏ i, (FinitePlace.mk P).1
            (sumForms r (FinitePlace.mk P).1 i fun i ↦ y (some i))) *
            (FinitePlace.mk P).1 (y (r (FinitePlace.mk P).1))) := by
        simp only [mul_pow, Finset.prod_mul_distrib]
        ring
    _ = _ := by simp only [key]

omit [NumberField K] in
/-- **On the hyperplane, every form is at most the sup norm of `(y₁, …, yₙ)`** at a place where
`r v` names a largest of the `n + 1` coordinates: the sum form is `−y_{n+1}`, and
`‖y_{n+1}‖_v ≤ ‖y_{r v}‖_v`. -/
theorem apply_sumForms_le_iSup (r : AbsoluteValue K ℝ → Option ι) (v : AbsoluteValue K ℝ)
    {y : Option ι → K} (hy : ∑ o, y o = 0) (hr : v (y (r v)) = ⨆ o, v (y o)) (i : ι) :
    v (sumForms r v i fun i ↦ y (some i)) ≤ ⨆ j, v (y (some j)) := by
  have hle : ∀ j, v (y (some j)) ≤ ⨆ j, v (y (some j)) := fun j ↦
    le_ciSup (f := fun j ↦ v (y (some j))) (Finite.bddAbove_range _) j
  have hsum : v (∑ j, y (some j)) = v (y none) := by
    rw [Fintype.sum_option, add_comm, add_eq_zero_iff_eq_neg] at hy
    rw [hy, map_neg_eq_map]
  cases h : r v with
  | none => simpa [sumForms, h] using hle i
  | some a =>
    rw [h] at hr
    by_cases hi : i = a
    · subst hi
      have hval : v (sumForms r v i fun i ↦ y (some i)) = v (y none) := by
        simp [sumForms, h, hsum]
      rw [hval]
      exact (le_ciSup (f := fun o ↦ v (y o)) (Finite.bddAbove_range _) none).trans
        (hr.symm.le.trans (hle i))
    · simpa [sumForms, h, hi] using hle i

omit [NumberField K] in
/-- **The forms have determinant `1`** at every place: the identity with one row replaced by the
sum of all rows. -/
theorem det_pi_sumForms (r : AbsoluteValue K ℝ → Option ι) (v : AbsoluteValue K ℝ) :
    LinearMap.det (LinearMap.pi (sumForms r v)) = 1 := by
  unfold sumForms
  cases r v with
  | none =>
    have h : LinearMap.pi (fun i ↦ (LinearMap.proj i : Dual K (ι → K))) = LinearMap.id := by
      ext; simp
    rw [h, LinearMap.det_id]
  | some a =>
    rw [← LinearMap.det_toMatrix (Pi.basisFun K ι)]
    have hM : LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K ι) (LinearMap.pi
        (Function.update (fun i ↦ (LinearMap.proj i : Dual K (ι → K))) a
          (∑ j, LinearMap.proj j))) =
        (1 : Matrix ι ι K).updateRow a (∑ k, (1 : K) • (1 : Matrix ι ι K) k) := by
      ext i j
      rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
      by_cases hi : i = a
      · subst hi
        simp only [Matrix.updateRow_self, one_smul]
        rw [show (∑ k, (1 : Matrix ι ι K) k) = fun j ↦ ∑ k, (1 : Matrix ι ι K) k j from
          funext fun j ↦ Finset.sum_apply j _ _]
        simp [Pi.single_apply, Matrix.one_apply]
      · simp [hi, Pi.single_apply, Matrix.one_apply]
    rw [hM, Matrix.det_updateRow_sum, Matrix.det_one, smul_eq_mul, mul_one]

omit [NumberField K] in
/-- **The sup norm is at most `n` times the largest form** at every place: the replaced
coordinate is the sum form minus the others. -/
theorem iSup_le_card_mul_iSup_sumForms (r : AbsoluteValue K ℝ → Option ι)
    (v : AbsoluteValue K ℝ) (y : ι → K) :
    ⨆ j, v (y j) ≤ Fintype.card ι * ⨆ i, v (sumForms r v i y) := by
  set M := ⨆ i, v (sumForms r v i y) with hM
  have hle : ∀ i, v (sumForms r v i y) ≤ M := fun i ↦
    le_ciSup (f := fun i ↦ v (sumForms r v i y)) (Finite.bddAbove_range _) i
  have hM0 : 0 ≤ M := Real.iSup_nonneg fun _ ↦ v.nonneg _
  refine Real.iSup_le (fun j ↦ ?_) (by positivity)
  have hn : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨j⟩)
  have hoth : ∀ i, r v ≠ some i → v (y i) ≤ M := fun i hi ↦ by
    have := hle i
    cases h : r v with
    | none => simpa [sumForms, h] using this
    | some a =>
      have hia : i ≠ a := fun e ↦ hi (by rw [h, e])
      simpa [sumForms, h, hia] using this
  by_cases hj : r v = some j
  · have hsum : v (∑ i, y i) ≤ M := by simpa [sumForms, hj] using hle j
    have he : y j = (∑ i, y i) - ∑ i ∈ Finset.univ.erase j, y i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      ring
    have hrest : ∑ i ∈ Finset.univ.erase j, v (y i) ≤ ∑ _i ∈ Finset.univ.erase j, M :=
      Finset.sum_le_sum fun i hi ↦ hoth i fun h ↦
        Finset.ne_of_mem_erase hi (Option.some_injective _ (hj.symm.trans h)).symm
    have hcard : ((Finset.univ.erase j).card : ℝ) + 1 = Fintype.card ι := by
      exact_mod_cast Finset.card_erase_add_one (Finset.mem_univ j)
    rw [Finset.sum_const, nsmul_eq_mul] at hrest
    calc v (y j) = v ((∑ i, y i) + -∑ i ∈ Finset.univ.erase j, y i) := by
          rw [← sub_eq_add_neg, ← he]
      _ ≤ v (∑ i, y i) + v (∑ i ∈ Finset.univ.erase j, y i) := by
          rw [← map_neg_eq_map v (∑ i ∈ Finset.univ.erase j, y i)]
          exact v.add_le _ _
      _ ≤ M + ∑ i ∈ Finset.univ.erase j, v (y i) := by gcongr; exact v.sum_le _ _
      _ ≤ Fintype.card ι * M := by rw [← hcard]; linarith
  · exact (hoth j hj).trans (le_mul_of_one_le_left hM0 hn)

omit [NumberField K] in
/-- **On the hyperplane with nonzero coordinates, no form vanishes**: the forms are coordinates of
`y`, and the sum form is `−y_{n+1}`. -/
theorem sumForms_ne_zero (r : AbsoluteValue K ℝ → Option ι) (v : AbsoluteValue K ℝ)
    {y : Option ι → K} (hy : ∑ o, y o = 0) (hy0 : ∀ o, y o ≠ 0) (i : ι) :
    sumForms r v i (fun i ↦ y (some i)) ≠ 0 := by
  have hsum : ∑ j, y (some j) = -y none := by
    rw [Fintype.sum_option, add_comm, add_eq_zero_iff_eq_neg] at hy
    exact hy
  cases h : r v with
  | none => simpa [sumForms, h] using hy0 (some i)
  | some a =>
    by_cases hi : i = a
    · subst hi
      simpa [sumForms, h, hsum] using hy0 none
    · simpa [sumForms, h, hi] using hy0 (some i)

omit [NumberField K] in
/-- **Every form is one of `n + 1`**: a coordinate or the sum of all of them. -/
theorem sumForms_mem_range (r : AbsoluteValue K ℝ → Option ι) (v : AbsoluteValue K ℝ) (i : ι) :
    sumForms r v i ∈
      Set.range fun o : Option ι ↦ o.elim (∑ j, LinearMap.proj j) fun j ↦ LinearMap.proj j := by
  cases h : r v with
  | none => exact ⟨some i, by simp [sumForms, h]⟩
  | some a =>
    by_cases hi : i = a
    · subst hi
      exact ⟨none, by simp [sumForms, h]⟩
    · exact ⟨some i, by simp [sumForms, h, hi]⟩

omit [NumberField K] in
/-- **The coefficients of a form are `0` or `1`.** -/
theorem sumForms_basisFun (r : AbsoluteValue K ℝ → Option ι) (v : AbsoluteValue K ℝ) (i j : ι) :
    sumForms r v i (Pi.basisFun K ι j) = 0 ∨ sumForms r v i (Pi.basisFun K ι j) = 1 := by
  obtain ⟨o, ho⟩ := sumForms_mem_range r v i
  rw [← ho]
  cases o with
  | none => exact Or.inr (by simp)
  | some k =>
    by_cases hk : j = k
    · exact Or.inr (by simp [hk])
    · exact Or.inl (by simp [Ne.symm hk])

omit [NumberField K] in
/-- **On the hyperplane, every form is a coordinate up to sign**: at `v` the `i`-th form has the
size of `y_{n+1}` if it is the sum form (`r v = some i`), and of `yᵢ` otherwise. -/
theorem apply_sumForms_eq (r : AbsoluteValue K ℝ → Option ι) (v : AbsoluteValue K ℝ)
    {y : Option ι → K} (hy : ∑ o, y o = 0) (i : ι) :
    v (sumForms r v i fun i ↦ y (some i)) = v (y (if r v = some i then none else some i)) := by
  have hsum : v (∑ j, y (some j)) = v (y none) := by
    rw [Fintype.sum_option, add_comm, add_eq_zero_iff_eq_neg] at hy
    rw [hy, map_neg_eq_map]
  cases h : r v with
  | none => simp [sumForms, h]
  | some a =>
    by_cases hi : i = a
    · subst hi
      simp [sumForms, h, hsum]
    · simp [sumForms, h, hi, Ne.symm hi]

omit [NumberField K] in
/-- **The forms at `n` points have the determinant of the points**, the forms having
determinant `1` (`NumberField.det_pi_sumForms`). -/
theorem det_sumForms_apply (r : AbsoluteValue K ℝ → Option ι) (v : AbsoluteValue K ℝ)
    (y : ι → ι → K) :
    (Matrix.of fun i j ↦ sumForms r v i (y j)).det = (Pi.basisFun K ι).det y := by
  have hM : (Matrix.of fun i j ↦ sumForms r v i (y j)) =
      LinearMap.toMatrix' (LinearMap.pi (sumForms r v)) * (Matrix.of y).transpose := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, LinearMap.toMatrix'_apply, LinearMap.pi_apply,
      Matrix.transpose_apply]
    conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ (sumForms r v i)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
    congr 2
    funext l
    rw [Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  rw [hM, Matrix.det_mul, LinearMap.det_toMatrix', det_pi_sumForms, one_mul,
    Matrix.det_transpose, Pi.basisFun_det_apply]

omit [DecidableEq ι] in
/-- **The point on the hyperplane from its first `n` coordinates**:
`H(y₁, …, yₙ, −(y₁ + ⋯ + yₙ)) ≤ n ^ [K : ℚ] H(y₁, …, yₙ)`. At an archimedean place the new
coordinate is at most `n` times the largest one, at a nonarchimedean place at most the largest. -/
theorem mulHeight_elim_neg_sum_le [Nonempty ι] (z : ι → K) :
    mulHeight (fun o : Option ι ↦ o.elim (-∑ i, z i) z) ≤
      (Fintype.card ι : ℝ) ^ finrank ℚ K * mulHeight z := by
  have hn : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  rcases eq_or_ne z 0 with rfl | hz
  · have : (fun o : Option ι ↦ o.elim (-∑ i, (0 : ι → K) i) 0) = 0 := by
      funext o
      cases o <;> simp
    rw [this, mulHeight_zero, mulHeight_zero, mul_one]
    exact one_le_pow₀ hn
  have hz' : Finsupp.equivFunOnFinite.symm z ≠ 0 := fun h ↦
    hz (by rw [← Finsupp.coe_equivFunOnFinite_symm z, h, Finsupp.coe_zero])
  have hle : ∀ v : AbsoluteValue K ℝ, ∀ c : ℝ, (∀ i, v (z i) ≤ c * ⨆ j, v (z j)) →
      v (-∑ i, z i) ≤ c * ⨆ j, v (z j) →
      (⨆ o : Option ι, v (o.elim (-∑ i, z i) z)) ≤ c * ⨆ j, v (z j) := fun v c h1 h2 ↦ by
    have : Nonempty (Option ι) := ⟨none⟩
    exact ciSup_le fun o ↦ by cases o with
      | none => exact h2
      | some i => exact h1 i
  have hsup : ∀ v : AbsoluteValue K ℝ, ∀ i, v (z i) ≤ ⨆ j, v (z j) := fun v i ↦
    le_ciSup (f := fun j ↦ v (z j)) (Finite.bddAbove_range _) i
  have h := Finsupp.mulHeight_le_pow_of_forall_iSup_le (p := 1)
    (z := Finsupp.equivFunOnFinite.symm fun o : Option ι ↦ o.elim (-∑ i, z i) z) hz' hn
    (fun v _ ↦ by
      simp only [Finsupp.coe_equivFunOnFinite_symm, pow_one]
      refine hle v _ (fun i ↦ (hsup v i).trans (le_mul_of_one_le_left
        (Real.iSup_nonneg fun _ ↦ v.nonneg _) hn)) ?_
      rw [map_neg_eq_map]
      calc v (∑ i, z i) ≤ ∑ i, v (z i) := v.sum_le _ _
        _ ≤ ∑ _i : ι, ⨆ j, v (z j) := Finset.sum_le_sum fun i _ ↦ hsup v i
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ])
    (fun v hv ↦ by
      simp only [Finsupp.coe_equivFunOnFinite_symm, pow_one]
      rw [← one_mul (⨆ j, v (z j))]
      refine hle v 1 (fun i ↦ (one_mul (⨆ j, v (z j))).symm ▸ hsup v i) ?_
      rw [map_neg_eq_map, one_mul]
      obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
      refine ((AdmissibleAbsValues.isNonarchimedean v hv).apply_sum_le_sup
        Finset.univ_nonempty).trans (Finset.sup'_le _ _ fun i _ ↦ hsup v i))
  rw [← Finsupp.mulHeight_coe_eq, ← Finsupp.mulHeight_coe_eq, pow_one,
    totalWeight_eq_finrank] at h
  simpa using h

end NumberField

end EvertsePortDiophantineApproximationSumForms


end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan

Proof port from rwst/Subspace-Theorems at commit
2fc7bea12d398fbc8ea758ecb8516efe8e3ef33d.
The complete Apache 2.0 license is retained at port/upstream/LICENSE.
The accepted RationalSubspaceCore12 chain supplies its original declarations;
this file adds only the proof portions needed for Evertse's rational corollary.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

/- Upstream proof source: Evertse1984.SumForms. -/
section EvertsePortEvertse1984SumForms

open IsDedekindDomain Height Module

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **The Subspace step of Evertse's proof.** For a choice `r` of largest coordinates at the
places `T = {v | r v ≠ none}` and `ε > 0`, the points of `𝓞_Kⁿ⁺¹` with nonzero coordinates, the
largest coordinate at each `v ∈ T` the one `r` names, and

```text
(∏_{k} ∏_{v ∈ S} ‖x_k‖_v) · ∏_{v ∈ T} ‖x₀ + ⋯ + xₘ‖_v ≤ (∏_{v ∈ T} max_k ‖x_k‖_v) · ‖x‖ ^ (-ε)
```

(Evertse's (20)) lie in finitely many proper subspaces. -/
theorem exists_finset_submodule_of_prod_placeProd_le [Nontrivial ι]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (r : AbsoluteValue K ℝ → Option ι) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ Ws : Finset (Submodule K (ι → K)), (∀ W ∈ Ws, W ≠ ⊤) ∧
      ∀ x : ι → K, (∀ i, IsIntegral ℤ (x i)) → (∀ i, x i ≠ 0) →
        (∀ v i, r v = some i → v (x i) = ⨆ j, v (x j)) →
        (∏ i, placeProd S Set.univ (fun w ↦ w (x i))) *
            placeProd S {w | (r w).isSome} (fun w ↦ w (∑ j, x j)) ≤
          placeProd S {w | (r w).isSome} (fun w ↦ ⨆ j, w (x j)) * (⨆ i, house (x i)) ^ (-ε) →
        ∃ W ∈ Ws, x ∈ W := by
  classical
  set D : ℕ := finrank ℚ K with hD
  have hDpos : (0 : ℝ) < D := by exact_mod_cast Module.finrank_pos
  obtain ⟨Ws, hWs, hcov⟩ := exists_finset_submodule_of_approxProd_le
    (Finset.univ : Finset (InfinitePlace K)) (S.image FinitePlace.mk) (sumForms r)
    (fun v _ ↦ linearIndependent_sumForms r v.1)
    (fun v hv ↦ by
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hv
      exact linearIndependent_sumForms r _)
    (ε := ε / D) (by positivity)
  refine ⟨Ws, hWs, fun x hint hx0 hr hle ↦ ?_⟩
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have hx : x ≠ 0 := fun h ↦ hx0 i₀ (congrFun h i₀)
  refine hcov x hx (approxProd_le_of_affineProd_le S (fun v ↦ v) (sumForms r) hx
    (fun i ↦ mem_integer_of_isIntegral (hint i)) ?_)
  have hM : 0 < placeProd S {w | (r w).isSome} (fun w ↦ ⨆ j, w (x j)) :=
    placeProd_pos S _ fun w _ ↦ (AbsoluteValue.pos w (hx0 i₀)).trans_le
      (le_ciSup (f := fun j ↦ w (x j)) (Finite.bddAbove_range _) i₀)
  have hh : 0 < ⨆ i, house (x i) := zero_lt_one.trans_le (one_le_iSup_house (hint i₀) (hx0 i₀))
  have h1 : affineProd S (fun v ↦ v) (sumForms r) x ≤ (⨆ i, house (x i)) ^ (-ε) := by
    refine le_of_mul_le_mul_right ?_ hM
    rw [affineProd_sumForms_mul S r x hr, mul_comm ((⨆ i, house (x i)) ^ (-ε))]
    exact hle
  refine h1.trans ?_
  calc (⨆ i, house (x i)) ^ (-ε) = ((⨆ i, house (x i)) ^ D) ^ (-(ε / D)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]
        congr 1
        field_simp
    _ ≤ mulHeight x ^ (-(ε / D)) :=
        Real.rpow_le_rpow_of_nonpos (mulHeight_pos x) (mulHeight_le_iSup_house_pow hx hint)
          (neg_nonpos.mpr (by positivity))

end NumberField

end EvertsePortEvertse1984SumForms

/- Upstream proof source: Evertse1984.SUnitSums. -/
section EvertsePortEvertse1984SUnitSums

open IsDedekindDomain Height Module

namespace NumberField

universe u

variable {K : Type*} [Field K] [NumberField K]

/-- **Evertse's inequality (14) for tuples indexed by `ι`**: for every set `T` of places and every
`ε > 0` there is `C > 0` with

```text
C · (∏_{v ∈ T} max_i ‖x_i‖_v) · ‖x‖ ^ (-ε) ≤ (∏_i ∏_{v ∈ S∞ ∪ S} ‖x_i‖_v) · ∏_{v ∈ T} ‖∑_i x_i‖_v
```

for every tuple `x` of algebraic integers no nonempty subsum of which vanishes. -/
def EvertseBound (S : Finset (HeightOneSpectrum (𝓞 K))) (ι : Type*) [Fintype ι] : Prop :=
  ∀ (T : Set (AbsoluteValue K ℝ)) (ε : ℝ), 0 < ε → ∃ C > 0, ∀ x : ι → K,
    (∀ i, IsIntegral ℤ (x i)) → (∀ I : Finset ι, I.Nonempty → ∑ i ∈ I, x i ≠ 0) →
      C * (placeProd S T (fun v ↦ ⨆ i, v (x i)) * (⨆ i, house (x i)) ^ (-ε)) ≤
        (∏ i, placeProd S Set.univ (fun v ↦ v (x i))) * placeProd S T (fun v ↦ v (∑ i, x i))

variable (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- **At most one coordinate**: the inequality holds with `C = 1`. With no coordinate the size is
`0` and the left side vanishes; with one, it is the product formula. -/
theorem evertseBound_of_subsingleton (ι : Type*) [Fintype ι] [Subsingleton ι] :
    EvertseBound S ι := by
  intro T ε hε
  refine ⟨1, one_pos, fun x hint hnv ↦ ?_⟩
  have hR : 0 ≤ (∏ i, placeProd S Set.univ (fun v ↦ v (x i))) *
      placeProd S T (fun v ↦ v (∑ i, x i)) :=
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ placeProd_nonneg S _ fun v _ ↦ apply_nonneg _ _)
      (placeProd_nonneg S _ fun v _ ↦ apply_nonneg _ _)
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [Real.iSup_of_isEmpty, Real.zero_rpow (neg_ne_zero.mpr hε.ne'), mul_zero, mul_zero]
    exact hR
  · have : Unique ι := uniqueOfSubsingleton i₀
    have hx0 : x i₀ ≠ 0 := by simpa using hnv {i₀} (by simp)
    simp only [ciSup_unique, Fintype.prod_unique, Fintype.sum_unique, one_mul,
      Subsingleton.elim default i₀]
    have hh : 1 ≤ house (x i₀) := one_le_house_of_isIntegral (hint i₀) hx0
    have hP : 0 ≤ placeProd S T (fun v ↦ v (x i₀)) :=
      placeProd_nonneg S _ fun v _ ↦ apply_nonneg _ _
    calc placeProd S T (fun v ↦ v (x i₀)) * house (x i₀) ^ (-ε)
        ≤ 1 * placeProd S T (fun v ↦ v (x i₀)) := by
          rw [one_mul]
          exact mul_le_of_le_one_right hP (Real.rpow_le_one_of_one_le_of_nonpos hh (by linarith))
      _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_placeProd_univ S (hint i₀) hx0) hP

/-- **The step of the induction, in one case.** Fix the shorter sum `∑_{j ∈ J} β_j x_j` and the
set `Q` of places whose largest coordinate lies in `J`. Then Evertse's inequality holds, with a
constant depending only on these data, for the points whose sum is that shorter sum without
vanishing subsums, and whose largest coordinates at the places of `T` lie in `J` exactly at the
places of `Q`. -/
theorem exists_pos_of_shorter_sum {ι : Type u} [Fintype ι] [DecidableEq ι]
    (IH : ∀ (κ : Type u) [Fintype κ], Fintype.card κ < Fintype.card ι → EvertseBound S κ)
    (T Q : Set (AbsoluteValue K ℝ)) (β : ι → K) {J : Finset ι} (hJ : J.Nonempty)
    (hJu : J ≠ Finset.univ) (hβ : ∀ i ∈ J, β i ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ x : ι → K, (∀ i, IsIntegral ℤ (x i)) →
      (∀ I : Finset ι, I.Nonempty → ∑ i ∈ I, x i ≠ 0) →
      ∑ i, x i = ∑ i ∈ J, β i * x i → (∀ I ⊆ J, I.Nonempty → ∑ i ∈ I, β i * x i ≠ 0) →
      (∀ v ∈ T ∩ Q, ⨆ i : J, v (x i) = ⨆ i, v (x i)) →
      (∀ v ∈ T \ Q, ⨆ i : ↥Jᶜ, v (x i) = ⨆ i, v (x i)) →
      C * (placeProd S T (fun v ↦ ⨆ i, v (x i)) * (⨆ i, house (x i)) ^ (-ε)) ≤
        (∏ i, placeProd S Set.univ (fun v ↦ v (x i))) * placeProd S T (fun v ↦ v (∑ i, x i)) := by
  classical
  -- a common denominator `δ` of the coefficients
  obtain ⟨D, hD, hDint⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image β)
  set δ : K := (D : K) with hδ
  have hδ0 : δ ≠ 0 := by simpa [hδ] using hD
  have hγint : ∀ i, IsIntegral ℤ (δ * β i) := fun i ↦ by
    simpa [zsmul_eq_mul, hδ] using hDint (β i) (by simp)
  have hγ0 : ∀ i ∈ J, δ * β i ≠ 0 := fun i hi ↦ mul_ne_zero hδ0 (hβ i hi)
  have hδint : IsIntegral ℤ δ := by rw [hδ]; exact isIntegral_algebraMap
  -- the two applications of the induction hypothesis
  have hJne : Nonempty J := hJ.to_subtype
  have hJc : Jᶜ.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]
  have hJcne : Nonempty ↥Jᶜ := hJc.to_subtype
  have hcardJ : Fintype.card J < Fintype.card ι := by
    rw [Fintype.card_coe]
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hJu)
  have hcardJc : Fintype.card ↥Jᶜ < Fintype.card ι := by
    rw [Fintype.card_coe]
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr (Finset.compl_ne_univ_iff_nonempty
      J |>.mpr hJ))
  obtain ⟨C₁, hC₁, h₁⟩ := IH J hcardJ T (ε / 2) (by positivity)
  obtain ⟨C₂, hC₂, h₂⟩ := IH ↥Jᶜ hcardJc (T \ Q) (ε / 2) (by positivity)
  -- the constants
  set m : AbsoluteValue K ℝ → ℝ := fun v ↦ ⨅ i : J, v (δ * β i) with hm
  have hmpos : ∀ v, 0 < m v := fun v ↦ by
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i : J ↦ v (δ * β i))
    change 0 < ⨅ i : J, v (δ * β i)
    rw [← hi]
    exact AbsoluteValue.pos v (hγ0 i i.2)
  set Pm := placeProd S T m with hPm
  have hPm0 : 0 < Pm := placeProd_pos S T fun v _ ↦ hmpos v
  set A := ∏ i : J, placeProd S Set.univ (fun v ↦ v (δ * β i)) with hA
  have hA0 : 0 < A := Finset.prod_pos fun i _ ↦ placeProd_pos S _ fun v _ ↦
    AbsoluteValue.pos v (hγ0 i i.2)
  set Pδ := placeProd S T (fun v ↦ v δ) with hPδ
  have hPδ0 : 0 < Pδ := placeProd_pos S T fun v _ ↦ AbsoluteValue.pos v hδ0
  set B := ⨆ i : J, house (δ * β i) with hB
  have hB1 : 1 ≤ B := by
    obtain ⟨i⟩ := hJne
    exact one_le_iSup_house (x := fun i : J ↦ δ * β i) (i := i) (hγint i) (hγ0 i i.2)
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  set k : AbsoluteValue K ℝ → ℝ := fun v ↦ ∑ i ∈ J, v (β i - 1) with hk
  set K' := max 1 (placeProd S (T \ Q) k) with hK'
  have hK'0 : 0 < K' := zero_lt_one.trans_le (le_max_left _ _)
  set a := C₁ * Pm * B ^ (-(ε / 2)) with ha
  have ha0 : 0 < a := by positivity
  set b := A * Pδ with hb
  have hb0 : 0 < b := mul_pos hA0 hPδ0
  refine ⟨a / b * C₂ / K', by positivity, fun x hint hnv hsum hnvJ hmaxJ hmaxJc ↦ ?_⟩
  -- the basic facts about `x`
  have hx0 : ∀ i, x i ≠ 0 := fun i ↦ by simpa using hnv {i} (by simp)
  set M : AbsoluteValue K ℝ → ℝ := fun v ↦ ⨆ i, v (x i) with hM
  have hM0 : ∀ v, 0 < M v := fun v ↦ by
    obtain ⟨i⟩ := hJne
    exact (AbsoluteValue.pos v (hx0 i)).trans_le
      (le_ciSup (f := fun j ↦ v (x j)) (Finite.bddAbove_range _) i)
  set MJ : AbsoluteValue K ℝ → ℝ := fun v ↦ ⨆ i : J, v (x i) with hMJ
  have hMJ0 : ∀ v, 0 ≤ MJ v := fun v ↦ Real.iSup_nonneg fun i ↦ apply_nonneg _ _
  set h := ⨆ i, house (x i) with hh
  have hh1 : 1 ≤ h := by
    obtain ⟨i⟩ := hJne
    exact one_le_iSup_house (hint i) (hx0 i)
  have hh0 : 0 < h := zero_lt_one.trans_le hh1
  set h' := h ^ (-(ε / 2)) with hh'
  have hh'0 : 0 < h' := Real.rpow_pos_of_pos hh0 _
  set U := ∏ i, placeProd S Set.univ (fun v ↦ v (x i)) with hU
  set UJ := ∏ i : J, placeProd S Set.univ (fun v ↦ v (x i)) with hUJ
  set UJc := ∏ i : ↥Jᶜ, placeProd S Set.univ (fun v ↦ v (x i)) with hUJc
  have hUJc0 : 0 ≤ UJc :=
    Finset.prod_nonneg fun i _ ↦ placeProd_nonneg S _ fun v _ ↦ apply_nonneg _ _
  have hUsplit : UJ * UJc = U := by
    rw [hUJ, hUJc, hU, Finset.prod_coe_sort J (fun i ↦ placeProd S Set.univ (fun v ↦ v (x i))),
      Finset.prod_coe_sort Jᶜ (fun i ↦ placeProd S Set.univ (fun v ↦ v (x i))),
      Finset.prod_mul_prod_compl]
  set Psum := placeProd S T (fun v ↦ v (∑ i, x i)) with hPsum
  -- the first application: the shorter sum, scaled by `δ`
  set z : J → K := fun i ↦ δ * β i * x i with hz
  have hzint : ∀ i, IsIntegral ℤ (z i) := fun i ↦ (hγint i).mul (hint i)
  have hzsub : ∀ I : Finset J, ∑ i ∈ I, z i = δ * ∑ i ∈ I.map (Function.Embedding.subtype _),
      β i * x i := fun I ↦ by
    rw [Finset.sum_map, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [hz, mul_assoc]
  have hmapJ : ∀ I : Finset J, I.map (Function.Embedding.subtype _) ⊆ J := fun I i hi ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
    exact j.2
  have hznv : ∀ I : Finset J, I.Nonempty → ∑ i ∈ I, z i ≠ 0 := fun I hI ↦ by
    rw [hzsub]
    exact mul_ne_zero hδ0 (hnvJ _ (hmapJ I) (hI.map))
  have H₁ := h₁ z hzint hznv
  have hzsum : ∑ i, z i = δ * ∑ i, x i := by
    rw [hzsub Finset.univ, hsum]
    congr 1
    exact Finset.sum_bij (fun i _ ↦ i) (fun i hi ↦ hmapJ Finset.univ hi)
      (fun _ _ _ _ h ↦ h) (fun i hi ↦ ⟨i, by simpa using hi, rfl⟩) fun _ _ ↦ rfl
  have hRHS₁ : (∏ i, placeProd S Set.univ (fun v ↦ v (z i))) *
      placeProd S T (fun v ↦ v (∑ i, z i)) = A * UJ * (Pδ * Psum) := by
    rw [hzsum]
    simp only [hz, map_mul, placeProd_mul, Finset.prod_mul_distrib, hA, hUJ, hPδ, hPsum]
  have hLM : Pm * placeProd S T MJ ≤ placeProd S T (fun v ↦ ⨆ i, v (z i)) := by
    rw [hPm, ← placeProd_mul]
    refine placeProd_le_placeProd S T (fun v _ ↦ mul_nonneg (hmpos v).le (hMJ0 v)) fun v _ ↦ ?_
    rw [hMJ, Real.mul_iSup_of_nonneg (hmpos v).le]
    refine ciSup_mono (Finite.bddAbove_range _) fun i ↦ ?_
    rw [hz, map_mul]
    exact mul_le_mul_of_nonneg_right
      (ciInf_le (f := fun i : J ↦ v (δ * β i)) (Finite.bddBelow_range _) i) (apply_nonneg _ _)
  have hzh : (⨆ i, house (z i)) ≤ B * h := ciSup_le fun i ↦
    (house_mul_le _ _).trans (mul_le_mul (le_ciSup (f := fun i : J ↦ house (δ * β i))
      (Finite.bddAbove_range _) i) (house_le_iSup_house x i.1) (house_nonneg _) hB0.le)
  have hzh0 : 0 < ⨆ i, house (z i) := by
    obtain ⟨i⟩ := hJne
    exact zero_lt_one.trans_le (one_le_iSup_house (hzint i) (mul_ne_zero (hγ0 i i.2) (hx0 i)))
  have hzrpow : B ^ (-(ε / 2)) * h' ≤ (⨆ i, house (z i)) ^ (-(ε / 2)) := by
    rw [hh', ← Real.mul_rpow hB0.le hh0.le]
    exact Real.rpow_le_rpow_of_nonpos hzh0 hzh (by linarith)
  have E₁ : a * UJc * placeProd S T MJ * h' ≤ b * (U * Psum) := by
    have H : C₁ * (Pm * placeProd S T MJ) * (B ^ (-(ε / 2)) * h') ≤ A * UJ * (Pδ * Psum) := by
      rw [← hRHS₁]
      calc C₁ * (Pm * placeProd S T MJ) * (B ^ (-(ε / 2)) * h')
          ≤ C₁ * placeProd S T (fun v ↦ ⨆ i, v (z i)) * (⨆ i, house (z i)) ^ (-(ε / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hLM hC₁.le) hzrpow
              (mul_pos (Real.rpow_pos_of_pos hB0 _) hh'0).le
              (mul_nonneg hC₁.le (placeProd_nonneg S _ fun v _ ↦
                Real.iSup_nonneg fun i ↦ apply_nonneg _ _))
        _ ≤ _ := by rw [mul_assoc]; exact H₁
    calc a * UJc * placeProd S T MJ * h'
        = UJc * (C₁ * (Pm * placeProd S T MJ) * (B ^ (-(ε / 2)) * h')) := by rw [ha]; ring
      _ ≤ UJc * (A * UJ * (Pδ * Psum)) := mul_le_mul_of_nonneg_left H hUJc0
      _ = b * (U * Psum) := by rw [hb, ← hUsplit]; ring
  -- the places of `T` where the largest coordinate lies in `J`
  have hsplitJ : placeProd S T MJ =
      placeProd S (T ∩ Q) M * placeProd S (T \ Q) MJ := by
    rw [← placeProd_inter_mul_diff S T Q MJ, placeProd_congr S (T ∩ Q) hmaxJ]
  -- the second application: the complementary coordinates
  set xc : ↥Jᶜ → K := fun i ↦ x i with hxc
  have hxcnv : ∀ I : Finset ↥Jᶜ, I.Nonempty → ∑ i ∈ I, xc i ≠ 0 := fun I hI ↦ by
    rw [show ∑ i ∈ I, xc i = ∑ i ∈ I.map (Function.Embedding.subtype _), x i by
      rw [Finset.sum_map]; rfl]
    exact hnv _ hI.map
  have H₂ := h₂ xc (fun i ↦ hint i) hxcnv
  have hcsum : ∑ i, xc i = ∑ i ∈ J, (β i - 1) * x i := by
    rw [hxc, Finset.sum_coe_sort Jᶜ (fun i ↦ x i)]
    have h := Finset.sum_compl_add_sum J x
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
    rw [← hsum]
    linear_combination h
  have hcle : placeProd S (T \ Q) (fun v ↦ v (∑ i, xc i)) ≤
      K' * placeProd S (T \ Q) MJ := by
    calc placeProd S (T \ Q) (fun v ↦ v (∑ i, xc i))
        ≤ placeProd S (T \ Q) (fun v ↦ k v * MJ v) := by
          refine placeProd_le_placeProd S _ (fun v _ ↦ apply_nonneg _ _) fun v _ ↦ ?_
          rw [hcsum, hk, Finset.sum_mul]
          refine (AbsoluteValue.sum_le _ _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
          rw [map_mul]
          exact mul_le_mul_of_nonneg_left
            (le_ciSup (f := fun i : J ↦ v (x i)) (Finite.bddAbove_range _) ⟨i, hi⟩)
            (apply_nonneg _ _)
      _ = placeProd S (T \ Q) k * placeProd S (T \ Q) MJ := placeProd_mul S _ _ _
      _ ≤ K' * placeProd S (T \ Q) MJ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (placeProd_nonneg S _ fun v _ ↦ hMJ0 v)
  have hch : (⨆ i, house (xc i)) ≤ h := ciSup_le fun i ↦ house_le_iSup_house x i.1
  have hch0 : 0 < ⨆ i, house (xc i) := by
    obtain ⟨i⟩ := hJcne
    exact zero_lt_one.trans_le (one_le_iSup_house (x := xc) (i := i) (hint i) (hx0 i))
  have E₂ : C₂ * placeProd S (T \ Q) M * h' ≤ K' * (UJc * placeProd S (T \ Q) MJ) := by
    have hMc : placeProd S (T \ Q) (fun v ↦ ⨆ i, v (xc i)) = placeProd S (T \ Q) M :=
      placeProd_congr S _ hmaxJc
    rw [hMc] at H₂
    calc C₂ * placeProd S (T \ Q) M * h'
        ≤ C₂ * placeProd S (T \ Q) M * (⨆ i, house (xc i)) ^ (-(ε / 2)) := by
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hch0 hch (by linarith))
            (mul_nonneg hC₂.le (placeProd_nonneg S _ fun v _ ↦ (hM0 v).le))
      _ ≤ UJc * placeProd S (T \ Q) (fun v ↦ v (∑ i, xc i)) := by
          rw [← mul_assoc] at H₂; exact H₂
      _ ≤ UJc * (K' * placeProd S (T \ Q) MJ) := mul_le_mul_of_nonneg_left hcle hUJc0
      _ = K' * (UJc * placeProd S (T \ Q) MJ) := by ring
  -- the two combined
  have hP1 : 0 ≤ placeProd S (T ∩ Q) M := placeProd_nonneg S _ fun v _ ↦ (hM0 v).le
  have hsplitM : placeProd S T M = placeProd S (T ∩ Q) M * placeProd S (T \ Q) M :=
    (placeProd_inter_mul_diff S T Q M).symm
  have hhε : h ^ (-ε) = h' * h' := by
    rw [hh', ← Real.rpow_add hh0]
    congr 1
    ring
  have E₂' : C₂ * placeProd S (T \ Q) M * h' / K' ≤ UJc * placeProd S (T \ Q) MJ := by
    rw [div_le_iff₀ hK'0]
    linarith
  calc a / b * C₂ / K' * (placeProd S T M * h ^ (-ε))
      = a / b * placeProd S (T ∩ Q) M * h' * (C₂ * placeProd S (T \ Q) M * h' / K') := by
        rw [hsplitM, hhε]
        ring
    _ ≤ a / b * placeProd S (T ∩ Q) M * h' * (UJc * placeProd S (T \ Q) MJ) :=
        mul_le_mul_of_nonneg_left E₂' (mul_nonneg (mul_nonneg (by positivity) hP1) hh'0.le)
    _ = a * UJc * placeProd S T MJ * h' / b := by
        rw [hsplitJ]
        ring
    _ ≤ b * (U * Psum) / b := div_le_div_of_nonneg_right E₁ hb0.le
    _ = U * Psum := by field_simp

/-- **The step of the induction.** If Evertse's inequality holds in fewer variables, it holds for
`ι`, with at least two coordinates. Every point either satisfies it with `C = 1`, or lies in one of
finitely many proper subspaces, one family for each of the finitely many choices of largest
coordinates at the places of `T`; there its sum is a shorter sum without vanishing subsums, and
`NumberField.exists_pos_of_shorter_sum` applies. -/
theorem evertseBound_of_forall_lt {ι : Type u} [Fintype ι] [Nontrivial ι]
    (IH : ∀ (κ : Type u) [Fintype κ], Fintype.card κ < Fintype.card ι → EvertseBound S κ) :
    EvertseBound S ι := by
  classical
  intro T ε hε
  set T' := T ∩ relevantPlaces S with hT'
  have hT'fin : T'.Finite := (finite_relevantPlaces S).subset Set.inter_subset_right
  -- the choices of largest coordinates at the places of `T'`
  set Rs : Set (AbsoluteValue K ℝ → Option ι) := {r | ∀ v, (r v).isSome ↔ v ∈ T'} with hRs
  have hRsfin : Rs.Finite := by
    have : Finite T' := hT'fin.to_subtype
    refine (Set.finite_range fun g : T' → ι ↦
      fun v ↦ if h : v ∈ T' then some (g ⟨v, h⟩) else none).subset fun r hr ↦ ?_
    refine ⟨fun v ↦ (r v.1).get ((hr v.1).mpr v.2), funext fun v ↦ ?_⟩
    by_cases h : v ∈ T'
    · simp [h]
    · simp only [h, dite_false]
      exact (Option.not_isSome_iff_eq_none.mp fun h' ↦ h ((hr v).mp h')).symm
  have hf : ∀ x : ι → K, 0 ≤ placeProd S T' (fun v ↦ ⨆ i, v (x i)) * (⨆ i, house (x i)) ^ (-ε) :=
    fun x ↦ mul_nonneg (placeProd_nonneg S _ fun v _ ↦ Real.iSup_nonneg fun i ↦ apply_nonneg _ _)
      (Real.rpow_nonneg (Real.iSup_nonneg fun i ↦ house_nonneg _) _)
  -- one choice of largest coordinates
  have key : ∀ r ∈ Rs, ∃ C > 0, ∀ x : ι → K,
      ((∀ i, IsIntegral ℤ (x i)) ∧ (∀ I : Finset ι, I.Nonempty → ∑ i ∈ I, x i ≠ 0) ∧
        ∀ v i, r v = some i → v (x i) = ⨆ j, v (x j)) →
      C * (placeProd S T' (fun v ↦ ⨆ i, v (x i)) * (⨆ i, house (x i)) ^ (-ε)) ≤
        (∏ i, placeProd S Set.univ (fun v ↦ v (x i))) *
          placeProd S T' (fun v ↦ v (∑ i, x i)) := by
    intro r hr
    have hTr : {w | (r w).isSome} = T' := Set.ext fun v ↦ hr v
    obtain ⟨Ws, hWs, hcov⟩ := exists_finset_submodule_of_prod_placeProd_le S r hε
    rw [hTr] at hcov
    -- a relation on each subspace, written as a shorter sum
    have hrel : ∀ W ∈ Ws, ∃ β : ι → K, ∃ j, β j = 0 ∧ ∀ y ∈ W, ∑ i, y i = ∑ i, β i * y i := by
      intro W hW
      obtain ⟨f, hf0, hWf⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr (hWs W hW))
      set c : ι → K := fun i ↦ f fun j ↦ if i = j then 1 else 0 with hc
      obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
        by_contra! h
        exact hf0 (LinearMap.ext fun y ↦ by
          rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
          exact Finset.sum_eq_zero fun i _ ↦ by
            rw [smul_eq_mul, show (f fun j ↦ if i = j then 1 else 0) = 0 from h i, mul_zero])
      refine ⟨fun i ↦ 1 - c i / c j, j, by simp [hj], fun y hy ↦ ?_⟩
      have h0 : ∑ i, y i * c i = 0 := by
        have h := LinearMap.mem_ker.mp (hWf hy)
        rw [LinearMap.pi_apply_eq_sum_univ] at h
        simpa [smul_eq_mul, hc] using h
      calc ∑ i, y i = ∑ i, y i - (∑ i, y i * c i) / c j := by rw [h0, zero_div, sub_zero]
        _ = ∑ i, (1 - c i / c j) * y i := by
            rw [Finset.sum_div, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by field_simp
    choose! β j hβj hβW using hrel
    -- the cases: a subspace and a shorter sum
    set Q : Finset ι → Set (AbsoluteValue K ℝ) := fun J ↦ {v | ∃ i ∈ J, r v = some i} with hQ
    have hA : ∀ p : Submodule K (ι → K) × Finset ι,
        p ∈ ((Ws ×ˢ Finset.univ : Finset (Submodule K (ι → K) × Finset ι)) : Set _) →
        ∃ C > 0, ∀ x : ι → K,
          ((∀ i, IsIntegral ℤ (x i)) ∧ (∀ I : Finset ι, I.Nonempty → ∑ i ∈ I, x i ≠ 0) ∧
            ∑ i, x i = ∑ i ∈ p.2, β p.1 i * x i ∧
            (∀ I ⊆ p.2, I.Nonempty → ∑ i ∈ I, β p.1 i * x i ≠ 0) ∧
            (∀ v ∈ T' ∩ Q p.2, ⨆ i : p.2, v (x i) = ⨆ i, v (x i)) ∧
            (∀ v ∈ T' \ Q p.2, ⨆ i : ↥p.2ᶜ, v (x i) = ⨆ i, v (x i)) ∧
            (p.2.Nonempty ∧ p.2 ≠ Finset.univ ∧ ∀ i ∈ p.2, β p.1 i ≠ 0)) →
          C * (placeProd S T' (fun v ↦ ⨆ i, v (x i)) * (⨆ i, house (x i)) ^ (-ε)) ≤
            (∏ i, placeProd S Set.univ (fun v ↦ v (x i))) *
              placeProd S T' (fun v ↦ v (∑ i, x i)) := by
      intro p _
      by_cases hc : p.2.Nonempty ∧ p.2 ≠ Finset.univ ∧ ∀ i ∈ p.2, β p.1 i ≠ 0
      · obtain ⟨C, hC, hCx⟩ := exists_pos_of_shorter_sum S IH T' (Q p.2) (β p.1) hc.1 hc.2.1
          hc.2.2 hε
        exact ⟨C, hC, fun x hx ↦ hCx x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1
          hx.2.2.2.2.2.1⟩
      · exact ⟨1, one_pos, fun x hx ↦ absurd hx.2.2.2.2.2.2 hc⟩
    obtain ⟨C₀, hC₀, hC₀x⟩ := exists_pos_forall_le_of_finite (Finset.finite_toSet _) hf hA
    refine ⟨min 1 C₀, lt_min one_pos hC₀, fun x ⟨hint, hnv, hrx⟩ ↦ ?_⟩
    have hx0 : ∀ i, x i ≠ 0 := fun i ↦ by simpa using hnv {i} (by simp)
    by_cases hsmall : (∏ i, placeProd S Set.univ (fun v ↦ v (x i))) *
        placeProd S T' (fun v ↦ v (∑ i, x i)) ≤
          placeProd S T' (fun v ↦ ⨆ i, v (x i)) * (⨆ i, house (x i)) ^ (-ε)
    · obtain ⟨W, hW, hxW⟩ := hcov x hint hx0 hrx hsmall
      have hsumW := hβW W hW x hxW
      obtain ⟨J, -, hJsum, hJnv⟩ :=
        exists_subset_sum_eq_forall_ne_zero (fun i ↦ β W i * x i) Finset.univ
      have hJβ : ∀ i ∈ J, β W i ≠ 0 := fun i hi h0 ↦
        hJnv {i} (by simpa using hi) (by simp) (by simp [h0])
      have hjJ : j W ∉ J := fun h ↦ hJβ _ h (hβj W hW)
      have hJne : J.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        refine hnv Finset.univ Finset.univ_nonempty ?_
        rw [hsumW, ← hJsum, h, Finset.sum_empty]
      have hJu : J ≠ Finset.univ := fun h ↦ hjJ (h ▸ Finset.mem_univ _)
      have hmaxJ : ∀ v ∈ T' ∩ Q J, ⨆ i : J, v (x i) = ⨆ i, v (x i) := by
        rintro v ⟨-, i, hi, hri⟩
        have : Nonempty J := ⟨⟨i, hi⟩⟩
        refine le_antisymm (ciSup_le fun l ↦
          le_ciSup (f := fun j ↦ v (x j)) (Finite.bddAbove_range _) l.1) ?_
        rw [← hrx v i hri]
        exact le_ciSup (f := fun l : J ↦ v (x l)) (Finite.bddAbove_range _) ⟨i, hi⟩
      have hmaxJc : ∀ v ∈ T' \ Q J, ⨆ i : ↥Jᶜ, v (x i) = ⨆ i, v (x i) := by
        rintro v ⟨hvT, hvQ⟩
        obtain ⟨i, hri⟩ := Option.isSome_iff_exists.mp ((hr v).mpr hvT)
        have hiJ : i ∈ Jᶜ := Finset.mem_compl.mpr fun hi ↦ hvQ ⟨i, hi, hri⟩
        have : Nonempty ↥Jᶜ := ⟨⟨i, hiJ⟩⟩
        refine le_antisymm (ciSup_le fun l ↦
          le_ciSup (f := fun j ↦ v (x j)) (Finite.bddAbove_range _) l.1) ?_
        rw [← hrx v i hri]
        exact le_ciSup (f := fun l : ↥Jᶜ ↦ v (x l)) (Finite.bddAbove_range _) ⟨i, hiJ⟩
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (hf x)).trans
        (hC₀x x ⟨(W, J), by simp [hW], hint, hnv, hsumW.trans hJsum.symm, hJnv, hmaxJ, hmaxJc,
          hJne, hJu, hJβ⟩)
    · push Not at hsmall
      calc min 1 C₀ * (placeProd S T' (fun v ↦ ⨆ i, v (x i)) * (⨆ i, house (x i)) ^ (-ε))
          ≤ 1 * (placeProd S T' (fun v ↦ ⨆ i, v (x i)) * (⨆ i, house (x i)) ^ (-ε)) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (hf x)
        _ ≤ _ := by rw [one_mul]; exact hsmall.le
  -- all choices at once
  obtain ⟨C, hC, hCx⟩ := exists_pos_forall_le_of_finite hRsfin hf key
  refine ⟨C, hC, fun x hint hnv ↦ ?_⟩
  rw [← placeProd_inter_relevantPlaces S T, ← placeProd_inter_relevantPlaces S T (fun v ↦ v _)]
  set rx : AbsoluteValue K ℝ → Option ι := fun v ↦ if v ∈ T' then
    some (Classical.choose (exists_eq_ciSup_of_finite (f := fun i ↦ v (x i)))) else none
    with hrx
  refine hCx x ⟨rx, fun v ↦ ?_, hint, hnv, fun v i h ↦ ?_⟩
  · by_cases hv : v ∈ T' <;> simp [hrx, hv]
  · by_cases hv : v ∈ T'
    · simp only [hrx, hv, ↓reduceIte, Option.some.injEq] at h
      rw [← h]
      exact Classical.choose_spec (exists_eq_ciSup_of_finite (f := fun i ↦ v (x i)))
    · simp [hrx, hv] at h

/-- **Evertse's inequality, for each `T`**, by induction on the number of coordinates. -/
theorem evertseBound (ι : Type u) [Fintype ι] : EvertseBound S ι := by
  suffices H : ∀ (n : ℕ) (κ : Type u) [Fintype κ], Fintype.card κ = n → EvertseBound S κ from
    H _ ι rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro κ _ hκ
    rcases subsingleton_or_nontrivial κ with hκs | hκn
    · exact evertseBound_of_subsingleton S κ
    · exact evertseBound_of_forall_lt S fun κ' _ h ↦ ih _ (hκ ▸ h) κ' rfl

/-- **Evertse's Theorem 2** (1984, p. 228). For a number field `K`, a finite set `S` of finite
places and `ε > 0` there is `C > 0` such that for every set `T` of places and every tuple `x` of
algebraic integers of `K` no nonempty subsum of which vanishes,

```text
(∏_k ∏_{v ∈ S∞ ∪ S} ‖x_k‖_v) · ∏_{v ∈ T} ‖∑_k x_k‖_v ≥ C · (∏_{v ∈ T} max_k ‖x_k‖_v) · ‖x‖ ^ (-ε),
```

the products over `T` taken over its places in `S∞ ∪ S`. -/
theorem exists_pos_forall_placeProd_le (ι : Type*) [Fintype ι] {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (T : Set (AbsoluteValue K ℝ)) (x : ι → K), (∀ i, IsIntegral ℤ (x i)) →
      (∀ I : Finset ι, I.Nonempty → ∑ i ∈ I, x i ≠ 0) →
      C * placeProd S T (fun v ↦ ⨆ i, v (x i)) * (⨆ i, house (x i)) ^ (-ε) ≤
        (∏ i, placeProd S Set.univ (fun v ↦ v (x i))) *
          placeProd S T (fun v ↦ v (∑ i, x i)) := by
  have hf : ∀ p : Set (AbsoluteValue K ℝ) × (ι → K),
      0 ≤ placeProd S p.1 (fun v ↦ ⨆ i, v (p.2 i)) * (⨆ i, house (p.2 i)) ^ (-ε) :=
    fun p ↦ mul_nonneg (placeProd_nonneg S _ fun v _ ↦ Real.iSup_nonneg fun i ↦ apply_nonneg _ _)
      (Real.rpow_nonneg (Real.iSup_nonneg fun i ↦ house_nonneg _) _)
  obtain ⟨C, hC, hCx⟩ := exists_pos_forall_le_of_finite
    (s := {T' | T' ⊆ relevantPlaces S}) (finite_relevantPlaces S).finite_subsets hf
    (g := fun p ↦ (∏ i, placeProd S Set.univ (fun v ↦ v (p.2 i))) *
      placeProd S p.1 (fun v ↦ v (∑ i, p.2 i)))
    (A := fun T' p ↦ p.1 ∩ relevantPlaces S = T' ∧ (∀ i, IsIntegral ℤ (p.2 i)) ∧
      ∀ I : Finset ι, I.Nonempty → ∑ i ∈ I, p.2 i ≠ 0)
    fun T' _ ↦ by
      obtain ⟨C, hC, hCx⟩ := evertseBound S ι T' ε hε
      refine ⟨C, hC, fun p ⟨hT, hint, hnv⟩ ↦ ?_⟩
      rw [← placeProd_inter_relevantPlaces S p.1, ← placeProd_inter_relevantPlaces S p.1
        (fun v ↦ v _), hT]
      exact hCx p.2 hint hnv
  refine ⟨C, hC, fun T x hint hnv ↦ ?_⟩
  rw [mul_assoc]
  exact hCx (T, x) ⟨_, Set.inter_subset_right, rfl, hint, hnv⟩

end NumberField

open NumberField in
/-- **The statement of Evertse's Theorem 1** (1984, p. 227), proved from Theorem 2 as
`evertseTheorem1` in `Evertse1984.AdmissiblePoints`. For `c > 0` and `0 ≤ d < 1`, a point
`X ∈ ℙⁿ(K)` is `(c, d, S)`-*admissible* if its homogeneous coordinates can be chosen `S`-integers
with
`∏_k ∏_{v ∈ S∞ ∪ S} ‖x_k‖_v ≤ c · H(X) ^ d`. Only finitely many admissible `X` satisfy
`x₀ + ⋯ + xₙ = 0` with no vanishing nonempty proper subsum.

For `c = 1` and `d = 0` the admissible points are those with `S`-unit coordinates, and the
statement is the unit equation, `NumberField.finite_setOf_sum_unit_eq_one` of
`DiophantineApproximation` (Layer 8.2). -/
def EvertseTheorem1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (c d : ℝ), 0 < c → 0 ≤ d → d < 1 →
    {X : Projectivization K (ι → K) | ∃ (x : ι → K) (hx : x ≠ 0), Projectivization.mk K x hx = X ∧
      (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) ∧
      ∏ i, NumberField.placeProd S Set.univ (fun v ↦ v (x i)) ≤ c * mulHeight x ^ d ∧
      ∑ i, x i = 0 ∧ ∀ I : Finset ι, I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0}.Finite

end EvertsePortEvertse1984SUnitSums


end
end
