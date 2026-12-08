/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Original author: Ralf Stephan. Port/adaptation for the user-requested Principia rational Subspace Theorem.
Vendored from https://github.com/rwst/Subspace-Theorems, commit 2fc7bea12d398fbc8ea758ecb8516efe8e3ef33d.
No mathematical novelty or authorship of this library is claimed.
Apache 2.0 license: full copy in RationalSubspaceLibrary01.lean; see also upstream LICENSE.
https://www.apache.org/licenses/LICENSE-2.0
-/
module
public import Mathlib.NumberTheory.Height.Basic
public import Collatz.Community.Ledger.RationalSubspaceLibrary06

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

/- Upstream proof source: ArithmeticHeights.MixedBall; private names suffixed STV33. -/
section SubspaceVendoredSource33
 

public section

namespace NumberField.mixedEmbedding

open Module MeasureTheory NumberField NumberField.InfinitePlace

variable (K : Type*) [Field K] [NumberField K] (κ : Type*)

abbrev mixedIndex : Type _ :=
  ({w : InfinitePlace K // IsReal w} × κ) ⊕ ({w : InfinitePlace K // IsComplex w} × (κ ⊕ κ))

@[expose] def toMixedTuple : (mixedIndex K κ → ℝ) ≃ₗ[ℝ] (κ → mixedSpace K) where
  toFun c := fun j ↦ (fun w ↦ c (.inl (w, j)),
    fun w ↦ ⟨c (.inr (w, .inl j)), c (.inr (w, .inr j))⟩)
  invFun u := Sum.elim (fun p ↦ (u p.2).1 p.1)
    (fun q ↦ Sum.elim (fun j ↦ ((u j).2 q.1).re) (fun j ↦ ((u j).2 q.1).im) q.2)
  map_add' _ _ := rfl
  map_smul' r c := by
    ext j
    · rfl
    · simp [Complex.ext_iff, Complex.real_smul]
  left_inv c := by
    ext idx
    rcases idx with p | ⟨w, j | j⟩ <;> rfl
  right_inv u := by
    ext j
    · rfl
    · rfl

variable {K κ}

open scoped Classical in
theorem mixedTrace_star_mul_toMixedTuple (c c' : mixedIndex K κ → ℝ) (j : κ) :
    mixedTrace K (star ((toMixedTuple K κ c) j) * ((toMixedTuple K κ c') j))
      = (∑ w : {w : InfinitePlace K // IsReal w}, c (.inl (w, j)) * c' (.inl (w, j)))
        + ∑ w : {w : InfinitePlace K // IsComplex w},
            (c (.inr (w, .inl j)) * c' (.inr (w, .inl j))
              + c (.inr (w, .inr j)) * c' (.inr (w, .inr j))) := by
  simp only [mixedTrace, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have h1 : (star ((toMixedTuple K κ) c j) * (toMixedTuple K κ) c' j).2 w
      = (starRingEnd ℂ) ⟨c (.inr (w, .inl j)), c (.inr (w, .inr j))⟩ *
        ⟨c' (.inr (w, .inl j)), c' (.inr (w, .inr j))⟩ := rfl
  rw [h1, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

variable [Fintype κ]

open scoped Classical in
theorem inner_toMixedPi_toMixedTuple (c c' : mixedIndex K κ → ℝ) :
    inner ℝ (toMixedPi K κ (toMixedTuple K κ c)) (toMixedPi K κ (toMixedTuple K κ c'))
      = ∑ idx, c idx * c' idx := by
  rw [inner_toMixedPi]
  simp only [mixedTrace_star_mul_toMixedTuple]
  rw [Finset.sum_add_distrib, Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]; exact Finset.sum_comm
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Fintype.sum_sum_type, Finset.sum_add_distrib]

variable (K κ)

open scoped Classical in

@[expose] noncomputable def mixedPiIsometry :
    EuclideanSpace ℝ (mixedIndex K κ) ≃ₗᵢ[ℝ] mixedPi K κ :=
  LinearEquiv.isometryOfInner
    (((WithLp.linearEquiv 2 ℝ (mixedIndex K κ → ℝ)).trans (toMixedTuple K κ)).trans
      (toMixedPi K κ))
    (fun x y ↦ by
      rw [show (((WithLp.linearEquiv 2 ℝ (mixedIndex K κ → ℝ)).trans (toMixedTuple K κ)).trans
            (toMixedPi K κ)) x
          = toMixedPi K κ (toMixedTuple K κ (WithLp.ofLp x)) from rfl,
        show (((WithLp.linearEquiv 2 ℝ (mixedIndex K κ → ℝ)).trans (toMixedTuple K κ)).trans
            (toMixedPi K κ)) y
          = toMixedPi K κ (toMixedTuple K κ (WithLp.ofLp y)) from rfl,
        inner_toMixedPi_toMixedTuple, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change WithLp.ofLp x i * WithLp.ofLp y i = inner ℝ (WithLp.ofLp x i) (WithLp.ofLp y i)
        rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm])

open scoped Classical in
@[simp] theorem mixedPiIsometry_apply (c : EuclideanSpace ℝ (mixedIndex K κ)) :
    mixedPiIsometry K κ c = toMixedPi K κ (toMixedTuple K κ (WithLp.ofLp c)) := rfl

open scoped Classical in
theorem measurePreserving_mixedPiIsometry :
    MeasurePreserving (mixedPiIsometry K κ) :=
  LinearIsometryEquiv.measurePreserving _

end NumberField.mixedEmbedding

namespace MeasureTheory

theorem measurePreserving_uncurry {α β X : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (fun f : α → β → X ↦ fun p : α × β ↦ f p.1 p.2)
      (Measure.pi fun _ : α ↦ Measure.pi fun _ : β ↦ μ) (Measure.pi fun _ : α × β ↦ μ) := by
  have hmeas : Measurable (fun f : α → β → X ↦ fun p : α × β ↦ f p.1 p.2) := by
    apply Measurable.of_eval
    intro p
    exact (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  refine ⟨hmeas, ?_⟩
  refine (Measure.pi_eq fun t ht ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi ht)]
  have hpre : (fun f : α → β → X ↦ fun p : α × β ↦ f p.1 p.2) ⁻¹' (Set.univ.pi t)
      = Set.univ.pi fun a ↦ Set.univ.pi fun b ↦ t (a, b) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi, Prod.forall]
  rw [hpre, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

end MeasureTheory

namespace MeasureTheory

open Metric

theorem EuclideanSpace.sq_norm_toLp {α : Type*} [Fintype α] (a : α → ℝ) :
    ‖(WithLp.toLp 2 a : EuclideanSpace ℝ α)‖ ^ 2 = ∑ j, a j ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]

theorem EuclideanSpace.sq_norm_toLp_complex {α : Type*} [Fintype α] (z : α → ℂ) :
    ‖(WithLp.toLp 2 z : EuclideanSpace ℂ α)‖ ^ 2 = ∑ j, Complex.normSq (z j) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Complex.sq_norm]

theorem volume_closedBall_euclideanSpace (α : Type*) [Fintype α] :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ α) 1)
      = ENNReal.ofReal (unitBallVolume (Fintype.card α)) := by
  have h1 : volume (Metric.closedBall (0 : EuclideanSpace ℝ α) 1)
      = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (Fintype.card α))) 1) := by
    rcases isEmpty_or_nonempty α with h | h
    · have hc : Fintype.card α = 0 := Fintype.card_eq_zero
      have he : IsEmpty (Fin (Fintype.card α)) := by rw [hc]; infer_instance
      rw [show (Metric.closedBall (0 : EuclideanSpace ℝ α) 1) = Set.univ from
          Set.eq_univ_of_forall fun x ↦ by simp [Subsingleton.elim x 0],
        show (Metric.ball (0 : EuclideanSpace ℝ (Fin (Fintype.card α))) 1) = Set.univ from
          Set.eq_univ_of_forall fun x ↦ by simp [Subsingleton.elim x 0]]
      rw [volume_euclideanSpace_eq_dirac, volume_euclideanSpace_eq_dirac]
      simp
    · have hne : Nonempty (Fin (Fintype.card α)) := by
        rw [← Fintype.card_pos_iff] at h ⊢
        simpa using h
      rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_ball, Fintype.card_fin]
  rw [h1, unitBallVolume, ENNReal.ofReal_toReal measure_ball_lt_top.ne]

theorem volume_sqBall (α : Type*) [Fintype α] :
    volume {a : α → ℝ | ∑ j, a j ^ 2 ≤ 1} = ENNReal.ofReal (unitBallVolume (Fintype.card α)) := by
  have hpre : {a : α → ℝ | ∑ j, a j ^ 2 ≤ 1}
      = (WithLp.toLp 2 : (α → ℝ) → EuclideanSpace ℝ α) ⁻¹' (Metric.closedBall 0 1) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_closedBall_zero_iff,
      EuclideanSpace.norm_eq]
    rw [show (1 : ℝ) = Real.sqrt 1 by simp, Real.sqrt_le_sqrt_iff (by positivity)]
    simp [sq_abs]
  rw [hpre, (PiLp.volume_preserving_toLp α).measure_preimage
      measurableSet_closedBall.nullMeasurableSet, volume_closedBall_euclideanSpace]

theorem measurableSet_prodSqBall {ι α : Type*} [Finite ι] [Fintype α] :
    MeasurableSet {a : ι × α → ℝ | ∀ i, ∑ j, a (i, j) ^ 2 ≤ 1} := by
  have h : {a : ι × α → ℝ | ∀ i, ∑ j, a (i, j) ^ 2 ≤ 1}
      = ⋂ i : ι, {a : ι × α → ℝ | ∑ j, a (i, j) ^ 2 ≤ 1} := by ext a; simp
  rw [h]
  exact MeasurableSet.iInter fun i ↦ (isClosed_le (by fun_prop) continuous_const).measurableSet

theorem volume_prodSqBall {ι α : Type*} [Fintype ι] [Fintype α] :
    volume {a : ι × α → ℝ | ∀ i, ∑ j, a (i, j) ^ 2 ≤ 1}
      = ENNReal.ofReal (unitBallVolume (Fintype.card α)) ^ Fintype.card ι := by
  have hmp := MeasureTheory.measurePreserving_uncurry (α := ι) (β := α) (volume : Measure ℝ)
  have hpre : (fun f : ι → α → ℝ ↦ fun p : ι × α ↦ f p.1 p.2) ⁻¹'
      {a : ι × α → ℝ | ∀ i, ∑ j, a (i, j) ^ 2 ≤ 1}
      = Set.univ.pi fun _ : ι ↦ {a : α → ℝ | ∑ j, a j ^ 2 ≤ 1} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
  rw [volume_pi, ← hmp.measure_preimage measurableSet_prodSqBall.nullMeasurableSet,
    hpre, Measure.pi_pi]
  simp only [← volume_pi, volume_sqBall, Finset.prod_const, Finset.card_univ]

end MeasureTheory

namespace NumberField.mixedEmbedding

open Module MeasureTheory NumberField NumberField.InfinitePlace
open scoped Pointwise

variable (K : Type*) [Field K] [NumberField K] (κ : Type*) [Fintype κ]

open scoped Classical in

@[expose] noncomputable def realPart (w : {w : InfinitePlace K // IsReal w}) :
    mixedPi K κ →ₗ[ℝ] EuclideanSpace ℝ κ where
  toFun x := WithLp.toLp 2 (fun j ↦ (((toMixedPi K κ).symm x) j).1 w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Classical in

@[expose] noncomputable def complexPart (w : {w : InfinitePlace K // IsComplex w}) :
    mixedPi K κ →ₗ[ℝ] EuclideanSpace ℂ κ where
  toFun x := WithLp.toLp 2 (fun j ↦ (((toMixedPi K κ).symm x) j).2 w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype κ] in
open scoped Classical in
theorem realPart_apply (w : {w : InfinitePlace K // IsReal w}) (x : mixedPi K κ) :
    realPart K κ w x = WithLp.toLp 2 (fun j ↦ (((toMixedPi K κ).symm x) j).1 w) := rfl

omit [Fintype κ] in
open scoped Classical in
theorem complexPart_apply (w : {w : InfinitePlace K // IsComplex w}) (x : mixedPi K κ) :
    complexPart K κ w x = WithLp.toLp 2 (fun j ↦ (((toMixedPi K κ).symm x) j).2 w) := rfl

open scoped Classical in

@[expose] noncomputable def mixedBall : Set (mixedPi K κ) :=
  (⋂ w : {w : InfinitePlace K // IsReal w}, realPart K κ w ⁻¹' Metric.closedBall 0 1) ∩
    ⋂ w : {w : InfinitePlace K // IsComplex w}, complexPart K κ w ⁻¹' Metric.closedBall 0 1

variable {K κ}

open scoped Classical in
theorem mem_mixedBall {x : mixedPi K κ} :
    x ∈ mixedBall K κ ↔ (∀ w, ‖realPart K κ w x‖ ≤ 1) ∧ (∀ w, ‖complexPart K κ w x‖ ≤ 1) := by
  simp [mixedBall]

open scoped Classical in
theorem mem_smul_mixedBall {r : ℝ} (hr : 0 < r) {x : mixedPi K κ} :
    x ∈ r • mixedBall K κ ↔ (∀ w, ‖realPart K κ w x‖ ≤ r) ∧ (∀ w, ‖complexPart K κ w x‖ ≤ r) := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_mixedBall]
  simp only [map_smul, _root_.norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr,
    inv_mul_le_iff₀ hr, mul_one]

open scoped Classical in
theorem convex_mixedBall : Convex ℝ (mixedBall K κ) := by
  refine Convex.inter (convex_iInter fun w ↦ ?_) (convex_iInter fun w ↦ ?_)
  · exact (convex_closedBall _ _).linear_preimage (realPart K κ w)
  · exact (convex_closedBall _ _).linear_preimage (complexPart K κ w)

open scoped Classical in
theorem neg_mem_mixedBall {x : mixedPi K κ} (hx : x ∈ mixedBall K κ) :
    -x ∈ mixedBall K κ := by
  rw [mem_mixedBall] at hx ⊢
  simpa using hx

open scoped Classical in
theorem realPart_mixedPiIsometry (w : {w : InfinitePlace K // IsReal w})
    (c : EuclideanSpace ℝ (mixedIndex K κ)) :
    realPart K κ w (mixedPiIsometry K κ c)
      = WithLp.toLp 2 (fun j ↦ WithLp.ofLp c (.inl (w, j))) := rfl

open scoped Classical in
theorem complexPart_mixedPiIsometry (w : {w : InfinitePlace K // IsComplex w})
    (c : EuclideanSpace ℝ (mixedIndex K κ)) :
    complexPart K κ w (mixedPiIsometry K κ c)
      = WithLp.toLp 2 (fun j ↦ (⟨WithLp.ofLp c (.inr (w, .inl j)),
          WithLp.ofLp c (.inr (w, .inr j))⟩ : ℂ)) := rfl

open scoped Classical in
theorem norm_sq_mixedPi (x : mixedPi K κ) :
    ‖x‖ ^ 2 = (∑ w, ‖realPart K κ w x‖ ^ 2) + ∑ w, ‖complexPart K κ w x‖ ^ 2 := by
  obtain ⟨c, rfl⟩ := (mixedPiIsometry K κ).surjective x
  rw [(mixedPiIsometry K κ).norm_map]
  rw [show ‖c‖ ^ 2 = ∑ idx, (WithLp.ofLp c idx) ^ 2 by
    rw [← EuclideanSpace.sq_norm_toLp (WithLp.ofLp c), WithLp.toLp_ofLp]]
  simp only [realPart_mixedPiIsometry, complexPart_mixedPiIsometry,
    EuclideanSpace.sq_norm_toLp, EuclideanSpace.sq_norm_toLp_complex, Complex.normSq_mk]
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

open scoped Classical in
theorem isClosed_mixedBall : IsClosed (mixedBall K κ) := by
  refine IsClosed.inter (isClosed_iInter fun w ↦ ?_) (isClosed_iInter fun w ↦ ?_)
  · exact Metric.isClosed_closedBall.preimage (realPart K κ w).continuous_of_finiteDimensional
  · exact Metric.isClosed_closedBall.preimage (complexPart K κ w).continuous_of_finiteDimensional

open scoped Classical in
theorem isBounded_mixedBall : Bornology.IsBounded (mixedBall K κ) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨(nrRealPlaces K : ℝ) + nrComplexPlaces K + 1, fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  rw [mem_mixedBall] at hx
  have hb : ‖x‖ ^ 2 ≤ (nrRealPlaces K : ℝ) + nrComplexPlaces K := by
    rw [norm_sq_mixedPi]
    gcongr with w _ w _
    · calc ∑ w, ‖realPart K κ w x‖ ^ 2 ≤ ∑ _w : {w : InfinitePlace K // IsReal w}, (1 : ℝ) :=
            Finset.sum_le_sum fun w _ ↦ by
              exact pow_le_one₀ (norm_nonneg _) (hx.1 w)
        _ = (nrRealPlaces K : ℝ) := by simp [nrRealPlaces]
    · calc ∑ w, ‖complexPart K κ w x‖ ^ 2 ≤ ∑ _w : {w : InfinitePlace K // IsComplex w}, (1 : ℝ) :=
            Finset.sum_le_sum fun w _ ↦ by
              exact pow_le_one₀ (norm_nonneg _) (hx.2 w)
        _ = (nrComplexPlaces K : ℝ) := by simp [nrComplexPlaces]
  nlinarith [norm_nonneg x, hb, Nat.cast_nonneg (α := ℝ) (nrRealPlaces K),
    Nat.cast_nonneg (α := ℝ) (nrComplexPlaces K)]

open scoped Classical in
theorem interior_mixedBall_nonempty : (interior (mixedBall K κ)).Nonempty := by
  refine ⟨0, ?_⟩
  rw [mem_interior_iff_mem_nhds]
  refine Filter.inter_mem (Filter.iInter_mem.2 fun w ↦ ?_) (Filter.iInter_mem.2 fun w ↦ ?_)
  · refine (realPart K κ w).continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds ?_
    rw [map_zero]
    exact Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ κ) one_pos
  · refine (complexPart K κ w).continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds ?_
    rw [map_zero]
    exact Metric.closedBall_mem_nhds (0 : EuclideanSpace ℂ κ) one_pos

open scoped Classical in
theorem norm_realPart_le_one_iff (w : {w : InfinitePlace K // IsReal w})
    (c : mixedIndex K κ → ℝ) :
    ‖realPart K κ w (mixedPiIsometry K κ (WithLp.toLp 2 c))‖ ≤ 1
      ↔ ∑ j, c (.inl (w, j)) ^ 2 ≤ 1 := by
  rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) (two_ne_zero), realPart_mixedPiIsometry,
    EuclideanSpace.sq_norm_toLp]

open scoped Classical in
theorem norm_complexPart_le_one_iff (w : {w : InfinitePlace K // IsComplex w})
    (c : mixedIndex K κ → ℝ) :
    ‖complexPart K κ w (mixedPiIsometry K κ (WithLp.toLp 2 c))‖ ≤ 1
      ↔ ∑ p : κ ⊕ κ, c (.inr (w, p)) ^ 2 ≤ 1 := by
  rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) (two_ne_zero), complexPart_mixedPiIsometry,
    EuclideanSpace.sq_norm_toLp_complex, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Iff.of_eq (congrArg (· ≤ 1) (Finset.sum_congr rfl fun j _ ↦ ?_))
  rw [Complex.normSq_mk]
  ring

open scoped Classical in

theorem volume_mixedBall :
    volume (mixedBall K κ)
      = ENNReal.ofReal (unitBallVolume (Fintype.card κ)) ^ nrRealPlaces K
        * ENNReal.ofReal (unitBallVolume (2 * Fintype.card κ)) ^ nrComplexPlaces K := by
  set A : Set (({w : InfinitePlace K // IsReal w} × κ) → ℝ) :=
    {a | ∀ w, ∑ j, a (w, j) ^ 2 ≤ 1} with hAdef
  set B : Set (({w : InfinitePlace K // IsComplex w} × (κ ⊕ κ)) → ℝ) :=
    {b | ∀ w, ∑ p, b (w, p) ^ 2 ≤ 1} with hBdef
  have hmp : MeasurePreserving
      (fun c : mixedIndex K κ → ℝ ↦ mixedPiIsometry K κ (WithLp.toLp 2 c)) :=
    (measurePreserving_mixedPiIsometry K κ).comp (PiLp.volume_preserving_toLp _)
  have hpre : (fun c : mixedIndex K κ → ℝ ↦ mixedPiIsometry K κ (WithLp.toLp 2 c)) ⁻¹'
      mixedBall K κ
      = (MeasurableEquiv.sumPiEquivProdPi (fun _ : mixedIndex K κ ↦ ℝ)) ⁻¹' (A ×ˢ B) := by
    ext c
    simp only [Set.mem_preimage, mem_mixedBall, norm_realPart_le_one_iff,
      norm_complexPart_le_one_iff, Set.mem_prod, hAdef, hBdef, Set.mem_ofPred_eq]
    rfl
  have hsum := measurePreserving_sumPiEquivProdPi (fun _ : mixedIndex K κ ↦ (volume : Measure ℝ))
  have hstep := hsum.measure_preimage
    ((measurableSet_prodSqBall.prod measurableSet_prodSqBall).nullMeasurableSet)
  rw [← hmp.measure_preimage isClosed_mixedBall.measurableSet.nullMeasurableSet, hpre, volume_pi,
    hstep, Measure.prod_prod, ← volume_pi, ← volume_pi, volume_prodSqBall,
    volume_prodSqBall, Fintype.card_sum, two_mul]

end NumberField.mixedEmbedding

namespace Matrix

open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} {ι : Type*} [Fintype ι]

theorem vecMul_injective_of_det_gram_ne_zero (Y : Matrix (Fin k) ι 𝕜)
    (hY : (Y * Yᴴ).det ≠ 0) : Function.Injective (fun v ↦ v ᵥ* Y) := by
  intro a b hab
  simp only at hab
  have h : (a - b) ᵥ* Y = 0 := by rw [sub_vecMul, hab, sub_self]
  have h2 : (Y * Yᴴ)ᵀ *ᵥ (a - b) = (Y * Yᴴ)ᵀ *ᵥ 0 := by
    rw [mulVec_transpose, ← vecMul_vecMul, h, zero_vecMul, mulVec_zero]
  have hdet : ((Y * Yᴴ)ᵀ).det ≠ 0 := by rwa [det_transpose]
  exact sub_eq_zero.1 (Matrix.mulVec_injective_of_det_ne_zero hdet h2)

theorem posDef_mul_conjTranspose_self (Y : Matrix (Fin k) ι 𝕜) (hY : (Y * Yᴴ).det ≠ 0) :
    (Y * Yᴴ).PosDef :=
  Matrix.PosDef.mul_conjTranspose_self Y (vecMul_injective_of_det_gram_ne_zero Y hY)

theorem exists_mul_conjTranspose_eq_one (Y : Matrix (Fin k) ι 𝕜) (hY : (Y * Yᴴ).det ≠ 0) :
    ∃ M : Matrix (Fin k) (Fin k) 𝕜, M.det ≠ 0 ∧ (M * Y) * (M * Y)ᴴ = 1 := by
  classical
  have hPD : (Y * Yᴴ).PosDef := posDef_mul_conjTranspose_self Y hY
  set L := LDL.lowerInv hPD with hL
  have hLinv : Invertible L := LDL.invertibleLowerInv hPD
  have hdiag : LDL.diag hPD = L * (Y * Yᴴ) * Lᴴ := LDL.diag_eq_lowerInv_conj hPD
  have hLvec : Function.Injective (fun v ↦ v ᵥ* L) := by
    intro a b hab
    simp only at hab
    have : (a - b) ᵥ* L = 0 := by rw [sub_vecMul, hab, sub_self]
    have h2 : Lᵀ *ᵥ (a - b) = Lᵀ *ᵥ 0 := by rw [mulVec_transpose, this, mulVec_zero]
    have hdet : (Lᵀ).det ≠ 0 := by
      rw [det_transpose]
      exact (isUnit_iff_ne_zero).1 (isUnit_det_of_invertible L)
    exact sub_eq_zero.1 (Matrix.mulVec_injective_of_det_ne_zero hdet h2)
  have hDPD : (LDL.diag hPD).PosDef := by
    rw [hdiag]; exact hPD.mul_mul_conjTranspose_same hLvec
  have hd : ∀ i, 0 < LDL.diagEntries hPD i := Matrix.posDef_diagonal_iff.1 hDPD
  set r : Fin k → ℝ := fun i ↦ RCLike.re (LDL.diagEntries hPD i) with hr
  have hrpos : ∀ i, 0 < r i := fun i ↦ (RCLike.pos_iff.1 (hd i)).1
  have hdr : ∀ i, LDL.diagEntries hPD i = ((r i : ℝ) : 𝕜) := by
    intro i
    have := (RCLike.pos_iff.1 (hd i)).2
    exact (RCLike.ext (by simp [hr]) (by simp [this])).symm
  set D : Matrix (Fin k) (Fin k) 𝕜 := diagonal (fun i ↦ ((Real.sqrt (r i))⁻¹ : ℝ)) with hD
  refine ⟨D * L, ?_, ?_⟩
  · rw [det_mul, det_diagonal]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_)
      ((isUnit_iff_ne_zero).1 (isUnit_det_of_invertible L))
    simp only [ne_eq, RCLike.ofReal_eq_zero, inv_eq_zero]
    exact (Real.sqrt_pos.2 (hrpos i)).ne'
  · have hstep : (D * L) * Y * ((D * L) * Y)ᴴ = D * (L * (Y * Yᴴ) * Lᴴ) * Dᴴ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [hstep, ← hdiag, LDL.diag, hD, diagonal_conjTranspose, diagonal_mul_diagonal,
      diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg _ (_root_.funext fun i ↦ ?_)
    simp only [Pi.star_apply, RCLike.star_def, RCLike.conj_ofReal, hdr i]
    rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
    norm_cast
    field_simp
    rw [Real.sq_sqrt (hrpos i).le, div_self (hrpos i).ne']

theorem sum_norm_sq_mulVec (B : Matrix (Fin k) ι 𝕜) (hB : B * Bᴴ = 1) (a : Fin k → 𝕜) :
    ∑ j, ‖∑ l, B l j * a l‖ ^ 2 = ∑ l, ‖a l‖ ^ 2 := by
  have hδ : ∀ l l' : Fin k, (∑ j, B l j * (starRingEnd 𝕜) (B l' j)) = if l = l' then 1 else 0 := by
    intro l l'
    have h := congrFun (congrFun hB l) l'
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ ↦ rfl
  have main : ∀ j : ι, ((‖∑ l, B l j * a l‖ ^ 2 : ℝ) : 𝕜)
      = ∑ l, ∑ l', (B l j * (starRingEnd 𝕜) (B l' j)) * (a l * (starRingEnd 𝕜) (a l')) := by
    intro j
    rw [RCLike.ofReal_pow, ← RCLike.mul_conj, map_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ by
      rw [map_mul]; ring
  have hcast : ((∑ j, ‖∑ l, B l j * a l‖ ^ 2 : ℝ) : 𝕜) = ((∑ l, ‖a l‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_sum, RCLike.ofReal_sum]
    simp only [main]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm, RCLike.ofReal_pow, ← RCLike.mul_conj]
    calc ∑ l', ∑ j, (B l j * (starRingEnd 𝕜) (B l' j)) * (a l * (starRingEnd 𝕜) (a l'))
        = ∑ l', (∑ j, B l j * (starRingEnd 𝕜) (B l' j)) * (a l * (starRingEnd 𝕜) (a l')) :=
          Finset.sum_congr rfl fun l' _ ↦ (Finset.sum_mul _ _ _).symm
      _ = a l * (starRingEnd 𝕜) (a l) := by
          rw [Finset.sum_eq_single l]
          · simp [hδ l l]
          · intro l' _ hne
            simp [hδ l l', Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ l) h
  exact_mod_cast hcast

end Matrix

namespace NumberField.mixedEmbedding

open Module MeasureTheory NumberField NumberField.InfinitePlace Matrix

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] {k : ℕ}

omit [Fintype ι] in
open scoped Classical in
theorem symm_mixedPiMap (Y : Matrix (Fin k) ι (mixedSpace K)) (u : mixedPi K (Fin k)) :
    (toMixedPi K ι).symm (mixedPiMap Y u) = Yᵀ *ᵥ ((toMixedPi K (Fin k)).symm u) := by
  rw [mixedPiMap]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.coe_restrictScalars, Matrix.toLin'_apply]
  exact (toMixedPi K ι).symm_apply_apply _

variable (K ι k) in
open scoped Classical in

@[expose] def ofLocal (A : {w : InfinitePlace K // IsReal w} → Matrix (Fin k) ι ℝ)
    (B : {w : InfinitePlace K // IsComplex w} → Matrix (Fin k) ι ℂ) :
    Matrix (Fin k) ι (mixedSpace K) :=
  Matrix.of fun l j ↦ (fun w ↦ A w l j, fun w ↦ B w l j)

omit [Fintype ι] in
open scoped Classical in
theorem realPart_mixedPiMap (A : {w : InfinitePlace K // IsReal w} → Matrix (Fin k) ι ℝ)
    (B : {w : InfinitePlace K // IsComplex w} → Matrix (Fin k) ι ℂ)
    (w : {w : InfinitePlace K // IsReal w}) (u : mixedPi K (Fin k)) :
    realPart K ι w (mixedPiMap (ofLocal K ι k A B) u)
      = WithLp.toLp 2 (fun j ↦ ∑ l, A w l j * ((toMixedPi K (Fin k)).symm u l).1 w) := by
  rw [realPart_apply, symm_mixedPiMap]
  congr 1
  funext j
  simp [Matrix.mulVec, dotProduct, ofLocal, Prod.fst_sum, Finset.sum_apply]

omit [Fintype ι] in
open scoped Classical in
theorem complexPart_mixedPiMap (A : {w : InfinitePlace K // IsReal w} → Matrix (Fin k) ι ℝ)
    (B : {w : InfinitePlace K // IsComplex w} → Matrix (Fin k) ι ℂ)
    (w : {w : InfinitePlace K // IsComplex w}) (u : mixedPi K (Fin k)) :
    complexPart K ι w (mixedPiMap (ofLocal K ι k A B) u)
      = WithLp.toLp 2 (fun j ↦ ∑ l, B w l j * ((toMixedPi K (Fin k)).symm u l).2 w) := by
  rw [complexPart_apply, symm_mixedPiMap]
  congr 1
  funext j
  simp [Matrix.mulVec, dotProduct, ofLocal, Prod.snd_sum, Finset.sum_apply]

open scoped Classical in
theorem norm_realPart_mixedPiMap
    {A : {w : InfinitePlace K // IsReal w} → Matrix (Fin k) ι ℝ}
    {B : {w : InfinitePlace K // IsComplex w} → Matrix (Fin k) ι ℂ}
    (hA : ∀ w, A w * (A w)ᴴ = 1) (w : {w : InfinitePlace K // IsReal w})
    (u : mixedPi K (Fin k)) :
    ‖realPart K ι w (mixedPiMap (ofLocal K ι k A B) u)‖ = ‖realPart K (Fin k) w u‖ := by
  have h1 : ‖realPart K ι w (mixedPiMap (ofLocal K ι k A B) u)‖ ^ 2
      = ‖realPart K (Fin k) w u‖ ^ 2 := by
    rw [realPart_mixedPiMap, EuclideanSpace.sq_norm_toLp, realPart_apply,
      EuclideanSpace.sq_norm_toLp]
    have h := sum_norm_sq_mulVec (A w) (hA w) (fun l ↦ ((toMixedPi K (Fin k)).symm u l).1 w)
    simpa only [Real.norm_eq_abs, sq_abs] using h
  rw [← Real.sqrt_sq (norm_nonneg (realPart K ι w (mixedPiMap (ofLocal K ι k A B) u))),
    ← Real.sqrt_sq (norm_nonneg (realPart K (Fin k) w u)), h1]

open scoped Classical in
theorem norm_complexPart_mixedPiMap
    {A : {w : InfinitePlace K // IsReal w} → Matrix (Fin k) ι ℝ}
    {B : {w : InfinitePlace K // IsComplex w} → Matrix (Fin k) ι ℂ}
    (hB : ∀ w, B w * (B w)ᴴ = 1) (w : {w : InfinitePlace K // IsComplex w})
    (u : mixedPi K (Fin k)) :
    ‖complexPart K ι w (mixedPiMap (ofLocal K ι k A B) u)‖ = ‖complexPart K (Fin k) w u‖ := by
  have h1 : ‖complexPart K ι w (mixedPiMap (ofLocal K ι k A B) u)‖ ^ 2
      = ‖complexPart K (Fin k) w u‖ ^ 2 := by
    rw [complexPart_mixedPiMap, EuclideanSpace.sq_norm_toLp_complex, complexPart_apply,
      EuclideanSpace.sq_norm_toLp_complex]
    have h := sum_norm_sq_mulVec (B w) (hB w) (fun l ↦ ((toMixedPi K (Fin k)).symm u l).2 w)
    simpa only [Complex.sq_norm] using h
  rw [← Real.sqrt_sq (norm_nonneg (complexPart K ι w (mixedPiMap (ofLocal K ι k A B) u))),
    ← Real.sqrt_sq (norm_nonneg (complexPart K (Fin k) w u)), h1]

open scoped Classical in

theorem norm_mixedPiMap_ofLocal
    {A : {w : InfinitePlace K // IsReal w} → Matrix (Fin k) ι ℝ}
    {B : {w : InfinitePlace K // IsComplex w} → Matrix (Fin k) ι ℂ}
    (hA : ∀ w, A w * (A w)ᴴ = 1) (hB : ∀ w, B w * (B w)ᴴ = 1) (u : mixedPi K (Fin k)) :
    ‖mixedPiMap (ofLocal K ι k A B) u‖ = ‖u‖ := by
  have h1 : ‖mixedPiMap (ofLocal K ι k A B) u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_mixedPi, norm_sq_mixedPi]
    congr 1
    · exact Finset.sum_congr rfl fun w _ ↦ by rw [norm_realPart_mixedPiMap hA]
    · exact Finset.sum_congr rfl fun w _ ↦ by rw [norm_complexPart_mixedPiMap hB]
  rw [← Real.sqrt_sq (norm_nonneg (mixedPiMap (ofLocal K ι k A B) u)),
    ← Real.sqrt_sq (norm_nonneg u), h1]

open scoped Classical in

theorem preimage_mixedBall_mixedPiMap
    {A : {w : InfinitePlace K // IsReal w} → Matrix (Fin k) ι ℝ}
    {B : {w : InfinitePlace K // IsComplex w} → Matrix (Fin k) ι ℂ}
    (hA : ∀ w, A w * (A w)ᴴ = 1) (hB : ∀ w, B w * (B w)ᴴ = 1) :
    (mixedPiMap (ofLocal K ι k A B)) ⁻¹' mixedBall K ι = mixedBall K (Fin k) := by
  ext u
  simp only [Set.mem_preimage, mem_mixedBall, norm_realPart_mixedPiMap hA,
    norm_complexPart_mixedPiMap hB]

end NumberField.mixedEmbedding

namespace NumberField.mixedEmbedding

open Module MeasureTheory NumberField NumberField.InfinitePlace Matrix

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] {k : ℕ}

open scoped Classical in

@[expose] def evalReal (K : Type*) [Field K]
    (w : {w : InfinitePlace K // IsReal w}) : mixedSpace K →+* ℝ :=
  (Pi.evalRingHom _ w).comp (RingHom.fst _ _)

open scoped Classical in

@[expose] def evalComplex (K : Type*) [Field K]
    (w : {w : InfinitePlace K // IsComplex w}) : mixedSpace K →+* ℂ :=
  (Pi.evalRingHom _ w).comp (RingHom.snd _ _)

omit [NumberField K] in
open scoped Classical in
@[simp] theorem evalReal_apply (w : {w : InfinitePlace K // IsReal w}) (z : mixedSpace K) :
    evalReal K w z = z.1 w := rfl

omit [NumberField K] in
open scoped Classical in
@[simp] theorem evalComplex_apply (w : {w : InfinitePlace K // IsComplex w}) (z : mixedSpace K) :
    evalComplex K w z = z.2 w := rfl

omit [Fintype ι] [NumberField K] in
open scoped Classical in
theorem map_conjTranspose_evalReal (w : {w : InfinitePlace K // IsReal w})
    (Z : Matrix (Fin k) ι (mixedSpace K)) :
    (Zᴴ).map (evalReal K w) = ((Z.map (evalReal K w))ᴴ) := by
  ext j l
  simp [Matrix.conjTranspose_apply]

omit [Fintype ι] [NumberField K] in
open scoped Classical in
theorem map_conjTranspose_evalComplex (w : {w : InfinitePlace K // IsComplex w})
    (Z : Matrix (Fin k) ι (mixedSpace K)) :
    (Zᴴ).map (evalComplex K w) = ((Z.map (evalComplex K w))ᴴ) := by
  ext j l
  simp [Matrix.conjTranspose_apply]

omit [NumberField K] in
open scoped Classical in
theorem det_gram_evalReal (w : {w : InfinitePlace K // IsReal w})
    (Z : Matrix (Fin k) ι (mixedSpace K)) :
    ((Z * Zᴴ).det).1 w
      = ((Z.map (evalReal K w)) * (Z.map (evalReal K w))ᴴ).det := by
  have h := RingHom.map_det (evalReal K w) (Z * Zᴴ)
  rw [evalReal_apply] at h
  rw [h]
  congr 1
  rw [RingHom.mapMatrix_apply, Matrix.map_mul, map_conjTranspose_evalReal]

omit [NumberField K] in
open scoped Classical in
theorem det_gram_evalComplex (w : {w : InfinitePlace K // IsComplex w})
    (Z : Matrix (Fin k) ι (mixedSpace K)) :
    ((Z * Zᴴ).det).2 w
      = ((Z.map (evalComplex K w)) * (Z.map (evalComplex K w))ᴴ).det := by
  have h := RingHom.map_det (evalComplex K w) (Z * Zᴴ)
  rw [evalComplex_apply] at h
  rw [h]
  congr 1
  rw [RingHom.mapMatrix_apply, Matrix.map_mul, map_conjTranspose_evalComplex]

open scoped Classical in

theorem exists_ofLocal_eq_mul (Z : Matrix (Fin k) ι (mixedSpace K))
    (hZ : LinearMap.det (mixedPiEnd Z) ≠ 0) :
    ∃ (A : {w : InfinitePlace K // IsReal w} → Matrix (Fin k) ι ℝ)
      (B : {w : InfinitePlace K // IsComplex w} → Matrix (Fin k) ι ℂ)
      (M : Matrix (Fin k) (Fin k) (mixedSpace K)),
      (∀ w, A w * (A w)ᴴ = 1) ∧ (∀ w, B w * (B w)ᴴ = 1) ∧ ofLocal K ι k A B = M * Z := by
  rw [det_mixedPiEnd, norm_mixedSpace] at hZ
  have hR : ∀ w : {w : InfinitePlace K // IsReal w},
      (((Z * Zᴴ).det).1 w) ≠ 0 := by
    intro w h
    exact hZ (by rw [Finset.prod_eq_zero (Finset.mem_univ w) h, zero_mul])
  have hC : ∀ w : {w : InfinitePlace K // IsComplex w},
      (((Z * Zᴴ).det).2 w) ≠ 0 := by
    intro w h
    refine hZ ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ w) (by rw [h, map_zero]), mul_zero]
  choose MR hMRdet hMR using fun w : {w : InfinitePlace K // IsReal w} ↦
    exists_mul_conjTranspose_eq_one (Z.map (evalReal K w))
      (by rw [← det_gram_evalReal]; exact hR w)
  choose MC hMCdet hMC using fun w : {w : InfinitePlace K // IsComplex w} ↦
    exists_mul_conjTranspose_eq_one (Z.map (evalComplex K w))
      (by rw [← det_gram_evalComplex]; exact hC w)
  refine ⟨fun w ↦ MR w * Z.map (evalReal K w), fun w ↦ MC w * Z.map (evalComplex K w),
    ofLocal K (Fin k) k MR MC, hMR, hMC, ?_⟩
  ext l j w
  · change (MR w * Z.map (evalReal K w)) l j = ((ofLocal K (Fin k) k MR MC * Z) l j).1 w
    rw [Matrix.mul_apply, Matrix.mul_apply, Prod.fst_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l' _ ↦ rfl
  · change (MC w * Z.map (evalComplex K w)) l j = ((ofLocal K (Fin k) k MR MC * Z) l j).2 w
    rw [Matrix.mul_apply, Matrix.mul_apply, Prod.snd_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l' _ ↦ rfl

omit [Fintype ι] in
open scoped Classical in
theorem mixedPiMap_mul (M : Matrix (Fin k) (Fin k) (mixedSpace K))
    (Y : Matrix (Fin k) ι (mixedSpace K)) (u : mixedPi K (Fin k)) :
    mixedPiMap (M * Y) u = mixedPiMap Y (mixedPiMap M u) := by
  refine (toMixedPi K ι).symm.injective ?_
  rw [symm_mixedPiMap, symm_mixedPiMap, symm_mixedPiMap, Matrix.transpose_mul,
    Matrix.mulVec_mulVec]

omit [Fintype ι] in
theorem exists_linearIndependent_span_eq [Finite ι] (V : Submodule K (ι → K)) :
    ∃ y : Fin (finrank K V) → (ι → K), LinearIndependent K y ∧
      Submodule.span K (Set.range y) = V := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨fun l ↦ ((Module.finBasis K V) l : ι → K), ?_, ?_⟩
  · exact (Module.finBasis K V).linearIndependent.map' V.subtype (by simp)
  · rw [show (Set.range fun l ↦ ((Module.finBasis K V) l : ι → K))
        = V.subtype '' (Set.range (Module.finBasis K V)) by rw [← Set.range_comp]; rfl,
      Submodule.span_image, (Module.finBasis K V).span_eq, Submodule.map_top,
      Submodule.range_subtype]

open scoped Classical in
theorem finrank_mixedPi (n : ℕ) : finrank ℝ (mixedPi K (Fin n)) = n * finrank ℚ K := by
  rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (∀ _ : Fin n, euclidean.mixedSpace K)),
    Module.finrank_pi_fintype ℝ]
  simp [euclidean.finrank]

open scoped Classical in

theorem volume_preimage_mixedBall_mixedSpan [LinearOrder ι] (V : Submodule K (ι → K)) :
    volume ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedBall K ι)
      = ENNReal.ofReal (unitBallVolume (finrank K V)) ^ nrRealPlaces K
        * ENNReal.ofReal (unitBallVolume (2 * finrank K V)) ^ nrComplexPlaces K := by
  obtain ⟨y, hy, hspan⟩ := exists_linearIndependent_span_eq V
  have hYdet : LinearMap.det (mixedPiEnd ((Matrix.of y).map (mixedEmbedding K))) ≠ 0 :=
    (NumberField.det_mixedPiEnd_pos hy).ne'
  obtain ⟨A, B, M, hA, hB, hEM⟩ :=
    exists_ofLocal_eq_mul ((Matrix.of y).map (mixedEmbedding K)) hYdet
  have hiso : ∀ u, ‖mixedPiMap (ofLocal K ι (finrank K V) A B) u‖ = ‖u‖ :=
    norm_mixedPiMap_ofLocal hA hB
  have hEinj : Function.Injective (mixedPiMap (ofLocal K ι (finrank K V) A B)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have h := hiso u
    rw [hu, norm_zero] at h
    exact norm_eq_zero.1 h.symm
  have hYinj : Function.Injective (mixedPiMap ((Matrix.of y).map (mixedEmbedding K))) :=
    NumberField.mixedPiMap_injective _ hYdet
  have hsubEY : LinearMap.range (mixedPiMap (ofLocal K ι (finrank K V) A B))
      ≤ LinearMap.range (mixedPiMap ((Matrix.of y).map (mixedEmbedding K))) := by
    rintro _ ⟨u, rfl⟩
    rw [hEM, mixedPiMap_mul]
    exact ⟨_, rfl⟩
  have hsubVY : V.mixedSpan
      ≤ LinearMap.range (mixedPiMap ((Matrix.of y).map (mixedEmbedding K))) := by
    rw [Submodule.mixedSpan, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hspan ▸ hx)
    exact ⟨toMixedPi K (Fin (finrank K V)) (fun l ↦ mixedEmbedding K (c l)),
      NumberField.mixedPiMap_emb y c⟩
  have hdimE : finrank ℝ ↥(LinearMap.range (mixedPiMap (ofLocal K ι (finrank K V) A B)))
      = finrank K V * finrank ℚ K := by
    rw [LinearMap.finrank_range_of_inj hEinj, finrank_mixedPi]
  have hdimY : finrank ℝ ↥(LinearMap.range (mixedPiMap ((Matrix.of y).map (mixedEmbedding K))))
      = finrank K V * finrank ℚ K := by
    rw [LinearMap.finrank_range_of_inj hYinj, finrank_mixedPi]
  have hdimV : finrank ℝ ↥V.mixedSpan = finrank K V * finrank ℚ K := by
    rw [V.finrank_mixedSpan, mul_comm]
  have hrange : LinearMap.range (mixedPiMap (ofLocal K ι (finrank K V) A B)) = V.mixedSpan := by
    rw [Submodule.eq_of_le_of_finrank_eq hsubEY (by rw [hdimE, hdimY]),
      Submodule.eq_of_le_of_finrank_eq hsubVY (by rw [hdimV, hdimY])]
  have hmem : ∀ u, mixedPiMap (ofLocal K ι (finrank K V) A B) u ∈ V.mixedSpan :=
    fun u ↦ hrange ▸ LinearMap.mem_range_self _ u
  have hgbij : Function.Bijective
      ((mixedPiMap (ofLocal K ι (finrank K V) A B)).codRestrict V.mixedSpan hmem) := by
    refine ⟨fun a b hab ↦ hEinj (congrArg Subtype.val hab), ?_⟩
    rintro ⟨z, hz⟩
    rw [← hrange] at hz
    obtain ⟨u, hu⟩ := hz
    exact ⟨u, Subtype.ext hu⟩
  let Φ : mixedPi K (Fin (finrank K V)) ≃ₗᵢ[ℝ] ↥V.mixedSpan :=
    { LinearEquiv.ofBijective _ hgbij with norm_map' := fun u ↦ hiso u }
  have hmp := LinearIsometryEquiv.measurePreserving (E := mixedPi K (Fin (finrank K V)))
    (F := ↥V.mixedSpan) Φ
  have hclosed : IsClosed ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedBall K ι) :=
    isClosed_mixedBall.preimage continuous_subtype_val
  have hpre : (Φ : mixedPi K (Fin (finrank K V)) → ↥V.mixedSpan) ⁻¹'
      ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedBall K ι)
      = mixedBall K (Fin (finrank K V)) := by
    rw [← Set.preimage_comp]
    exact preimage_mixedBall_mixedPiMap hA hB
  rw [← hmp.measure_preimage hclosed.measurableSet.nullMeasurableSet, hpre, volume_mixedBall,
    Fintype.card_fin]

end NumberField.mixedEmbedding

end

end SubspaceVendoredSource33

/- Upstream proof source: ArithmeticHeights.MixedCube; private names suffixed STV34. -/
section SubspaceVendoredSource34
 

public section

open MeasureTheory Measure Set ENNReal Pointwise
open scoped Real

namespace NumberField.mixedEmbedding

open Module MeasureTheory NumberField NumberField.InfinitePlace

variable (K : Type*) [Field K] [NumberField K] (κ : Type*) [Fintype κ]

@[expose] def mixedBlock : mixedIndex K κ →
    ({w : InfinitePlace K // IsReal w} × κ) ⊕ ({w : InfinitePlace K // IsComplex w} × κ) :=
  Sum.elim Sum.inl fun q ↦ Sum.inr (q.1, Sum.elim id id q.2)

variable {K κ}

omit [Fintype κ] in

def realBlockEquiv (w : {w : InfinitePlace K // IsReal w}) (j : κ) :
    {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨Sum.inl (w, j), rfl⟩
  left_inv := by
    rintro ⟨idx | idx, hidx⟩
    · refine Subtype.ext ?_
      simpa [mixedBlock] using hidx.symm
    · simp [mixedBlock] at hidx
  right_inv _ := rfl

omit [Fintype κ] in

def complexBlockEquiv (w : {w : InfinitePlace K // IsComplex w}) (j : κ) :
    {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)} ≃ (Unit ⊕ Unit) where
  toFun a :=
    Sum.elim (fun _ ↦ Sum.inl ())
      (fun q ↦ Sum.elim (fun _ ↦ Sum.inl ()) (fun _ ↦ Sum.inr ()) q.2) a.1
  invFun := Sum.elim (fun _ ↦ ⟨Sum.inr (w, Sum.inl j), rfl⟩)
    fun _ ↦ ⟨Sum.inr (w, Sum.inr j), rfl⟩
  left_inv := by
    rintro ⟨idx | ⟨w', s | s⟩, hidx⟩
    · simp [mixedBlock] at hidx
    · refine Subtype.ext ?_
      simp only [mixedBlock, Sum.elim_inr, Sum.inr.injEq, Prod.mk.injEq, Sum.elim_inl,
        id_eq] at hidx
      simp [hidx.1, hidx.2]
    · refine Subtype.ext ?_
      simp only [mixedBlock, Sum.elim_inr, Sum.inr.injEq, Prod.mk.injEq, Sum.elim_inr,
        id_eq] at hidx
      simp [hidx.1, hidx.2]
  right_inv := by rintro (⟨⟩ | ⟨⟩) <;> rfl

open scoped Classical in
omit [Fintype κ] [NumberField K] in
theorem card_realBlock (w : {w : InfinitePlace K // IsReal w}) (j : κ)
    [Fintype {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)}] :
    Fintype.card {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)} = 1 := by
  rw [Fintype.card_congr (realBlockEquiv w j), Fintype.card_punit]

open scoped Classical in
omit [Fintype κ] [NumberField K] in
theorem card_complexBlock (w : {w : InfinitePlace K // IsComplex w}) (j : κ)
    [Fintype {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)}] :
    Fintype.card {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)} = 2 := by
  rw [Fintype.card_congr (complexBlockEquiv w j)]
  simp

open scoped Classical in
omit [Fintype κ] [NumberField K] in
theorem sum_realBlock (w : {w : InfinitePlace K // IsReal w}) (j : κ)
    [Fintype {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)}]
    (f : mixedIndex K κ → ℝ) :
    ∑ idx : {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)}, f idx
      = f (Sum.inl (w, j)) := by
  rw [← Equiv.sum_comp (realBlockEquiv w j).symm
    (fun idx : {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)} ↦ f idx)]
  simp [realBlockEquiv]

open scoped Classical in
omit [Fintype κ] [NumberField K] in
theorem sum_complexBlock (w : {w : InfinitePlace K // IsComplex w}) (j : κ)
    [Fintype {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)}]
    (f : mixedIndex K κ → ℝ) :
    ∑ idx : {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)}, f idx
      = f (Sum.inr (w, Sum.inl j)) + f (Sum.inr (w, Sum.inr j)) := by
  rw [← Equiv.sum_comp (complexBlockEquiv w j).symm
    (fun idx : {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)} ↦ f idx)]
  simp [complexBlockEquiv]

variable (K κ)

open scoped Classical in

@[expose] noncomputable def realCoord (w : {w : InfinitePlace K // IsReal w}) (j : κ) :
    mixedPi K κ →ₗ[ℝ] ℝ where
  toFun x := realPart K κ w x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Classical in

@[expose] noncomputable def complexCoord (w : {w : InfinitePlace K // IsComplex w}) (j : κ) :
    mixedPi K κ →ₗ[ℝ] ℂ where
  toFun x := complexPart K κ w x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Classical in

@[expose] noncomputable def mixedCube : Set (mixedPi K κ) :=
  (⋂ (w : {w : InfinitePlace K // IsReal w}) (j : κ),
      realCoord K κ w j ⁻¹' Metric.closedBall 0 (ballRadius 1)) ∩
    ⋂ (w : {w : InfinitePlace K // IsComplex w}) (j : κ),
      complexCoord K κ w j ⁻¹' Metric.closedBall 0 (ballRadius 2)

variable {K κ}

open scoped Classical in
omit [Fintype κ] in
theorem mem_mixedCube {x : mixedPi K κ} :
    x ∈ mixedCube K κ ↔ (∀ w j, |realCoord K κ w j x| ≤ ballRadius 1) ∧
      ∀ w j, ‖complexCoord K κ w j x‖ ≤ ballRadius 2 := by
  simp [mixedCube, Real.norm_eq_abs]

private theorem sq_norm_complex_mk_STV34 (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_mk]; ring

open scoped Classical in
theorem preimage_mixedCube_mixedPiIsometry :
    (mixedPiIsometry K κ) ⁻¹' mixedCube K κ = prodBall (mixedBlock K κ) := by
  ext c
  have hR : ∀ (w : {w : InfinitePlace K // IsReal w}) (j : κ),
      (|realCoord K κ w j (mixedPiIsometry K κ c)| ≤ ballRadius 1)
        ↔ (∑ idx : {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)},
              WithLp.ofLp c ↑idx ^ 2
            ≤ ballRadius (Fintype.card
                {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)}) ^ 2) := by
    intro w j
    rw [card_realBlock, sum_realBlock w j (fun idx ↦ WithLp.ofLp c idx ^ 2),
      ← sq_le_sq_iff_abs_le (ballRadius_pos 1).le]
    rfl
  have hC : ∀ (w : {w : InfinitePlace K // IsComplex w}) (j : κ),
      (‖complexCoord K κ w j (mixedPiIsometry K κ c)‖ ≤ ballRadius 2)
        ↔ (∑ idx : {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)},
              WithLp.ofLp c ↑idx ^ 2
            ≤ ballRadius (Fintype.card
                {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)}) ^ 2) := by
    intro w j
    rw [card_complexBlock, sum_complexBlock w j (fun idx ↦ WithLp.ofLp c idx ^ 2),
      ← sq_norm_complex_mk_STV34, sq_le_sq_iff_abs_le (ballRadius_pos 2).le, abs_norm]
    rfl
  rw [Set.mem_preimage, mem_mixedCube]
  change _ ↔ ∀ k, _
  rw [Sum.forall]
  refine and_congr ?_ ?_
  · rw [Prod.forall]
    exact forall_congr' fun w ↦ forall_congr' fun j ↦ hR w j
  · rw [Prod.forall]
    exact forall_congr' fun w ↦ forall_congr' fun j ↦ hC w j

open scoped Classical in
theorem sq_norm_realPart (w : {w : InfinitePlace K // IsReal w}) (x : mixedPi K κ) :
    ‖realPart K κ w x‖ ^ 2 = ∑ j, realCoord K κ w j x ^ 2 := by
  rw [realPart_apply, EuclideanSpace.sq_norm_toLp]
  rfl

open scoped Classical in
theorem sq_norm_complexPart (w : {w : InfinitePlace K // IsComplex w}) (x : mixedPi K κ) :
    ‖complexPart K κ w x‖ ^ 2 = ∑ j, ‖complexCoord K κ w j x‖ ^ 2 := by
  rw [complexPart_apply, EuclideanSpace.sq_norm_toLp_complex]
  exact Finset.sum_congr rfl fun j _ ↦ (Complex.sq_norm _).symm

open scoped Classical in
omit [Fintype κ] in
theorem convex_mixedCube : Convex ℝ (mixedCube K κ) := by
  refine Convex.inter (convex_iInter fun w ↦ convex_iInter fun j ↦ ?_)
    (convex_iInter fun w ↦ convex_iInter fun j ↦ ?_)
  · exact (convex_closedBall _ _).linear_preimage (realCoord K κ w j)
  · exact (convex_closedBall _ _).linear_preimage (complexCoord K κ w j)

open scoped Classical in
omit [Fintype κ] in
theorem neg_mem_mixedCube {x : mixedPi K κ} (hx : x ∈ mixedCube K κ) : -x ∈ mixedCube K κ := by
  rw [mem_mixedCube] at hx ⊢
  simpa using hx

open scoped Classical in
omit [Fintype κ] in
theorem isClosed_mixedCube [Finite κ] : IsClosed (mixedCube K κ) := by
  let _i : Fintype κ := Fintype.ofFinite κ
  refine IsClosed.inter (isClosed_iInter fun w ↦ isClosed_iInter fun j ↦ ?_)
    (isClosed_iInter fun w ↦ isClosed_iInter fun j ↦ ?_)
  · exact Metric.isClosed_closedBall.preimage
      (realCoord K κ w j).continuous_of_finiteDimensional
  · exact Metric.isClosed_closedBall.preimage
      (complexCoord K κ w j).continuous_of_finiteDimensional

open scoped Classical in
omit [Fintype κ] in
theorem isBounded_mixedCube [Finite κ] : Bornology.IsBounded (mixedCube K κ) := by
  let _i : Fintype κ := Fintype.ofFinite κ
  rw [Metric.isBounded_iff_subset_closedBall 0]
  set c : ℝ := max (ballRadius 1) (ballRadius 2) with hc
  have hc0 : 0 ≤ c := le_trans (ballRadius_pos 1).le (le_max_left _ _)
  set R : ℝ := Real.sqrt
    (((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℝ) * Fintype.card κ * c ^ 2) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R ^ 2 = ((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℝ) * Fintype.card κ * c ^ 2 :=
    Real.sq_sqrt (by positivity)
  refine ⟨R, fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff, ← abs_norm, ← sq_le_sq_iff_abs_le hR0]
  rw [mem_mixedCube] at hx
  have h1 : ∀ w, ‖realPart K κ w x‖ ^ 2 ≤ (Fintype.card κ : ℝ) * c ^ 2 := by
    intro w
    rw [sq_norm_realPart]
    calc ∑ j, realCoord K κ w j x ^ 2 ≤ ∑ _j : κ, c ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) ((hx.1 w j).trans (le_max_left _ _)) 2
      _ = (Fintype.card κ : ℝ) * c ^ 2 := by simp
  have h2 : ∀ w, ‖complexPart K κ w x‖ ^ 2 ≤ (Fintype.card κ : ℝ) * c ^ 2 := by
    intro w
    rw [sq_norm_complexPart]
    calc ∑ j, ‖complexCoord K κ w j x‖ ^ 2 ≤ ∑ _j : κ, c ^ 2 :=
          Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (norm_nonneg _) ((hx.2 w j).trans (le_max_right _ _)) 2
      _ = (Fintype.card κ : ℝ) * c ^ 2 := by simp
  rw [hRsq, norm_sq_mixedPi]
  have e1 : ∑ w : {w : InfinitePlace K // IsReal w}, ‖realPart K κ w x‖ ^ 2
      ≤ (nrRealPlaces K : ℝ) * ((Fintype.card κ : ℝ) * c ^ 2) := by
    calc ∑ w : {w : InfinitePlace K // IsReal w}, ‖realPart K κ w x‖ ^ 2
        ≤ ∑ _w : {w : InfinitePlace K // IsReal w}, (Fintype.card κ : ℝ) * c ^ 2 :=
          Finset.sum_le_sum fun w _ ↦ h1 w
      _ = (nrRealPlaces K : ℝ) * ((Fintype.card κ : ℝ) * c ^ 2) := by
          simp [nrRealPlaces, mul_comm]
  have e2 : ∑ w : {w : InfinitePlace K // IsComplex w}, ‖complexPart K κ w x‖ ^ 2
      ≤ (nrComplexPlaces K : ℝ) * ((Fintype.card κ : ℝ) * c ^ 2) := by
    calc ∑ w : {w : InfinitePlace K // IsComplex w}, ‖complexPart K κ w x‖ ^ 2
        ≤ ∑ _w : {w : InfinitePlace K // IsComplex w}, (Fintype.card κ : ℝ) * c ^ 2 :=
          Finset.sum_le_sum fun w _ ↦ h2 w
      _ = (nrComplexPlaces K : ℝ) * ((Fintype.card κ : ℝ) * c ^ 2) := by
          simp [nrComplexPlaces, mul_comm]
  push_cast
  nlinarith [e1, e2]

open scoped Classical in
omit [Fintype κ] in
theorem interior_mixedCube_nonempty [Finite κ] : (interior (mixedCube K κ)).Nonempty := by
  let _i : Fintype κ := Fintype.ofFinite κ
  refine ⟨0, ?_⟩
  rw [mem_interior_iff_mem_nhds]
  refine Filter.inter_mem (Filter.iInter_mem.2 fun w ↦ Filter.iInter_mem.2 fun j ↦ ?_)
    (Filter.iInter_mem.2 fun w ↦ Filter.iInter_mem.2 fun j ↦ ?_)
  · refine (realCoord K κ w j).continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds ?_
    rw [map_zero]
    exact Metric.closedBall_mem_nhds (0 : ℝ) (ballRadius_pos 1)
  · refine (complexCoord K κ w j).continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds ?_
    rw [map_zero]
    exact Metric.closedBall_mem_nhds (0 : ℂ) (ballRadius_pos 2)

open scoped Classical in

theorem hasSliceBound_mixedCube :
    HasSliceBound (volume : Measure (mixedPi K κ)) gaussDensity (mixedCube K κ) := by
  have hmp : MeasurePreserving ((mixedPiIsometry K κ).symm) (volume : Measure (mixedPi K κ))
      (volume : Measure (EuclideanSpace ℝ (mixedIndex K κ))) :=
    LinearIsometryEquiv.measurePreserving _
  have h := HasSliceBound.of_measurePreserving (mixedPiIsometry K κ).symm.toLinearEquiv hmp
    (mixedPiIsometry K κ).continuous.measurable measurable_gaussDensity
    (measurableSet_prodBall (mixedBlock K κ)) (hasSliceBound_prodBall (mixedBlock K κ))
  have hdens : (fun x : mixedPi K κ ↦ gaussDensity ((mixedPiIsometry K κ).symm.toLinearEquiv x))
      = gaussDensity := by
    funext x
    rw [gaussDensity_def, gaussDensity_def,
      show ((mixedPiIsometry K κ).symm.toLinearEquiv) x = (mixedPiIsometry K κ).symm x from rfl,
      (mixedPiIsometry K κ).symm.norm_map]
  have hset : ((mixedPiIsometry K κ).symm.toLinearEquiv) ⁻¹' prodBall (mixedBlock K κ)
      = mixedCube K κ := by
    rw [← preimage_mixedCube_mixedPiIsometry, Set.preimage_preimage]
    simp
  rw [hdens, hset] at h
  exact h

open scoped Classical in

theorem one_le_volume_preimage_mixedCube (V : Submodule ℝ (mixedPi K κ)) :
    1 ≤ volume {y : V | (y : mixedPi K κ) ∈ mixedCube K κ} :=
  one_le_volume_subtype_mem (E := mixedPi K κ) (Q := mixedCube K κ)
    isClosed_mixedCube.measurableSet convex_mixedCube
    (fun _ hx ↦ neg_mem_mixedCube hx) hasSliceBound_mixedCube V

open scoped Classical in
omit [Fintype κ] in
theorem mem_smul_mixedCube {r : ℝ} (hr : 0 < r) {x : mixedPi K κ} :
    x ∈ r • mixedCube K κ ↔ (∀ w j, |realCoord K κ w j x| ≤ r * ballRadius 1) ∧
      ∀ w j, ‖complexCoord K κ w j x‖ ≤ r * ballRadius 2 := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_mixedCube]
  simp only [map_smul, smul_eq_mul, abs_mul, abs_inv, _root_.norm_smul,
    norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_le_iff₀ hr]
end NumberField.mixedEmbedding

end

end SubspaceVendoredSource34

/- Upstream proof source: ArithmeticHeights.BombieriVaalerMaxNorm; private names suffixed STV35. -/
section SubspaceVendoredSource35
 

public section

open scoped Real

namespace NumberField.mixedEmbedding

open Module MeasureTheory NumberField NumberField.InfinitePlace
open scoped Pointwise

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

open scoped Classical in
omit [Fintype ι] in
theorem abs_realCoord_mixedPiEmb (w : {w : InfinitePlace K // IsReal w}) (x : ι → K) (j : ι) :
    |realCoord K ι w j (mixedPiEmb K ι x)| = w.1 (x j) := by
  have hs : (toMixedPi K ι).symm (mixedPiEmb K ι x) = fun l ↦ mixedEmbedding K (x l) := by
    rw [mixedPiEmb_apply]
    exact (toMixedPi K ι).symm_apply_apply _
  have hval : realCoord K ι w j (mixedPiEmb K ι x)
      = (((toMixedPi K ι).symm (mixedPiEmb K ι x)) j).1 w := rfl
  have hw : w.1 (x j) = ‖(mixedEmbedding K (x j)).1 w‖ := by
    rw [← normAtPlace_apply_of_isReal w.2, normAtPlace_apply]
  rw [hval, hs, hw, Real.norm_eq_abs]

open scoped Classical in
omit [Fintype ι] in
theorem norm_complexCoord_mixedPiEmb (w : {w : InfinitePlace K // IsComplex w}) (x : ι → K)
    (j : ι) : ‖complexCoord K ι w j (mixedPiEmb K ι x)‖ = w.1 (x j) := by
  have hs : (toMixedPi K ι).symm (mixedPiEmb K ι x) = fun l ↦ mixedEmbedding K (x l) := by
    rw [mixedPiEmb_apply]
    exact (toMixedPi K ι).symm_apply_apply _
  have hval : complexCoord K ι w j (mixedPiEmb K ι x)
      = (((toMixedPi K ι).symm (mixedPiEmb K ι x)) j).2 w := rfl
  have hw : w.1 (x j) = ‖(mixedEmbedding K (x j)).2 w‖ := by
    rw [← normAtPlace_apply_of_isComplex w.2, normAtPlace_apply]
  rw [hval, hs, hw]

open scoped Classical in
omit [Fintype ι] in
theorem iSup_le_of_mem_smul_mixedCube_isReal {r : ℝ} (hr : 0 < r) {x : ι → K}
    (hmem : mixedPiEmb K ι x ∈ r • mixedCube K ι) (w : {w : InfinitePlace K // IsReal w}) :
    (⨆ j, w.1 (x j)) ≤ r * ballRadius 1 := by
  rw [mem_smul_mixedCube hr] at hmem
  refine Real.iSup_le (fun j ↦ ?_) (mul_nonneg hr.le (ballRadius_pos 1).le)
  rw [← abs_realCoord_mixedPiEmb w x j]
  exact hmem.1 w j

open scoped Classical in
omit [Fintype ι] in
theorem iSup_le_of_mem_smul_mixedCube_isComplex {r : ℝ} (hr : 0 < r) {x : ι → K}
    (hmem : mixedPiEmb K ι x ∈ r • mixedCube K ι) (w : {w : InfinitePlace K // IsComplex w}) :
    (⨆ j, w.1 (x j)) ≤ r * ballRadius 2 := by
  rw [mem_smul_mixedCube hr] at hmem
  refine Real.iSup_le (fun j ↦ ?_) (mul_nonneg hr.le (ballRadius_pos 2).le)
  rw [← norm_complexCoord_mixedPiEmb w x j]
  exact hmem.2 w j

omit [Fintype ι] in
open scoped Classical in

theorem mulHeight_le_of_mem_smul_mixedCube [Finite ι] {r : ℝ} (hr : 0 < r) {x : ι → K}
    (hx : x ≠ 0)
    (hint : ∀ l, ∃ z : 𝓞 K, (z : K) = x l)
    (hmem : mixedPiEmb K ι x ∈ r • mixedCube K ι) :
    Height.mulHeight x ≤ (r * ballRadius 1) ^ nrRealPlaces K
      * ((r * ballRadius 2) ^ 2) ^ nrComplexPlaces K := by
  have hb1 : (0 : ℝ) ≤ r * ballRadius 1 := mul_nonneg hr.le (ballRadius_pos 1).le
  have hb2 : (0 : ℝ) ≤ r * ballRadius 2 := mul_nonneg hr.le (ballRadius_pos 2).le
  have harch : (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
      ≤ (r * ballRadius 1) ^ nrRealPlaces K * ((r * ballRadius 2) ^ 2) ^ nrComplexPlaces K := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (InfinitePlace K))
      (fun v ↦ v.IsReal)]
    refine mul_le_mul ?_ ?_
      (Finset.prod_nonneg fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg _ _) _)
      (by positivity)
    · calc ∏ v ∈ Finset.univ.filter (fun v : InfinitePlace K ↦ v.IsReal),
              (⨆ i, v (x i)) ^ v.mult
          ≤ ∏ _v ∈ Finset.univ.filter (fun v : InfinitePlace K ↦ v.IsReal), (r * ballRadius 1) := by
            refine Finset.prod_le_prod₀
              (fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg _ _) _) fun v hv ↦ ?_
            rw [Finset.mem_filter] at hv
            rw [show v.mult = 1 from mult_isReal ⟨v, hv.2⟩, pow_one]
            exact iSup_le_of_mem_smul_mixedCube_isReal hr hmem ⟨v, hv.2⟩
        _ = (r * ballRadius 1) ^ nrRealPlaces K := by
            rw [Finset.prod_const, ← Fintype.card_subtype]
    · calc ∏ v ∈ Finset.univ.filter (fun v : InfinitePlace K ↦ ¬ v.IsReal),
              (⨆ i, v (x i)) ^ v.mult
          ≤ ∏ _v ∈ Finset.univ.filter (fun v : InfinitePlace K ↦ ¬ v.IsReal),
              ((r * ballRadius 2) ^ 2) := by
            refine Finset.prod_le_prod₀
              (fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg _ _) _) fun v hv ↦ ?_
            rw [Finset.mem_filter] at hv
            have hc : v.IsComplex := not_isReal_iff_isComplex.1 hv.2
            rw [show v.mult = 2 from mult_isComplex ⟨v, hc⟩]
            exact pow_le_pow_left₀ (Real.iSup_nonneg fun i ↦ apply_nonneg _ _)
              (iSup_le_of_mem_smul_mixedCube_isComplex hr hmem ⟨v, hc⟩) 2
        _ = ((r * ballRadius 2) ^ 2) ^ nrComplexPlaces K := by
            rw [Finset.prod_const, ← Fintype.card_subtype]
            congr 1
            exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_isReal_iff_isComplex)
  have hfin := finprod_finitePlace_le_one hx hint
  have hfin0 : 0 ≤ ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) :=
    finprod_nonneg fun v ↦ Real.iSup_nonneg fun i ↦ apply_nonneg _ _
  have harch0 : 0 ≤ ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult :=
    Finset.prod_nonneg fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg _ _) _
  rw [NumberField.mulHeight_eq hx]
  calc (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) * ∏ᶠ v : FinitePlace K, ⨆ i, v (x i)
      ≤ ((r * ballRadius 1) ^ nrRealPlaces K * ((r * ballRadius 2) ^ 2) ^ nrComplexPlaces K) * 1 :=
        mul_le_mul harch hfin hfin0 (by positivity)
    _ = _ := mul_one _

end NumberField.mixedEmbedding

namespace NumberField.mixedEmbedding

open Module MeasureTheory NumberField NumberField.InfinitePlace
open scoped Pointwise

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

omit [Fintype ι] in
open scoped Classical in
theorem mulHeight_le_pow_of_mem_smul_mixedCube [Finite ι] {r : ℝ} (hr : 0 < r) {x : ι → K}
    (hx : x ≠ 0)
    (hint : ∀ l, ∃ z : 𝓞 K, (z : K) = x l)
    (hmem : mixedPiEmb K ι x ∈ r • mixedCube K ι) :
    Height.mulHeight x ≤ ((2 : ℝ)⁻¹ ^ nrRealPlaces K * (π : ℝ)⁻¹ ^ nrComplexPlaces K)
      * r ^ finrank ℚ K := by
  refine (mulHeight_le_of_mem_smul_mixedCube hr hx hint hmem).trans (le_of_eq ?_)
  have hb2 : (ballRadius 2) ^ 2 = (π : ℝ)⁻¹ := by
    rw [ballRadius_two, div_pow, one_pow, Real.sq_sqrt Real.pi_pos.le, inv_eq_one_div]
  have e1 : (r * ballRadius 1) ^ nrRealPlaces K
      = (2 : ℝ)⁻¹ ^ nrRealPlaces K * r ^ nrRealPlaces K := by
    rw [ballRadius_one, mul_pow, one_div]; ring
  have e2 : ((r * ballRadius 2) ^ 2) ^ nrComplexPlaces K
      = (π : ℝ)⁻¹ ^ nrComplexPlaces K * r ^ (2 * nrComplexPlaces K) := by
    rw [mul_pow, hb2, mul_pow, ← pow_mul]; ring
  rw [e1, e2, ← InfinitePlace.card_add_two_mul_card_eq_rank K, pow_add]
  ring

section Span

variable [LinearOrder ι] (V : Submodule K (ι → K))

omit [Fintype ι] [LinearOrder ι] in
open scoped Classical in
theorem convex_preimage_mixedCube :
    Convex ℝ ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) :=
  convex_mixedCube.linear_preimage (V.mixedSpan.subtype)

omit [Fintype ι] [LinearOrder ι] in
open scoped Classical in
theorem neg_mem_preimage_mixedCube {x : ↥V.mixedSpan}
    (hx : x ∈ (Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) :
    -x ∈ (Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι := by
  simpa using neg_mem_mixedCube hx

omit [Fintype ι] [LinearOrder ι] in
open scoped Classical in
theorem isClosed_preimage_mixedCube [Finite ι] :
    IsClosed ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) :=
  isClosed_mixedCube.preimage continuous_subtype_val

omit [Fintype ι] [LinearOrder ι] in
open scoped Classical in
theorem isBounded_preimage_mixedCube [Finite ι] :
    Bornology.IsBounded ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) := by
  let _i : Fintype ι := Fintype.ofFinite ι
  obtain ⟨M, hM⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : mixedPi K ι)).1 (isBounded_mixedCube (K := K))
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨M, fun x hx ↦ ?_⟩
  have h := hM hx
  rw [mem_closedBall_zero_iff] at h ⊢
  exact h

omit [Fintype ι] [LinearOrder ι] in
open scoped Classical in
theorem interior_preimage_mixedCube_nonempty [Finite ι] :
    (interior ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι)).Nonempty := by
  let _i : Fintype ι := Fintype.ofFinite ι
  refine ⟨0, ?_⟩
  rw [mem_interior_iff_mem_nhds]
  refine continuous_subtype_val.continuousAt.preimage_mem_nhds ?_
  exact convex_mixedCube.mem_nhds_zero_of_symmetric (fun x hx ↦ neg_mem_mixedCube hx)
    interior_mixedCube_nonempty

open scoped Classical in

theorem prod_successiveMinimum_mixedCube_le :
    (∏ i ∈ Finset.range (finrank ℚ K * finrank K V),
        ZLattice.successiveMinimum V.mixedLattice
          ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) i)
      ≤ (2 : ℝ) ^ (finrank ℚ K * finrank K V)
          * (((2 : ℝ)⁻¹ ^ nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)|)
              ^ finrank K V * V.arakelovMulHeight) := by
  have hmink := ZLattice.prod_successiveMinimum_mul_measure_le V.mixedLattice volume
    (convex_preimage_mixedCube V) (fun x hx ↦ neg_mem_preimage_mixedCube V hx)
    (interior_preimage_mixedCube_nonempty V) (isBounded_preimage_mixedCube V)
  rw [V.finrank_mixedSpan, Submodule.covolume_mixedLattice] at hmink
  have hfinite : volume ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) ≠ ⊤ :=
    (isBounded_preimage_mixedCube V).measure_lt_top.ne
  have hvol1 : (1 : ℝ)
      ≤ (volume ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι)).toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hfinite (one_le_volume_preimage_mixedCube _)
  have hprod0 : 0 ≤ ∏ i ∈ Finset.range (finrank ℚ K * finrank K V),
      ZLattice.successiveMinimum V.mixedLattice
        ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) i :=
    Finset.prod_nonneg fun i hi ↦ (ZLattice.successiveMinimum_pos V.mixedLattice
      (convex_preimage_mixedCube V) (fun x hx ↦ neg_mem_preimage_mixedCube V hx)
      (interior_preimage_mixedCube_nonempty V) (isBounded_preimage_mixedCube V)
      (by rw [V.finrank_mixedSpan]; exact Finset.mem_range.1 hi)).le
  refine le_trans ?_ hmink
  nlinarith [hprod0, hvol1]

end Span

end NumberField.mixedEmbedding
namespace NumberField

open Module MeasureTheory NumberField NumberField.InfinitePlace Matrix
open NumberField.mixedEmbedding
open scoped Pointwise

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

section Main

variable [LinearOrder ι] (V : Submodule K (ι → K))

open scoped Classical in

theorem exists_basis_prod_mulHeight_le :
    ∃ x : Fin (finrank K V) → (ι → K), LinearIndependent K x ∧
      (∀ l, x l ∈ V.integerPoints) ∧
      (∏ l, Height.mulHeight (x l))
        ≤ (2 / π) ^ (finrank K V * nrComplexPlaces K)
            * (Real.sqrt |(NumberField.discr K : ℝ)| ^ finrank K V * V.arakelovMulHeight) := by
  set B : Set ↥V.mixedSpan := (Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι with hB
  have hconv := convex_preimage_mixedCube V
  have hsymm : ∀ z ∈ B, -z ∈ B := fun z hz ↦ neg_mem_preimage_mixedCube V hz
  have hintn := interior_preimage_mixedCube_nonempty V
  have hbdd := isBounded_preimage_mixedCube V
  have hcl := isClosed_preimage_mixedCube V
  obtain ⟨v, hvL, hvind, hvmem⟩ :=
    ZLattice.exists_linearIndependent_mem_smul_successiveMinimum V.mixedLattice hconv hsymm hintn
      hbdd hcl
  have hfr : finrank ℝ ↥V.mixedSpan = finrank ℚ K * finrank K V := V.finrank_mixedSpan
  set e : Fin (finrank ℚ K * finrank K V) ≃ Fin (finrank ℝ ↥V.mixedSpan) := finCongr hfr.symm
    with he
  have hlift : ∀ j, ∃ z ∈ V.integerPoints, mixedPiEmb K ι z = ((v (e j) : mixedPi K ι)) :=
    fun j ↦ (mem_mixedLattice_iff V).1 (hvL (e j))
  choose x hxmem hxemb using hlift
  set fQ : (ι → K) →ₗ[ℚ] mixedPi K ι := (mixedPiEmb K ι).toAddMonoidHom.toRatLinearMap with hfQ
  have hindR : LinearIndependent ℝ (fQ ∘ x) := by
    have h1 : LinearIndependent ℝ (fun j ↦ v (e j)) := hvind.comp e e.injective
    have h2 : LinearIndependent ℝ (fun j ↦ ((v (e j) : mixedPi K ι))) :=
      h1.map' (V.mixedSpan.subtype) (Submodule.ker_subtype _)
    have hfQapp : ∀ z, fQ z = mixedPiEmb K ι z := fun z ↦ rfl
    simpa only [Function.comp_def, hfQapp, hxemb] using h2
  obtain ⟨s, hsind, hsle⟩ :=
    LinearIndependent.exists_linearIndependent_comp_finrank_mul (F := ℚ) (E := ℝ) fQ hindR
  refine ⟨x ∘ s, hsind, fun l ↦ hxmem _, ?_⟩
  set lam : ℕ → ℝ := ZLattice.successiveMinimum V.mixedLattice B with hlam
  set C : ℝ := (2 : ℝ)⁻¹ ^ nrRealPlaces K * (π : ℝ)⁻¹ ^ nrComplexPlaces K with hC
  have hCpos : 0 < C := by
    have := Real.pi_pos
    positivity
  have hdpos : 0 < finrank ℚ K := Module.finrank_pos
  have hlampos : ∀ i, i < finrank ℚ K * finrank K V → 0 < lam i := fun i hi ↦
    ZLattice.successiveMinimum_pos V.mixedLattice hconv hsymm hintn hbdd (by rw [hfr]; exact hi)
  have hlamnn : ∀ i, 0 ≤ lam i := by
    intro i
    rcases lt_or_ge i (finrank ℚ K * finrank K V) with h | h
    · exact (hlampos i h).le
    · rw [hlam, ZLattice.successiveMinimum_eq_zero_of_le _ _ (by rw [hfr]; exact h)]
  have hlammono : ∀ i j, i ≤ j → j < finrank ℚ K * finrank K V → lam i ≤ lam j :=
    fun i j hij hj ↦
      ZLattice.successiveMinimum_le_of_le hij (by rw [hfr]; exact hj) hconv hsymm hintn
  have hsmulcoe : ∀ (r : ℝ) (z : ↥V.mixedSpan), z ∈ r • B →
      (z : mixedPi K ι) ∈ r • mixedCube K ι := by
    rintro r z ⟨b, hb, rfl⟩
    exact ⟨(b : mixedPi K ι), hb, by simp⟩
  have hheight : ∀ l : Fin (finrank K V),
      Height.mulHeight ((x ∘ s) l) ≤ C * lam (finrank ℚ K * l.val) ^ finrank ℚ K := by
    intro l
    have hsl : (s l).val < finrank ℚ K * finrank K V := (s l).isLt
    have hdl : finrank ℚ K * l.val < finrank ℚ K * finrank K V :=
      (Nat.mul_lt_mul_left hdpos).2 l.isLt
    have hmem : mixedPiEmb K ι (x (s l)) ∈ (lam (s l).val) • mixedCube K ι := by
      have h := hsmulcoe _ _ (hvmem (e (s l)))
      rwa [← hxemb (s l)] at h
    have hintg : ∀ j, ∃ z : 𝓞 K, (z : K) = (x (s l)) j :=
      (Submodule.mem_integerPoints.1 (hxmem (s l))).2
    have h1 : Height.mulHeight (x (s l)) ≤ C * (lam (s l).val) ^ finrank ℚ K :=
      mulHeight_le_pow_of_mem_smul_mixedCube (hlampos _ hsl) (hsind.ne_zero l) hintg hmem
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hlampos _ hsl).le (hlammono _ _ (hsle l) hdl) _) hCpos.le
  have key : ∀ (t h : ℝ) (a b k : ℕ),
      ((2 : ℝ)⁻¹ ^ a * (π : ℝ)⁻¹ ^ b) ^ k * ((2 : ℝ) ^ ((a + 2 * b) * k)
          * (((2 : ℝ)⁻¹ ^ b * t) ^ k * h))
        = (2 / π : ℝ) ^ (k * b) * (t ^ k * h) := by
    intro t h a b k
    have hπ : π ≠ 0 := Real.pi_ne_zero
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul, div_pow]
    simp only [inv_pow]
    field_simp
    ring
  calc (∏ l, Height.mulHeight ((x ∘ s) l))
      ≤ ∏ l : Fin (finrank K V), C * lam (finrank ℚ K * l.val) ^ finrank ℚ K :=
        Finset.prod_le_prod₀ (fun l _ ↦ (Height.mulHeight_pos _).le) fun l _ ↦ hheight l
    _ = C ^ finrank K V * ∏ l : Fin (finrank K V), lam (finrank ℚ K * l.val) ^ finrank ℚ K := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ C ^ finrank K V * ∏ j ∈ Finset.range (finrank ℚ K * finrank K V), lam j := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Fin.prod_univ_eq_prod_range (fun i ↦ lam (finrank ℚ K * i) ^ finrank ℚ K)]
        exact Finset.prod_pow_le_prod_range hlamnn hlammono _ _ le_rfl
    _ ≤ C ^ finrank K V * ((2 : ℝ) ^ (finrank ℚ K * finrank K V)
          * (((2 : ℝ)⁻¹ ^ nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)|)
              ^ finrank K V * V.arakelovMulHeight)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact prod_successiveMinimum_mixedCube_le V
    _ = (2 / π) ^ (finrank K V * nrComplexPlaces K)
          * (Real.sqrt |(NumberField.discr K : ℝ)| ^ finrank K V * V.arakelovMulHeight) := by
        rw [hC, ← InfinitePlace.card_add_two_mul_card_eq_rank K]
        exact key _ _ _ _ _

open scoped Classical in

theorem exists_basis_prod_absMulHeight_le' :
    ∃ x : Fin (finrank K V) → (ι → K), LinearIndependent K x ∧
      (∀ l, x l ∈ V.integerPoints) ∧
      (∏ l, absMulHeight (x l))
        ≤ (2 / π) ^ ((finrank K V * nrComplexPlaces K : ℝ) / finrank ℚ K)
          * |(NumberField.discr K : ℝ)| ^ ((finrank K V : ℝ) / (2 * finrank ℚ K))
          * V.arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹ := by
  obtain ⟨x, hind, hmem, hle⟩ := exists_basis_prod_mulHeight_le V
  refine ⟨x, hind, hmem, ?_⟩
  have hdne : ((finrank ℚ K : ℝ)) ≠ 0 := Nat.cast_ne_zero.2 (Module.finrank_pos).ne'
  have hHpos := V.arakelovMulHeight_pos
  have hprod : (∏ l, absMulHeight (x l))
      = (∏ l, Height.mulHeight (x l)) ^ (finrank ℚ K : ℝ)⁻¹ := by
    rw [← Real.finsetProd_rpow _ _ (fun l _ ↦ (Height.mulHeight_pos _).le) _]
    exact Finset.prod_congr rfl fun l _ ↦ absMulHeight_eq _
  rw [hprod]
  have hstep := Real.rpow_le_rpow (Finset.prod_nonneg fun l _ ↦ (Height.mulHeight_pos _).le)
    hle (by positivity : (0 : ℝ) ≤ (finrank ℚ K : ℝ)⁻¹)
  refine hstep.trans (le_of_eq ?_)
  have hD : (Real.sqrt |(NumberField.discr K : ℝ)| ^ finrank K V) ^ ((finrank ℚ K : ℝ))⁻¹
      = |(NumberField.discr K : ℝ)| ^ ((finrank K V : ℝ) / (2 * finrank ℚ K)) := by
    rw [Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (|(NumberField.discr K : ℝ)| ^ (1 / 2 : ℝ)) (finrank K V),
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    field_simp
  have hpi : ((2 / π : ℝ) ^ (finrank K V * nrComplexPlaces K)) ^ ((finrank ℚ K : ℝ))⁻¹
      = (2 / π : ℝ) ^ ((finrank K V * nrComplexPlaces K : ℝ) / finrank ℚ K) := by
    have h0 : (0 : ℝ) ≤ 2 / π := by positivity
    rw [← Real.rpow_natCast (2 / π : ℝ) (finrank K V * nrComplexPlaces K), ← Real.rpow_mul h0]
    congr 1
    push_cast
    ring
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), hD, hpi]
  ring

open scoped Classical in

theorem exists_basis_prod_absMulHeight_le :
    ∃ x : Fin (finrank K V) → (ι → K), LinearIndependent K x ∧
      (∀ l, x l ∈ V.integerPoints) ∧
      (∏ l, absMulHeight (x l))
        ≤ |(NumberField.discr K : ℝ)| ^ ((finrank K V : ℝ) / (2 * finrank ℚ K))
          * V.arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹ := by
  obtain ⟨x, hind, hmem, hle⟩ := exists_basis_prod_absMulHeight_le' V
  refine ⟨x, hind, hmem, hle.trans ?_⟩
  have hpi1 : (2 / π : ℝ) ^ ((finrank K V * nrComplexPlaces K : ℝ) / finrank ℚ K) ≤ 1 := by
    refine Real.rpow_le_one (by positivity) ?_ (by positivity)
    rw [div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hpos : (0 : ℝ) ≤ |(NumberField.discr K : ℝ)| ^ ((finrank K V : ℝ) / (2 * finrank ℚ K))
      * V.arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹ :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg V.arakelovMulHeight_pos.le _)
  rw [mul_assoc]
  exact mul_le_of_le_one_left hpos hpi1

end Main

section Kernel

variable [LinearOrder ι] {m : ℕ}

open scoped Classical in

theorem exists_basis_ker_prod_absMulHeight_le' {μ : Type*} (A : Matrix μ ι K) {k : ℕ}
    (hk : finrank K (LinearMap.ker A.mulVecLin) = k) :
    ∃ b : Basis (Fin k) K ↥(LinearMap.ker A.mulVecLin),
      (∀ l j, IsIntegral ℤ ((b l : ι → K) j)) ∧
      (∏ l, absMulHeight (fun j ↦ (b l : ι → K) j)) ≤
        (2 / π) ^ ((k * nrComplexPlaces K : ℝ) / finrank ℚ K)
          * |(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K))
          * (Submodule.span K (Set.range A.row)).arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹ := by
  subst hk
  obtain ⟨x, hind, hmem, hle⟩ :=
    exists_basis_prod_absMulHeight_le' (LinearMap.ker A.mulVecLin)
  have hxV : ∀ l, x l ∈ LinearMap.ker A.mulVecLin :=
    fun l ↦ (Submodule.mem_integerPoints.1 (hmem l)).1
  have hind' : LinearIndependent K (fun l ↦ (⟨x l, hxV l⟩ : ↥(LinearMap.ker A.mulVecLin))) :=
    LinearIndependent.of_comp (LinearMap.ker A.mulVecLin).subtype hind
  have hsp : Submodule.span K
      (Set.range (fun l ↦ (⟨x l, hxV l⟩ : ↥(LinearMap.ker A.mulVecLin)))) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hind', Fintype.card_fin]
  refine ⟨Basis.mk hind' (le_of_eq hsp.symm), ?_, ?_⟩
  · intro l j
    rw [Basis.coe_mk]
    obtain ⟨z, hz⟩ := (Submodule.mem_integerPoints.1 (hmem l)).2 j
    rw [show ((⟨x l, hxV l⟩ : ↥(LinearMap.ker A.mulVecLin)) : ι → K) j = x l j from rfl, ← hz]
    exact z.2
  · rw [Basis.coe_mk, ← Matrix.arakelovMulHeight_ker_mulVecLin A]
    exact hle

open scoped Classical in

theorem exists_basis_ker_prod_absMulHeight_le {μ : Type*} (A : Matrix μ ι K) {k : ℕ}
    (hk : finrank K (LinearMap.ker A.mulVecLin) = k) :
    ∃ b : Basis (Fin k) K ↥(LinearMap.ker A.mulVecLin),
      (∀ l j, IsIntegral ℤ ((b l : ι → K) j)) ∧
      (∏ l, absMulHeight (fun j ↦ (b l : ι → K) j)) ≤
        |(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K))
          * (Submodule.span K (Set.range A.row)).arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹ := by
  obtain ⟨b, hint, hle⟩ := exists_basis_ker_prod_absMulHeight_le' A hk
  refine ⟨b, hint, hle.trans ?_⟩
  have hpi1 : (2 / π : ℝ) ^ ((k * nrComplexPlaces K : ℝ) / finrank ℚ K) ≤ 1 := by
    refine Real.rpow_le_one (by positivity) ?_ (by positivity)
    rw [div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hpos : (0 : ℝ) ≤ |(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K))
      * (Submodule.span K (Set.range A.row)).arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹ :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (Submodule.arakelovMulHeight_pos _).le _)
  rw [mul_assoc]
  exact mul_le_of_le_one_left hpos hpi1

end Kernel

end NumberField

end

end SubspaceVendoredSource35

/- Upstream proof source: ArithmeticHeights.Hadamard; private names suffixed STV36. -/
section SubspaceVendoredSource36
 

public section

namespace Matrix

open Module exteriorPower

section Submatrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {q : ℕ}

theorem plucker_row_submatrix {κ : Type*} [Fintype κ] [LinearOrder κ]
    (B : Matrix (Fin q) κ R) (f : ι ↪o κ) (s : Set.powersetCard ι q) :
    plucker q (B.submatrix id f).row s
      = plucker q B.row ⟨(s : Finset ι).map f.toEmbedding, Set.powersetCard.mem_iff.2 (by
          simp [Set.powersetCard.card_eq s])⟩ := by
  rw [plucker_apply, plucker_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_apply]
  congr 1
  funext i j
  simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.row]
  congr 1
  exact congrFun (Finset.orderEmbOfFin_unique _
    (fun x ↦ Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem _ _ x))
    (f.strictMono.comp (Finset.orderEmbOfFin _ _).strictMono)) j

end Submatrix

section Monotone

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {ι : Type*} [Fintype ι] [LinearOrder ι] {q : ℕ}

theorem det_mul_transpose_self_submatrix_le {κ : Type*} [Fintype κ] [LinearOrder κ]
    (B : Matrix (Fin q) κ K) (f : ι ↪o κ) :
    ((B.submatrix id f) * (B.submatrix id f)ᵀ).det ≤ (B * Bᵀ).det := by
  classical
  rw [det_mul_transpose_self_eq_sum_sq, det_mul_transpose_self_eq_sum_sq]
  set F : Set.powersetCard ι q → Set.powersetCard κ q := fun s ↦
    ⟨(s : Finset ι).map f.toEmbedding, Set.powersetCard.mem_iff.2 (by
      simp [Set.powersetCard.card_eq s])⟩ with hFdef
  have hF : Function.Injective F := fun s t h ↦
    Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h))
  calc ∑ s : Set.powersetCard ι q, plucker q (B.submatrix id f).row s ^ 2
      = ∑ s : Set.powersetCard ι q, plucker q B.row (F s) ^ 2 :=
        Finset.sum_congr rfl fun s _ ↦ by rw [plucker_row_submatrix]
    _ = ∑ t ∈ Finset.image F Finset.univ, plucker q B.row t ^ 2 :=
        (Finset.sum_image (f := fun t ↦ plucker q B.row t ^ 2) fun x _ y _ h ↦ hF h).symm
    _ ≤ ∑ t : Set.powersetCard κ q, plucker q B.row t ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

theorem det_mul_transpose_self_le_det_add (V W : Matrix (Fin q) ι K) :
    (V * Vᵀ).det ≤ (V * Vᵀ + W * Wᵀ).det := by
  set B : Matrix (Fin q) (ι ⊕ₗ ι) K := Matrix.of fun i j ↦ Sum.elim (V i) (W i) (ofLex j) with hB
  have h1 : B.submatrix id (OrderEmbedding.ofStrictMono (⇑toLex ∘ Sum.inl)
      Sum.Lex.inl_strictMono) = V := rfl
  have h2 : B * Bᵀ = V * Vᵀ + W * Wᵀ := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      show (∑ c : ι ⊕ₗ ι, B i c * Bᵀ c j) = ∑ c : ι ⊕ ι, B i (toLex c) * Bᵀ (toLex c) j from
        Fintype.sum_equiv (toLex (α := ι ⊕ ι)) _ _ fun c ↦ rfl, Fintype.sum_sum_type]
    rfl
  have h := det_mul_transpose_self_submatrix_le B
    (OrderEmbedding.ofStrictMono (⇑toLex ∘ Sum.inl) Sum.Lex.inl_strictMono)
  rwa [h1, h2] at h

end Monotone

section Hadamard

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {ι : Type*} [Fintype ι] [LinearOrder ι] {p q : ℕ}

theorem det_mul_transpose_self_fromRows_le (A : Matrix (Fin p) ι K) (B : Matrix (Fin q) ι K) :
    ((fromRows A B) * (fromRows A B)ᵀ).det ≤ (A * Aᵀ).det * (B * Bᵀ).det := by
  rcases eq_or_ne (A * Aᵀ).det 0 with hA | hA
  · 
    rw [hA, zero_mul]
    refine le_of_eq ?_
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hA
    have hx : (c ᵥ* A) ᵥ* Aᵀ = 0 := by rw [Matrix.vecMul_vecMul]; exact hc
    have h2 : (c ᵥ* A) ⬝ᵥ (c ᵥ* A) = 0 := by
      nth_rewrite 2 [← Matrix.mulVec_transpose]
      rw [Matrix.dotProduct_mulVec, hx, zero_dotProduct]
    have hcA : c ᵥ* A = 0 := dotProduct_self_eq_zero.1 h2
    refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨Sum.elim c 0, ?_, ?_⟩
    · exact fun h ↦ hc0 (_root_.funext fun i ↦ congrFun h (Sum.inl i))
    · rw [← Matrix.vecMul_vecMul, Matrix.vecMul_fromRows]
      simp [hcA]
  · 
    have hAu : IsUnit (A * Aᵀ).det := isUnit_iff_ne_zero.2 hA
    set X : Matrix (Fin q) (Fin p) K := B * Aᵀ * (A * Aᵀ)⁻¹ with hX
    set B' : Matrix (Fin q) ι K := B - X * A with hB'
    have hXA : X * (A * Aᵀ) = B * Aᵀ := by
      rw [hX, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAu, Matrix.mul_one]
    have hB'A : B' * Aᵀ = 0 := by
      rw [hB', Matrix.sub_mul, Matrix.mul_assoc, hXA, sub_self]
    have hAB' : A * B'ᵀ = 0 := by
      have h := congrArg Matrix.transpose hB'A
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h

    have hUdet : (fromBlocks (1 : Matrix (Fin p) (Fin p) K) 0 (-X) 1).det = 1 := by
      rw [Matrix.det_fromBlocks_zero₁₂]
      simp
    have hUM : (fromBlocks (1 : Matrix (Fin p) (Fin p) K) 0 (-X) 1) * fromRows A B
        = fromRows A B' := by
      rw [Matrix.fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero,
        Matrix.one_mul, Matrix.neg_mul, hB']
      congr 1
      abel
    have key : ((fromRows A B') * (fromRows A B')ᵀ).det = (A * Aᵀ).det * (B' * B'ᵀ).det := by
      rw [Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols, hAB',
        Matrix.det_fromBlocks_zero₁₂]
    have hdetM : ((fromRows A B) * (fromRows A B)ᵀ).det
        = ((fromRows A B') * (fromRows A B')ᵀ).det := by
      rw [← hUM, Matrix.transpose_mul, ← Matrix.mul_assoc,
        Matrix.mul_assoc _ (fromRows A B) _, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_transpose, hUdet, one_mul, mul_one]

    have hBeq : B = B' + X * A := by rw [hB']; abel
    have hY1 : B' * (X * A)ᵀ = 0 := by
      rw [Matrix.transpose_mul, ← Matrix.mul_assoc, hB'A, Matrix.zero_mul]
    have hY2 : (X * A) * B'ᵀ = 0 := by rw [Matrix.mul_assoc, hAB', Matrix.mul_zero]
    have hsplit : B * Bᵀ = B' * B'ᵀ + (X * A) * (X * A)ᵀ := by
      conv_lhs => rw [hBeq]
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hY1, hY2]
      abel
    calc ((fromRows A B) * (fromRows A B)ᵀ).det = (A * Aᵀ).det * (B' * B'ᵀ).det := by
          rw [hdetM, key]
      _ ≤ (A * Aᵀ).det * (B * Bᵀ).det := by
          refine mul_le_mul_of_nonneg_left ?_ (det_mul_transpose_self_nonneg A)
          rw [hsplit]
          exact det_mul_transpose_self_le_det_add B' (X * A)

theorem det_mul_transpose_self_le_mul (A : Matrix (Fin (p + q)) ι K) :
    (A * Aᵀ).det
      ≤ ((A.submatrix (Fin.castAdd q) id) * (A.submatrix (Fin.castAdd q) id)ᵀ).det *
          ((A.submatrix (Fin.natAdd p) id) * (A.submatrix (Fin.natAdd p) id)ᵀ).det := by
  have hfr : fromRows (A.submatrix (Fin.castAdd q) id) (A.submatrix (Fin.natAdd p) id)
      = A.submatrix finSumFinEquiv id := by
    ext (i | i) j <;> rfl
  have hre : (A.submatrix finSumFinEquiv id) * (A.submatrix finSumFinEquiv id)ᵀ
      = (A * Aᵀ).submatrix finSumFinEquiv finSumFinEquiv := by
    ext i j
    simp [Matrix.mul_apply]
  have h := det_mul_transpose_self_fromRows_le (A.submatrix (Fin.castAdd q) id)
    (A.submatrix (Fin.natAdd p) id)
  rwa [hfr, hre, Matrix.det_submatrix_equiv_self] at h

theorem det_mul_transpose_self_le_prod {m : ℕ} (A : Matrix (Fin m) ι K) :
    (A * Aᵀ).det ≤ ∏ i, A.row i ⬝ᵥ A.row i := by
  induction m with
  | zero => simp
  | succ m ih =>
      set A' : Matrix (Fin m) ι K := A.submatrix Fin.castSucc id with hA'
      set a : Matrix (Fin 1) ι K := A.submatrix (fun _ ↦ Fin.last m) id with ha
      have hfr : fromRows A' a = A.submatrix finSumFinEquiv id := by
        ext (i | i) j
        · rfl
        · have hi : i = 0 := Subsingleton.elim _ _
          subst hi
          rfl
      have hre : (A.submatrix finSumFinEquiv id) * (A.submatrix finSumFinEquiv id)ᵀ
          = (A * Aᵀ).submatrix finSumFinEquiv finSumFinEquiv := by
        ext i j
        simp [Matrix.mul_apply]
      have h1 : (a * aᵀ).det = A.row (Fin.last m) ⬝ᵥ A.row (Fin.last m) := by
        rw [Matrix.det_fin_one]
        rfl
      calc (A * Aᵀ).det = ((fromRows A' a) * (fromRows A' a)ᵀ).det := by
            rw [hfr, hre, Matrix.det_submatrix_equiv_self]
        _ ≤ (A' * A'ᵀ).det * (a * aᵀ).det := det_mul_transpose_self_fromRows_le A' a
        _ ≤ (∏ i : Fin m, A'.row i ⬝ᵥ A'.row i) * (a * aᵀ).det := by
            refine mul_le_mul_of_nonneg_right (ih A') ?_
            rw [h1]
            exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
        _ = ∏ i : Fin (m + 1), A.row i ⬝ᵥ A.row i := by
            rw [Fin.prod_univ_castSucc, h1]
            rfl

end Hadamard

section Square

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

theorem abs_det_le_prod_sum_abs (M : Matrix (Fin n) (Fin n) K) :
    |M.det| ≤ ∏ i, ∑ j, |M i j| := by
  have hrow : ∀ i : Fin n, M.row i ⬝ᵥ M.row i ≤ (∑ j, |M i j|) ^ 2 := fun i ↦ by
    have hsum : M.row i ⬝ᵥ M.row i = ∑ j, |M i j| ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [sq_abs, pow_two]; rfl
    rw [hsum]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ abs_nonneg _
  have hsq : |M.det| ^ 2 ≤ (∏ i, ∑ j, |M i j|) ^ 2 := by
    rw [sq_abs, ← Finset.prod_pow]
    calc M.det ^ 2 = (M * Mᵀ).det := by rw [Matrix.det_mul, Matrix.det_transpose, ← pow_two]
      _ ≤ ∏ i, M.row i ⬝ᵥ M.row i := det_mul_transpose_self_le_prod M
      _ ≤ ∏ i, (∑ j, |M i j|) ^ 2 :=
          Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)
            fun i _ ↦ hrow i
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (Finset.prod_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) hsq

end Square

section Complex

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m n : ℕ}

def reGram (B : Matrix (Fin m) ι ℂ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a a' ↦ ∑ j, ((B a j).re * (B a' j).re + (B a j).im * (B a' j).im)

def imGram (B : Matrix (Fin m) ι ℂ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a a' ↦ ∑ j, ((B a j).im * (B a' j).re - (B a j).re * (B a' j).im)

def realify (B : Matrix (Fin m) ι ℂ) : Matrix (Fin m ⊕ Fin m) (ι ⊕ₗ ι) ℝ :=
  Matrix.of fun i j ↦
    Sum.elim (fun a ↦ Sum.elim (fun b ↦ (B a b).re) (fun b ↦ (B a b).im) (ofLex j))
      (fun a ↦ Sum.elim (fun b ↦ -(B a b).im) (fun b ↦ (B a b).re) (ofLex j)) i

omit [LinearOrder ι] in

private theorem sum_lex_mul_STV36 (f g f' g' : ι → ℝ) :
    (∑ j : ι ⊕ₗ ι, Sum.elim f g (ofLex j) * Sum.elim f' g' (ofLex j))
      = (∑ b, f b * f' b) + ∑ b, g b * g' b := by
  rw [show (∑ j : ι ⊕ₗ ι, Sum.elim f g (ofLex j) * Sum.elim f' g' (ofLex j))
      = ∑ c : ι ⊕ ι, Sum.elim f g c * Sum.elim f' g' c from
    Fintype.sum_equiv (toLex (α := ι ⊕ ι)) _ _ fun c ↦ rfl, Fintype.sum_sum_type]
  simp

omit [LinearOrder ι] in

theorem realify_mul_transpose (B : Matrix (Fin m) ι ℂ) :
    realify B * (realify B)ᵀ =
      Matrix.fromBlocks (reGram B) (imGram B) (-(imGram B)) (reGram B) := by
  ext i k
  rw [Matrix.mul_apply]
  simp only [realify, Matrix.of_apply, Matrix.transpose_apply]
  cases i with
  | inl a => cases k with
    | inl a' =>
        simp only [Sum.elim_inl]
        rw [sum_lex_mul_STV36, Matrix.fromBlocks_apply₁₁]
        simp only [reGram, Matrix.of_apply]
        rw [← Finset.sum_add_distrib]
    | inr a' =>
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [sum_lex_mul_STV36, Matrix.fromBlocks_apply₁₂]
        simp only [imGram, Matrix.of_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
  | inr a => cases k with
    | inl a' =>
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [sum_lex_mul_STV36, Matrix.fromBlocks_apply₂₁]
        simp only [imGram, Matrix.neg_apply, Matrix.of_apply]
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    | inr a' =>
        simp only [Sum.elim_inr]
        rw [sum_lex_mul_STV36, Matrix.fromBlocks_apply₂₂]
        simp only [reGram, Matrix.of_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

omit [LinearOrder ι] in
private theorem mul_conj_eq_STV36 (z w : ℂ) :
    z * (starRingEnd ℂ) w
      = ((z.re * w.re + z.im * w.im : ℝ) : ℂ)
        + Complex.I * ((z.im * w.re - z.re * w.im : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [Complex.mul_re]
  · simp [Complex.mul_im]
    ring

omit [LinearOrder ι] in

theorem gram_eq_reGram_add (B : Matrix (Fin m) ι ℂ) :
    B * Bᴴ = (reGram B).map (↑) + Complex.I • (imGram B).map (↑) := by
  ext a a'
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul]
  simp only [reGram, imGram, Matrix.of_apply, Complex.ofReal_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ mul_conj_eq_STV36 _ _

omit [LinearOrder ι] in

theorem gram_transpose_eq_reGram_sub (B : Matrix (Fin m) ι ℂ) :
    (B * Bᴴ)ᵀ = (reGram B).map (↑) - Complex.I • (imGram B).map (↑) := by
  ext a a'
  rw [Matrix.transpose_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.map_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  simp only [reGram, imGram, Matrix.of_apply, Complex.ofReal_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show Bᴴ j a = (starRingEnd ℂ) (B a j) from rfl, mul_conj_eq_STV36]
  push_cast
  ring

theorem det_fromBlocks_neg_comm (X Y : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.fromBlocks X Y (-Y) X).det
      = (X - Complex.I • Y).det * (X + Complex.I • Y).det := by
  set L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks 1 (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) 0 1 with hLdef
  set R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks 1 (-(Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))) 0 1 with hRdef
  have hL : L.det = 1 := by rw [hLdef, Matrix.det_fromBlocks_zero₂₁]; simp
  have hR : R.det = 1 := by rw [hRdef, Matrix.det_fromBlocks_zero₂₁]; simp
  have hmul : L * Matrix.fromBlocks X Y (-Y) X * R
      = Matrix.fromBlocks (X - Complex.I • Y) 0 (-Y) (X + Complex.I • Y) := by
    rw [hLdef, hRdef, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1 <;> simp [smul_smul, Complex.I_mul_I] <;> module
  have h := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, hL, hR, one_mul, mul_one,
    Matrix.det_fromBlocks_zero₁₂] at h
  exact h

omit [LinearOrder ι] in
private theorem map_fromBlocks_cast_STV36 (P Q : Matrix (Fin m) (Fin m) ℝ) :
    (Matrix.fromBlocks P Q (-Q) P).map ((↑) : ℝ → ℂ)
      = Matrix.fromBlocks (P.map (↑)) (Q.map (↑)) (-(Q.map (↑))) (P.map (↑)) := by
  ext i j
  cases i <;> cases j <;> simp

omit [LinearOrder ι] in

theorem det_realify_mul_transpose (B : Matrix (Fin m) ι ℂ) :
    (((realify B * (realify B)ᵀ).det : ℝ) : ℂ) = (B * Bᴴ).det ^ 2 := by
  rw [show (((realify B * (realify B)ᵀ).det : ℝ) : ℂ)
      = ((realify B * (realify B)ᵀ).map ((↑) : ℝ → ℂ)).det from
    Complex.ofRealHom.map_det _, realify_mul_transpose, map_fromBlocks_cast_STV36,
    det_fromBlocks_neg_comm, ← gram_transpose_eq_reGram_sub, ← gram_eq_reGram_add,
    Matrix.det_transpose, sq]

omit [LinearOrder ι] in
private theorem norm_sq_eq_STV36 (z : ℂ) : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
  rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg z), Complex.normSq_apply]

omit [LinearOrder ι] in

theorem row_dotProduct_realify (B : Matrix (Fin m) ι ℂ) (i : Fin m ⊕ Fin m) :
    (realify B).row i ⬝ᵥ (realify B).row i = ∑ j, ‖B (Sum.elim id id i) j‖ ^ 2 := by
  cases i with
  | inl a =>
      change (∑ j : ι ⊕ₗ ι, _) = _
      simp only [realify, Matrix.row, Matrix.of_apply, Sum.elim_inl, id_eq]
      rw [sum_lex_mul_STV36, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (norm_sq_eq_STV36 _).symm
  | inr a =>
      change (∑ j : ι ⊕ₗ ι, _) = _
      simp only [realify, Matrix.row, Matrix.of_apply, Sum.elim_inr, id_eq]
      rw [sum_lex_mul_STV36, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_sq_eq_STV36]
      ring

theorem sum_sq_norm_plucker_row_le_prod (B : Matrix (Fin m) ι ℂ) :
    ∑ s : Set.powersetCard ι m, ‖plucker m B.row s‖ ^ 2 ≤ ∏ i, ∑ j, ‖B i j‖ ^ 2 := by
  set S : ℝ := ∑ s : Set.powersetCard ι m, ‖plucker m B.row s‖ ^ 2 with hS
  set T : ℝ := ∏ i, ∑ j, ‖B i j‖ ^ 2 with hT
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun s _ ↦ by positivity
  have hT0 : 0 ≤ T := Finset.prod_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  set D : Matrix (Fin (m + m)) (ι ⊕ₗ ι) ℝ :=
    (realify B).submatrix ⇑finSumFinEquiv.symm id with hD
  have hDD : D * Dᵀ = (realify B * (realify B)ᵀ).submatrix
      ⇑finSumFinEquiv.symm ⇑finSumFinEquiv.symm := by
    ext i k
    simp [hD, Matrix.mul_apply]
  have hdet : (D * Dᵀ).det = S ^ 2 := by
    have h := det_realify_mul_transpose B
    rw [Matrix.det_mul_conjTranspose_self_eq_sum_sq_norm] at h
    rw [hDD, Matrix.det_submatrix_equiv_self, hS]
    exact Complex.ofReal_inj.mp (by push_cast at h ⊢; exact h)
  have hprod : ∏ i, D.row i ⬝ᵥ D.row i = T ^ 2 := by
    rw [show (∏ i, D.row i ⬝ᵥ D.row i)
        = ∏ i : Fin m ⊕ Fin m, (realify B).row i ⬝ᵥ (realify B).row i from
      Fintype.prod_equiv finSumFinEquiv.symm _ _ fun i ↦ rfl, Fintype.prod_sum_type]
    simp only [row_dotProduct_realify, Sum.elim_inl, Sum.elim_inr, id_eq]
    rw [hT, sq]
  have hle : S ^ 2 ≤ T ^ 2 := by
    rw [← hdet, ← hprod]
    exact Matrix.det_mul_transpose_self_le_prod D
  nlinarith [hle, hS0, hT0]

end Complex

end Matrix

section Examples

open Matrix exteriorPower

example : ((Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ) *
      (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ)ᵀ).det
    ≤ ∏ i, (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row i ⬝ᵥ
        (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row i :=
  Matrix.det_mul_transpose_self_le_prod _

example : ((Matrix.of ![![1, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℚ) *
      (Matrix.of ![![1, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℚ)ᵀ).det = 1 ∧
    ((Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ) *
      (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ)ᵀ).det ≠
    ∏ i, (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row i ⬝ᵥ
        (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row i := by
  constructor
  · rw [Matrix.det_fin_two]
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [Matrix.det_fin_two]
    norm_num [Matrix.mul_apply, dotProduct, Fin.sum_univ_succ, Fin.prod_univ_succ]

example {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] {p q m : ℕ} (A : Matrix (Fin p) ι K) (B : Matrix (Fin q) ι K)
    (C : Matrix (Fin m) ι K) :
    ((Matrix.fromRows A B) * (Matrix.fromRows A B)ᵀ).det ≤ (A * Aᵀ).det * (B * Bᵀ).det ∧
      (C * Cᵀ).det ≤ ∏ i, C.row i ⬝ᵥ C.row i :=
  ⟨Matrix.det_mul_transpose_self_fromRows_le A B, Matrix.det_mul_transpose_self_le_prod C⟩

end Examples

end

end SubspaceVendoredSource36
