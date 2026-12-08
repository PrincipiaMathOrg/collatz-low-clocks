/-
Copyright (c) 2026 Ralf Stephan. All rights reserved. Original author: Ralf Stephan.
Apache 2.0; full license retained in RationalSubspaceLibrary01.
https://github.com/rwst/Subspace-Theorems, commit 2fc7bea12d398fbc8ea758ecb8516efe8e3ef33d.
Ported proof dependency for the exact Principia rational Subspace Theorem input.
Unused declarations are omitted based on the final theorem's kernel dependencies.
All retained statements and mathematical proof bodies remain the upstream ones.
-/
module
public import Collatz.Community.Ledger.RationalSubspaceCore03

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

/- Upstream proof source: DiophantineApproximation.ApproximationDomain; private names suffixed STV87. -/
section SubspaceVendoredSource87

@[expose] public section

open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix Filter
  Topology
open scoped Pointwise

namespace LinearMap

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

theorem toMatrix'_pi_apply [DecidableEq ι] (l : ι → Dual K (ι → K)) (i j : ι) :
    LinearMap.toMatrix' (LinearMap.pi l) i j = l i (Pi.single j 1) := by
  simp [LinearMap.toMatrix'_apply]

omit [Fintype ι] in

theorem det_pi_ne_zero [Finite ι] {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l) :
    LinearMap.det (LinearMap.pi l) ≠ 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set ψ : Dual K (ι → K) →ₗ[K] (ι → K) :=
    LinearMap.pi fun j ↦ Module.Dual.eval K (ι → K) (Pi.single j 1) with hψ
  have hψinj : LinearMap.ker ψ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro ℓ hℓ
    refine LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring ?_
    have := congrFun hℓ j
    simpa [hψ] using this
  have hrows : LinearIndependent K fun i ↦ (LinearMap.toMatrix' (LinearMap.pi l)) i := by
    have : (fun i ↦ (LinearMap.toMatrix' (LinearMap.pi l)) i) = ψ ∘ l := by
      funext i; funext j; simp [hψ]
    rw [this]
    exact hl.map' ψ hψinj
  rw [← LinearMap.det_toMatrix']
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hrows)
    |>.ne_zero

end LinearMap

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

def approxDomain (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : Set (ι → K) :=
  {x | (∀ (v : InfinitePlace K) (i : ι), v (L v.1 i x) ≤ Q ^ c v.1 i) ∧
    (∀ v ∈ Sfin, ∀ i : ι, v (L v.1 i x) ≤ Q ^ c v.1 i) ∧
    ∀ v : FinitePlace K, v ∉ Sfin → ∀ j : ι, v (x j) ≤ 1}

def approxModule (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : Submodule (𝓞 K) (ι → K) where
  carrier := {x | (∀ v ∈ Sfin, ∀ i : ι, v (L v.1 i x) ≤ |Q| ^ c v.1 i) ∧
    ∀ v : FinitePlace K, v ∉ Sfin → ∀ j : ι, v (x j) ≤ 1}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨fun v hv i ↦ ?_, fun v hv j ↦ ?_⟩
    · rw [map_add]
      exact (v.add_le _ _).trans (max_le (hx v hv i) (hy v hv i))
    · exact (v.add_le _ _).trans (max_le (hx' v hv j) (hy' v hv j))
  zero_mem' := by
    refine ⟨fun v _ i ↦ ?_, fun v _ j ↦ ?_⟩
    · rw [map_zero, map_zero]; exact Real.rpow_nonneg (abs_nonneg Q) _
    · simp
  smul_mem' := by
    rintro a x ⟨hx, hx'⟩
    have ha : ∀ v : FinitePlace K, v (a : K) ≤ 1 := fun v ↦ FinitePlace.apply_le_one v a
    refine ⟨fun v hv i ↦ ?_, fun v hv j ↦ ?_⟩
    · rw [LinearMap.map_smul_of_tower, Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left (apply_nonneg _ _) (ha v)).trans (hx v hv i)
    · rw [Pi.smul_apply, Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left (apply_nonneg _ _) (ha v)).trans (hx' v hv j)

variable [Fintype ι]

def approxBody (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ)
    (Q : ℝ) : Set (ι → mixedSpace K) :=
  {z | ∀ (w : InfinitePlace K) (i : ι),
    normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j) ≤ Q ^ c w.1 i}

noncomputable def approxLattice (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) :
    Submodule ℤ (ι → mixedSpace K) :=
  (approxModule Sfin L c Q).mixedImage

noncomputable def approxWeight (Sfin : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → ι → ℝ) :
    ℝ :=
  ∑ v : InfinitePlace K, v.mult * ∑ i, c v.1 i + ∑ v ∈ Sfin, ∑ i, c v.1 i

theorem approxDomain_eq (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 ≤ Q) :
    approxDomain Sfin L c Q =
      {x | x ∈ approxModule Sfin L c Q ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ approxBody L c Q} := by
  have hform : ∀ (w : InfinitePlace K) (i : ι) (x : ι → K),
      normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * mixedEmbedding K (x j))
        = w (L w.1 i x) := by
    intro w i x
    rw [← normAtPlace_apply w]
    congr 1
    simp_rw [← map_mul, ← map_sum]
    congr 1
    conv_rhs => rw [← (Pi.basisFun K ι).sum_repr x]
    simp [map_sum, mul_comm]
  ext x
  simp only [approxDomain, Set.mem_ofPred_eq, approxBody, approxModule, Submodule.mem_mk,
    AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, hform, abs_of_nonneg hQ]
  tauto

omit [NumberField K] in
private theorem sum_mixedEmbedding_mul_eq_STV87 [DecidableEq ι] (l : Dual K (ι → K))
    (z : ι → mixedSpace K) (i : ι)
    (L' : ι → Dual K (ι → K)) (hl : L' i = l) :
    ∑ j, mixedEmbedding K (l (Pi.basisFun K ι j)) * z j
      = (((LinearMap.toMatrix' (LinearMap.pi L')).map (mixedEmbedding K)) *ᵥ z) i := by
  simp [Matrix.mulVec, dotProduct, hl, Pi.basisFun_apply]

omit [NumberField K] in

theorem convex_approxBody (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : Convex ℝ (approxBody L c Q) := by
  intro x hx y hy a b ha hb hab w i
  have hxy : ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * (a • x + b • y) j
      = a • ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * x j
        + b • ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * y j := by
    simp only [Pi.add_apply, Pi.smul_apply, mul_add, mul_smul_comm, Finset.smul_sum,
      Finset.sum_add_distrib]
  rw [hxy]
  refine (normAtPlace_add_le _ _ _).trans ?_
  rw [normAtPlace_smul, normAtPlace_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h1 : normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * x j) ≤
      Q ^ c w.1 i :=
    hx w i
  have h2 : normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * y j) ≤
      Q ^ c w.1 i :=
    hy w i
  have := mul_le_mul_of_nonneg_left h1 ha
  have := mul_le_mul_of_nonneg_left h2 hb
  have : a * Q ^ c w.1 i + b * Q ^ c w.1 i = Q ^ c w.1 i := by rw [← add_mul, hab, one_mul]
  linarith

omit [NumberField K] in

theorem neg_mem_approxBody {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {c : AbsoluteValue K ℝ → ι → ℝ} {Q : ℝ} {z : ι → mixedSpace K} (hz : z ∈ approxBody L c Q) :
    -z ∈ approxBody L c Q := by
  intro w i
  simpa [Finset.sum_neg_distrib, normAtPlace_neg] using hz w i

omit [NumberField K] in

theorem isClosed_approxBody (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : IsClosed (approxBody L c Q) := by
  have : approxBody L c Q = ⋂ (w : InfinitePlace K) (i : ι),
      {z | normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j) ≤
        Q ^ c w.1 i} := by
    ext z; simp [approxBody]
  rw [this]
  refine isClosed_iInter fun w ↦ isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
  exact (continuous_normAtPlace w).comp (continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (continuous_apply j))

theorem approxBody_mem_nhds_zero (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : 0 < Q) : approxBody L c Q ∈ nhds 0 := by
  have h : ∀ (w : InfinitePlace K) (i : ι), ∀ᶠ z in nhds (0 : ι → mixedSpace K),
      normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j) < Q ^ c w.1 i := by
    intro w i
    have hcont : Continuous fun z : ι → mixedSpace K ↦
        normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j) :=
      (continuous_normAtPlace w).comp (continuous_finsetSum _ fun j _ ↦
        continuous_const.mul (continuous_apply j))
    refine hcont.continuousAt.eventually (gt_mem_nhds ?_)
    simpa using Real.rpow_pos_of_pos hQ _
  filter_upwards [Filter.eventually_all.2 fun w ↦ Filter.eventually_all.2 (h w)] with z hz
  exact fun w i ↦ (hz w i).le

omit [NumberField K] in

theorem mul_mem_approxBody {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {c : AbsoluteValue K ℝ → ι → ℝ} {Q : ℝ} {z : ι → mixedSpace K} (hz : z ∈ approxBody L c Q)
    {a : mixedSpace K} (ha : ∀ w, normAtPlace w a ≤ 1) :
    (fun j ↦ a * z j) ∈ approxBody L c Q := by
  intro w i
  have : ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * (a * z j)
      = a * ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [this, map_mul]
  exact (mul_le_of_le_one_left (normAtPlace_nonneg _ _) (ha w)).trans (hz w i)

omit [NumberField K] in

theorem mem_smul_approxBody_iff {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {c : AbsoluteValue K ℝ → ι → ℝ} {Q t : ℝ} (ht : 0 < t) {z : ι → mixedSpace K} :
    z ∈ t • approxBody L c Q ↔ ∀ (w : InfinitePlace K) (i : ι),
      normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j) ≤
        t * Q ^ c w.1 i := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  refine forall_congr' fun w ↦ forall_congr' fun i ↦ ?_
  have : ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * (t⁻¹ • z) j
      = t⁻¹ • ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j := by
    simp only [Pi.smul_apply, mul_smul_comm, Finset.smul_sum]
  rw [this, normAtPlace_smul, abs_of_pos (inv_pos.2 ht), inv_mul_le_iff₀ ht]

omit [NumberField K] in

theorem normAtPlace_sum_mixedEmbedding (l : Dual K (ι → K)) (w : InfinitePlace K) (x : ι → K) :
    normAtPlace w (∑ j, mixedEmbedding K (l (Pi.basisFun K ι j)) * mixedEmbedding K (x j)) =
      w (l x) := by
  rw [← normAtPlace_apply w]
  congr 1
  simp_rw [← map_mul, ← map_sum]
  congr 1
  conv_rhs => rw [← (Pi.basisFun K ι).sum_repr x]
  simp [map_sum, mul_comm]

open scoped Classical in

theorem isBounded_approxBody {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hL : ∀ w : InfinitePlace K, LinearIndependent K (L w.1)) (c : AbsoluteValue K ℝ → ι → ℝ)
    (Q : ℝ) : Bornology.IsBounded (approxBody L c Q) := by
  set M : InfinitePlace K → Matrix ι ι K :=
    fun w ↦ LinearMap.toMatrix' (LinearMap.pi (L w.1)) with hM
  have hdet : ∀ w, (M w).det ≠ 0 := fun w ↦ by
    rw [hM, LinearMap.det_toMatrix']; exact LinearMap.det_pi_ne_zero (hL w)
  set R : ℝ := ∑ w : InfinitePlace K, ∑ j : ι, ∑ i : ι, w ((M w)⁻¹ j i) * |Q ^ c w.1 i| with hR
  have hloc : ∀ z ∈ approxBody L c Q, ∀ (w : InfinitePlace K) (j : ι),
      normAtPlace w (z j) ≤ ∑ i : ι, w ((M w)⁻¹ j i) * |Q ^ c w.1 i| := by
    intro z hz w j
    have hinv : (M w)⁻¹ * M w = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hdet w))
    have hz' : z = (((M w)⁻¹).map (mixedEmbedding K)) *ᵥ (((M w).map (mixedEmbedding K)) *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hinv, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.one_mulVec]
    rw [hz']
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    refine (Finset.le_sum_of_subadditive (normAtPlace w) (map_zero _).le (normAtPlace_add_le w)
      _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [map_mul, normAtPlace_apply]
    refine mul_le_mul_of_nonneg_left ?_ (apply_nonneg _ _)
    have := hz w i
    rw [sum_mixedEmbedding_mul_eq_STV87 _ z i (L w.1) rfl] at this
    exact this.trans (le_abs_self _)
  have hR0 : ∀ (w : InfinitePlace K) (j : ι), 0 ≤ ∑ i : ι, w ((M w)⁻¹ j i) * |Q ^ c w.1 i| :=
    fun w j ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (apply_nonneg _ _) (abs_nonneg _)
  have hle : ∀ (w : InfinitePlace K) (j : ι), ∑ i : ι, w ((M w)⁻¹ j i) * |Q ^ c w.1 i| ≤ R := by
    intro w j
    rw [hR]
    refine (Finset.single_le_sum (f := fun j ↦ ∑ i : ι, w ((M w)⁻¹ j i) * |Q ^ c w.1 i|)
      (fun j _ ↦ hR0 w j) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun w : InfinitePlace K ↦
      ∑ j, ∑ i : ι, w ((M w)⁻¹ j i) * |Q ^ c w.1 i|)
      (fun w _ ↦ Finset.sum_nonneg fun j _ ↦ hR0 w j) (Finset.mem_univ w)
  have hRnn : 0 ≤ R := Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun j _ ↦ hR0 w j
  refine (Metric.isBounded_closedBall (x := (0 : ι → mixedSpace K)) (r := R)).subset
    fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hRnn]
  intro j
  classical
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.sup'_le _ _ fun w _ ↦ (hloc z hz w j).trans (hle w j)

omit [Fintype ι] in

theorem fg_approxModule [Finite ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (hL : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : (approxModule Sfin L c Q).FG := by
  have : Fintype ι := Fintype.ofFinite ι
  classical
  set M : FinitePlace K → Matrix ι ι K :=
    fun v ↦ LinearMap.toMatrix' (LinearMap.pi (L v.1)) with hM
  set R : FinitePlace K → ℝ := fun v ↦ ∑ j, ∑ i, v ((M v)⁻¹ j i) * |Q| ^ c v.1 i with hR
  have hR0 : ∀ v : FinitePlace K, ∀ j, 0 ≤ ∑ i, v ((M v)⁻¹ j i) * |Q| ^ c v.1 i := fun v j ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (apply_nonneg _ _) (Real.rpow_nonneg (abs_nonneg Q) _)
  have hbound : ∀ x ∈ approxModule Sfin L c Q, ∀ v ∈ Sfin, ∀ j, v (x j) ≤ R v := by
    intro x hx v hv j
    have hdet : (M v).det ≠ 0 := by
      rw [hM, LinearMap.det_toMatrix']; exact LinearMap.det_pi_ne_zero (hL v hv)
    have hinv : (M v)⁻¹ * M v = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)
    set y := M v *ᵥ x with hy
    have hx' : x = (M v)⁻¹ *ᵥ y := by rw [hy, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    have hyi : ∀ i, y i = L v.1 i x := fun i ↦ by
      rw [hy, hM, LinearMap.toMatrix'_mulVec]; rfl
    have hxj : x j = ∑ i, (M v)⁻¹ j i * y i := by
      conv_lhs => rw [hx']
      rfl
    rw [hxj]
    refine (AbsoluteValue.sum_le _ _ _).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun j ↦ ∑ i, v ((M v)⁻¹ j i) * |Q| ^ c v.1 i)
      (fun j _ ↦ hR0 v j) (Finset.mem_univ j))
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [map_mul, hyi i]
    exact mul_le_mul_of_nonneg_left (hx.1 v hv i) (apply_nonneg _ _)
  have hRnn : ∀ v, 0 ≤ R v := fun v ↦ Finset.sum_nonneg fun j _ ↦ hR0 v j
  obtain ⟨d, hd0, hd⟩ := FinitePlace.exists_ne_zero_forall_apply_le Sfin
    (ε := fun v ↦ (1 + R v)⁻¹) fun v _ ↦ inv_pos.2 (by linarith [hRnn v])
  have hdK : (d : K) ≠ 0 := by exact_mod_cast hd0
  have hle : approxModule Sfin L c Q ≤
      Submodule.span (𝓞 K) (Set.range fun j ↦ (d : K)⁻¹ • Pi.basisFun K ι j) := by
    intro x hx
    have hint : ∀ j, ∃ z : 𝓞 K, (z : K) = d * x j := fun j ↦
      FinitePlace.exists_eq_of_forall_apply_le_one fun v ↦ by
        rw [map_mul]
        by_cases hv : v ∈ Sfin
        · calc v (d : K) * v (x j) ≤ (1 + R v)⁻¹ * R v :=
                mul_le_mul (hd v hv) (hbound x hx v hv j) (apply_nonneg _ _)
                  (inv_nonneg.2 (by linarith [hRnn v]))
            _ ≤ 1 := by
                rw [inv_mul_le_iff₀ (by linarith [hRnn v])]; linarith
        · exact (mul_le_mul (FinitePlace.apply_le_one v d) (hx.2 v hv j) (apply_nonneg _ _)
            zero_le_one).trans_eq (one_mul 1)
    choose z hz using hint
    have hsum : x = ∑ j, z j • ((d : K)⁻¹ • Pi.basisFun K ι j) := by
      funext k
      classical
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · rw [Pi.smul_apply, Pi.smul_apply, Pi.basisFun_apply, Pi.single_eq_same, smul_eq_mul,
          mul_one, Algebra.smul_def]
        change x k = (z k : K) * (d : K)⁻¹
        rw [hz k]
        field_simp
      · intro j _ hj
        rw [Pi.smul_apply, Pi.smul_apply, Pi.basisFun_apply, Pi.single_eq_of_ne (Ne.symm hj),
          smul_zero, smul_zero]
      · simp
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have : IsNoetherian (𝓞 K)
      (Submodule.span (𝓞 K) (Set.range fun j ↦ (d : K)⁻¹ • Pi.basisFun K ι j)) :=
    isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span (Set.finite_range _))
  exact Submodule.FG.of_le_of_isNoetherian hle

omit [Fintype ι] in

theorem span_approxModule [Finite ι] (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : Q ≠ 0) : Submodule.span K (approxModule Sfin L c Q : Set (ι → K)) = ⊤ := by
  have : Fintype ι := Fintype.ofFinite ι
  set S : FinitePlace K → ℝ :=
    fun v ↦ ∑ i, ∑ j, v (L v.1 i (Pi.basisFun K ι j)) / |Q| ^ c v.1 i with hS
  have hQc : ∀ (v : FinitePlace K) i, 0 < |Q| ^ c v.1 i := fun v i ↦
    Real.rpow_pos_of_pos (abs_pos.2 hQ) _
  have hS0 : ∀ v : FinitePlace K, ∀ i, 0 ≤ ∑ j, v (L v.1 i (Pi.basisFun K ι j)) / |Q| ^ c v.1 i :=
    fun v i ↦ Finset.sum_nonneg fun j _ ↦ div_nonneg (apply_nonneg _ _) (hQc v i).le
  have hSnn : ∀ v, 0 ≤ S v := fun v ↦ Finset.sum_nonneg fun i _ ↦ hS0 v i
  obtain ⟨d, hd0, hd⟩ := FinitePlace.exists_ne_zero_forall_apply_le Sfin
    (ε := fun v ↦ (1 + S v)⁻¹) fun v _ ↦ inv_pos.2 (by linarith [hSnn v])
  have hdK : (d : K) ≠ 0 := by exact_mod_cast hd0
  have hmem : ∀ j, (d : K) • Pi.basisFun K ι j ∈ approxModule Sfin L c Q := by
    intro j
    refine ⟨fun v hv i ↦ ?_, fun v hv k ↦ ?_⟩
    · rw [map_smul, smul_eq_mul, map_mul]
      have h1 : v (L v.1 i (Pi.basisFun K ι j)) / |Q| ^ c v.1 i ≤ S v :=
        (Finset.single_le_sum (f := fun j ↦ v (L v.1 i (Pi.basisFun K ι j)) / |Q| ^ c v.1 i)
          (fun j _ ↦ div_nonneg (apply_nonneg _ _) (hQc v i).le) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i ↦ ∑ j, v (L v.1 i (Pi.basisFun K ι j)) / |Q| ^ c v.1 i)
            (fun i _ ↦ hS0 v i) (Finset.mem_univ i))
      rw [div_le_iff₀ (hQc v i)] at h1
      calc v (d : K) * v (L v.1 i (Pi.basisFun K ι j))
          ≤ (1 + S v)⁻¹ * v (L v.1 i (Pi.basisFun K ι j)) :=
            mul_le_mul_of_nonneg_right (hd v hv) (apply_nonneg _ _)
        _ ≤ |Q| ^ c v.1 i := by
            rw [inv_mul_le_iff₀ (by linarith [hSnn v])]
            nlinarith [hQc v i]
    · rw [Pi.smul_apply, smul_eq_mul, map_mul]
      refine (mul_le_mul (FinitePlace.apply_le_one v d) ?_ (apply_nonneg _ _)
        zero_le_one).trans_eq (one_mul 1)
      classical
      rw [Pi.basisFun_apply, Pi.single_apply]
      split_ifs <;> simp
  rw [eq_top_iff, ← (Pi.basisFun K ι).span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have : Pi.basisFun K ι j = (d : K)⁻¹ • ((d : K) • Pi.basisFun K ι j) := by
    rw [inv_smul_smul₀ hdK]
  rw [SetLike.mem_coe, this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hmem j))

open scoped Classical in

private noncomputable def approxDetBound_STV87 (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ)
    (v : FinitePlace K) : ℝ :=
  if v ∈ Sfin then (v (LinearMap.det (LinearMap.pi (L v.1))))⁻¹ * ∏ i, v.floorValue (Q ^ c v.1 i)
  else 1

omit [NumberField K] in
private theorem toMatrix'_mul_transpose_STV87 [DecidableEq ι] (l : ι → Dual K (ι → K))
    (x : ι → ι → K) :
    LinearMap.toMatrix' (LinearMap.pi l) * (Matrix.of x)ᵀ = Matrix.of fun i k ↦ l i (x k) := by
  ext i k
  have := congrFun (LinearMap.toMatrix'_mulVec (LinearMap.pi l) (x k)) i
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this

private theorem apply_det_le_approxDetBound_STV87 [DecidableEq ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (hL : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : 0 < Q) (v : FinitePlace K)
    (x : ι → ι → K) (hx : ∀ k, x k ∈ approxModule Sfin L c Q) :
    v (Matrix.of x).det ≤ approxDetBound_STV87 Sfin L c Q v := by
  classical
  unfold approxDetBound_STV87
  split_ifs with hv
  · set M := LinearMap.toMatrix' (LinearMap.pi (L v.1)) with hM
    have hdetM : M.det = LinearMap.det (LinearMap.pi (L v.1)) := LinearMap.det_toMatrix' _
    have hne : M.det ≠ 0 := hdetM ▸ LinearMap.det_pi_ne_zero (hL v hv)
    have hbound : v (M * (Matrix.of x)ᵀ).det ≤ ∏ i, v.floorValue (Q ^ c v.1 i) := by
      rw [hM, toMatrix'_mul_transpose_STV87]
      refine FinitePlace.apply_det_le_prod v _ (fun i ↦ (v.floorValue_pos _).le) fun i k ↦ ?_
      rw [Matrix.of_apply]
      exact v.apply_le_floorValue (((hx k).1 v hv i).trans_eq (by rw [abs_of_pos hQ]))
    rw [Matrix.det_mul, Matrix.det_transpose, map_mul] at hbound
    have hpos : 0 < v M.det := (FinitePlace.pos_iff).2 hne
    rw [← hdetM, inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
    exact hbound
  · refine (FinitePlace.apply_det_le_prod v _ (fun _ ↦ zero_le_one) fun k j ↦ ?_).trans_eq (by simp)
    exact (hx k).2 v hv j

omit [Fintype ι] in

private theorem exists_smul_mem_approxModule_STV87 [Finite ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) (v : FinitePlace K) (u : ι → ι → K)
    (hv : v ∈ Sfin → ∀ i k, v (L v.1 i (u k)) ≤ Q ^ c v.1 i)
    (hv' : v ∉ Sfin → ∀ k j, v (u k j) ≤ 1) :
    ∃ s : 𝓞 K, v (s : K) = 1 ∧ ∀ k, (s : K) • u k ∈ approxModule Sfin L c Q := by
  have : Fintype ι := Fintype.ofFinite ι
  classical
  have hQc : ∀ (w : FinitePlace K) i, 0 < Q ^ c w.1 i := fun w i ↦ Real.rpow_pos_of_pos hQ _
  set S : FinitePlace K → ℝ := fun w ↦ ∑ i, ∑ k, w (L w.1 i (u k)) / Q ^ c w.1 i +
    ∑ k, ∑ j, w (u k j) with hS
  have hS0 : ∀ w, 0 ≤ S w := fun w ↦ add_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ div_nonneg (apply_nonneg _ _)
      (hQc w i).le)
    (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ apply_nonneg _ _)
  have hSL : ∀ w i k, w (L w.1 i (u k)) ≤ (1 + S w) * Q ^ c w.1 i := by
    intro w i k
    have h1 : w (L w.1 i (u k)) / Q ^ c w.1 i ≤ S w := by
      refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦
        Finset.sum_nonneg fun j _ ↦ apply_nonneg _ _))
      refine (Finset.single_le_sum (f := fun k ↦ w (L w.1 i (u k)) / Q ^ c w.1 i)
        (fun k _ ↦ div_nonneg (apply_nonneg _ _) (hQc w i).le) (Finset.mem_univ k)).trans ?_
      exact Finset.single_le_sum (f := fun i ↦ ∑ k, w (L w.1 i (u k)) / Q ^ c w.1 i)
        (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ div_nonneg (apply_nonneg _ _) (hQc w i).le)
        (Finset.mem_univ i)
    rw [div_le_iff₀ (hQc w i)] at h1
    nlinarith [hQc w i]
  have hSu : ∀ w k j, w (u k j) ≤ 1 + S w := by
    intro w k j
    have : w (u k j) ≤ ∑ k, ∑ j, w (u k j) :=
      (Finset.single_le_sum (f := fun j ↦ w (u k j)) (fun j _ ↦ apply_nonneg _ _)
        (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun k ↦ ∑ j, w (u k j))
          (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ apply_nonneg _ _) (Finset.mem_univ k))
    have : ∑ i, ∑ k, w (L w.1 i (u k)) / Q ^ c w.1 i ≥ 0 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ div_nonneg (apply_nonneg _ _)
        (hQc w i).le
    simp only [hS]
    linarith

  have hbad : {w : FinitePlace K | ∃ k j, u k j ≠ 0 ∧ w (u k j) ≠ 1}.Finite := by
    refine (Set.finite_iUnion (ι := {p : ι × ι // u p.1 p.2 ≠ 0})
      fun p ↦ FinitePlace.hasFiniteMulSupport p.2).subset ?_
    rintro w ⟨k, j, hkj, hw⟩
    exact Set.mem_iUnion.2 ⟨⟨(k, j), hkj⟩, hw⟩
  set T : Finset (FinitePlace K) := (Sfin ∪ hbad.toFinset).erase v with hT
  obtain ⟨s, hs1, hsT⟩ := FinitePlace.exists_apply_eq_one_forall_apply_le v T
    (Finset.notMem_erase v _) (ε := fun w ↦ (1 + S w)⁻¹)
    fun w _ ↦ inv_pos.2 (by linarith [hS0 w])
  refine ⟨s, hs1, fun k ↦ ⟨fun w hw i ↦ ?_, fun w hw j ↦ ?_⟩⟩
  · rw [abs_of_pos hQ, map_smul, smul_eq_mul, map_mul]
    by_cases hwv : w = v
    · subst hwv
      rw [hs1, one_mul]
      exact hv hw i k
    · have hwT : w ∈ T := by
        rw [hT, Finset.mem_erase]
        exact ⟨hwv, Finset.mem_union_left _ hw⟩
      calc w (s : K) * w (L w.1 i (u k)) ≤ (1 + S w)⁻¹ * ((1 + S w) * Q ^ c w.1 i) :=
            mul_le_mul (hsT w hwT) (hSL w i k) (apply_nonneg _ _)
              (inv_nonneg.2 (by linarith [hS0 w]))
        _ = Q ^ c w.1 i := by
            rw [← mul_assoc, inv_mul_cancel₀ (by linarith [hS0 w]), one_mul]
  · rw [Pi.smul_apply, smul_eq_mul, map_mul]
    by_cases hwv : w = v
    · subst hwv
      rw [hs1, one_mul]
      exact hv' hw k j
    by_cases hwT : w ∈ T
    · calc w (s : K) * w (u k j) ≤ (1 + S w)⁻¹ * (1 + S w) :=
            mul_le_mul (hsT w hwT) (hSu w k j) (apply_nonneg _ _)
              (inv_nonneg.2 (by linarith [hS0 w]))
        _ = 1 := inv_mul_cancel₀ (by linarith [hS0 w])
    · have hgood : w (u k j) ≤ 1 := by
        by_contra hcon
        push Not at hcon
        apply hwT
        rw [hT, Finset.mem_erase]
        refine ⟨hwv, Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 ⟨k, j, ?_, hcon.ne'⟩)⟩
        rintro h
        rw [h, map_zero] at hcon
        linarith
      exact (mul_le_mul (FinitePlace.apply_le_one w s) hgood (apply_nonneg _ _)
        zero_le_one).trans_eq (one_mul 1)

private theorem exists_det_eq_approxDetBound_STV87 [DecidableEq ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (hL : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : 0 < Q) (v : FinitePlace K) :
    ∃ x : ι → ι → K, (∀ k, x k ∈ approxModule Sfin L c Q) ∧
      v (Matrix.of x).det = approxDetBound_STV87 Sfin L c Q v := by
  classical
  unfold approxDetBound_STV87
  split_ifs with hv
  · set M := LinearMap.toMatrix' (LinearMap.pi (L v.1)) with hM
    have hdetM : M.det = LinearMap.det (LinearMap.pi (L v.1)) := LinearMap.det_toMatrix' _
    have hne : M.det ≠ 0 := hdetM ▸ LinearMap.det_pi_ne_zero (hL v hv)
    choose π hπ using fun i ↦ v.exists_apply_eq_floorValue (Q ^ c v.1 i)
    set u : ι → ι → K := fun k ↦ M⁻¹ *ᵥ Pi.single k (π k) with hu
    have hMu : ∀ k, M *ᵥ u k = Pi.single k (π k) := fun k ↦ by
      rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hne),
        Matrix.one_mulVec]
    have hLu : ∀ i k, L v.1 i (u k) = (Pi.single k (π k) : ι → K) i := fun i k ↦ by
      rw [← hMu k, hM, LinearMap.toMatrix'_mulVec]
      rfl
    have hdiag : M * (Matrix.of u)ᵀ = Matrix.diagonal π := by
      rw [hM, toMatrix'_mul_transpose_STV87]
      ext i k
      rw [Matrix.of_apply, hLu, Matrix.diagonal_apply, Pi.single_apply]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    obtain ⟨s, hs1, hsmem⟩ := exists_smul_mem_approxModule_STV87 (Sfin := Sfin) (L := L) c hQ v u
      (fun _ i k ↦ by
        rw [hLu, Pi.single_apply]
        split_ifs with hik
        · subst hik
          rw [hπ]
          exact v.floorValue_le (Real.rpow_pos_of_pos hQ _)
        · rw [map_zero]
          exact (Real.rpow_pos_of_pos hQ _).le)
      fun h ↦ (h hv).elim
    refine ⟨fun k ↦ (s : K) • u k, hsmem, ?_⟩
    have hsU : Matrix.of (fun k ↦ (s : K) • u k) = (s : K) • Matrix.of u := by
      ext k j
      simp [Algebra.smul_def]
    have hU : M.det * (Matrix.of u).det = ∏ i, π i := by
      rw [← Matrix.det_transpose (Matrix.of u), ← Matrix.det_mul, hdiag, Matrix.det_diagonal]
    have hvU := congrArg v hU
    rw [map_mul, map_prod] at hvU
    simp_rw [hπ] at hvU
    have hpos : 0 < v M.det := (FinitePlace.pos_iff).2 hne
    rw [hsU, Matrix.det_smul, map_mul, map_pow, hs1, one_pow, one_mul, ← hdetM,
      eq_inv_mul_iff_mul_eq₀ hpos.ne']
    exact hvU
  · obtain ⟨s, hs1, hsmem⟩ := exists_smul_mem_approxModule_STV87 (Sfin := Sfin) (L := L) c hQ v
      (fun k ↦ Pi.single k 1) (fun h ↦ (hv h).elim)
      (fun _ k j ↦ by
        rw [Pi.single_apply]
        split_ifs <;> simp)
    refine ⟨fun k ↦ (s : K) • Pi.single k 1, hsmem, ?_⟩
    have hsU : Matrix.of (fun k ↦ (s : K) • (Pi.single k 1 : ι → K)) = (s : K) • 1 := by
      ext k j
      simp [Matrix.one_apply, Pi.single_apply, eq_comm, Algebra.smul_def]
    rw [hsU, Matrix.det_smul, Matrix.det_one, mul_one, map_pow, hs1, one_pow]

omit [Fintype ι] in

theorem discreteTopology_approxLattice [Finite ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (hL : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : Q ≠ 0) :
    DiscreteTopology (approxLattice Sfin L c Q) :=
  (approxModule Sfin L c Q).discreteTopology_mixedImage (fg_approxModule hL c Q)
    (span_approxModule Sfin L c hQ)

open scoped Classical in

theorem isZLattice_approxLattice {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (hL : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : Q ≠ 0)
    [DiscreteTopology (approxLattice Sfin L c Q)] : IsZLattice ℝ (approxLattice Sfin L c Q) := by
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage :=
    ‹DiscreteTopology (approxLattice Sfin L c Q)›
  exact (approxModule Sfin L c Q).isZLattice_mixedImage (fg_approxModule hL c Q)
    (span_approxModule Sfin L c hQ)

open scoped Classical in

theorem covolume_approxLattice {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (hL : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : 0 < Q) :
    ZLattice.covolume (approxLattice Sfin L c Q) =
      (∏ v ∈ Sfin, v (LinearMap.det (LinearMap.pi (L v.1))) *
        ∏ i, (v.floorValue (Q ^ c v.1 i))⁻¹) *
      ZLattice.covolume (mixedEmbedding.integerLattice K) ^ Fintype.card ι := by
  rw [approxLattice, Submodule.covolume_mixedImage _ (fg_approxModule hL c Q)
    (span_approxModule Sfin L c hQ.ne') (B := approxDetBound_STV87 Sfin L c Q)
    (apply_det_le_approxDetBound_STV87 hL c hQ) (exists_det_eq_approxDetBound_STV87 hL c hQ)]
  congr 1
  rw [finprod_eq_prod_of_mulSupport_subset (s := Sfin)]
  · rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    simp only [approxDetBound_STV87, hv, ↓reduceIte]
    rw [mul_inv, inv_inv, Finset.prod_inv_distrib]
  · intro v hv
    by_contra hvS
    exact hv (by simp only [approxDetBound_STV87, Finset.mem_coe.not.1 hvS, ↓reduceIte])

end NumberField

end

end SubspaceVendoredSource87

/- Upstream proof source: DiophantineApproximation.RationalPlaces; private names suffixed STV88. -/
section SubspaceVendoredSource88

@[expose] public section

open NumberField Height

namespace Rat

theorem exists_prime_rpow_padic_eq (v : FinitePlace ℚ) :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, ∃ c : ℝ, 0 < c ∧ ∀ x : ℚ, v x ^ c = AbsoluteValue.padic p x := by
  have hbdd : ∀ n : ℕ, v.1 (n : ℚ) ≤ 1 := fun n ↦ by
    rw [← NumberField.FinitePlace.coe_apply]
    simpa using NumberField.FinitePlace.apply_intCast_le_one v (n : ℤ)
  have hnt : v.1.IsNontrivial := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
    refine ⟨((y : 𝓞 ℚ) : ℚ), ?_, ?_⟩
    · exact_mod_cast fun h ↦ hy0 (by exact_mod_cast h)
    · have h1 : NumberField.FinitePlace.mk v.maximalIdeal ((y : 𝓞 ℚ) : ℚ) < 1 :=
        (NumberField.FinitePlace.mk_lt_one_iff_mem v.maximalIdeal y).mpr hy
      rw [NumberField.FinitePlace.mk_maximalIdeal] at h1
      exact ne_of_lt h1
  obtain ⟨p, ⟨hp, heq⟩, -⟩ := AbsoluteValue.equiv_padic_of_bounded hnt hbdd
  obtain ⟨c, hc, hfun⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp heq
  exact ⟨p, hp, c, hc, fun x ↦ congrFun hfun x⟩

theorem _root_.NumberField.FinitePlace.eq_of_lt_one_iff {F : Type*} [Field F] [NumberField F]
    {v w : FinitePlace F} (h : ∀ y : F, v y < 1 ↔ w y < 1) : v = w := by
  refine NumberField.FinitePlace.maximalIdeal_injective ?_
  refine IsDedekindDomain.HeightOneSpectrum.ext (SetLike.ext fun y ↦ ?_)
  rw [← NumberField.FinitePlace.mk_lt_one_iff_mem, ← NumberField.FinitePlace.mk_lt_one_iff_mem,
    NumberField.FinitePlace.mk_maximalIdeal, NumberField.FinitePlace.mk_maximalIdeal]
  exact h _

theorem finitePlace_eq_of_rpow_padic_eq {v w : FinitePlace ℚ} {p : ℕ} [Fact p.Prime] {c c' : ℝ}
    (hc : 0 < c) (hc' : 0 < c') (hv : ∀ x : ℚ, v x ^ c = AbsoluteValue.padic p x)
    (hw : ∀ x : ℚ, w x ^ c' = AbsoluteValue.padic p x) : v = w := by
  refine NumberField.FinitePlace.eq_of_lt_one_iff fun y ↦ ?_
  have h1 : v y < 1 ↔ AbsoluteValue.padic p y < 1 := by
    rw [← hv y]
    exact (Real.rpow_lt_one_iff' (by positivity) hc).symm
  have h2 : w y < 1 ↔ AbsoluteValue.padic p y < 1 := by
    rw [← hw y]
    exact (Real.rpow_lt_one_iff' (by positivity) hc').symm
  rw [h1, h2]

theorem exists_prime_padic_eq (v : FinitePlace ℚ) :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, v.1 = AbsoluteValue.padic p := by
  obtain ⟨p, hp, c, hc, hv⟩ := exists_prime_rpow_padic_eq v
  refine ⟨p, hp, ?_⟩
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le

  have hother : ∀ w : FinitePlace ℚ, w ≠ v → max (w ((p : ℚ)⁻¹)) 1 = 1 := by
    intro w hwv
    obtain ⟨q, hq, c', hc', hw⟩ := exists_prime_rpow_padic_eq w
    have hqp : q ≠ p := by
      rintro rfl
      exact hwv (finitePlace_eq_of_rpow_padic_eq hc' hc hw hv)
    have hwp : w ((p : ℚ)) = 1 := by
      have h1 : w ((p : ℚ)) ^ c' = 1 := by
        rw [hw]
        have : padicNorm q (p : ℚ) = 1 := by
          rw [show ((p : ℚ)) = ((p : ℕ) : ℚ) by norm_num, padicNorm.nat_eq_one_iff]
          exact fun hdvd ↦ hqp ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp hdvd)
        simp [AbsoluteValue.padic_eq_padicNorm, this]
      have h0 : 0 ≤ w ((p : ℚ)) := by positivity
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd h1 (ne_of_lt (Real.rpow_lt_one h0 hlt hc'))
      · exact absurd h1 (ne_of_gt (Real.one_lt_rpow hgt hc'))
    have hinv : w ((p : ℚ)⁻¹) = 1 := by
      rw [NumberField.FinitePlace.coe_apply, map_inv₀, ← NumberField.FinitePlace.coe_apply, hwp,
        inv_one]
    rw [hinv, max_self]
  have hheight : mulHeight₁ ((p : ℚ)⁻¹) = (p : ℝ) := by
    rw [Height.mulHeight₁_inv, show ((p : ℚ)) = ((p : ℕ) : ℚ) by norm_num,
      Rat.mulHeight₁_natCast]
  rw [NumberField.mulHeight₁_eq] at hheight
  have harch : (∏ u : InfinitePlace ℚ, max (u ((p : ℚ)⁻¹)) 1 ^ u.mult) = 1 := by
    refine Finset.prod_eq_one fun u _ ↦ ?_
    have hone : max (u ((p : ℚ)⁻¹)) 1 = 1 := by
      rw [Rat.infinitePlace_apply, max_eq_right]
      have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.one_lt.le
      have hq1 : |((p : ℚ))⁻¹| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]
        rw [inv_le_one₀ (by linarith)]
        exact hp1
      exact_mod_cast hq1
    rw [hone, one_pow]
  rw [harch, one_mul, finprod_eq_single _ v hother] at hheight
  have hvp : v ((p : ℚ)⁻¹) = (p : ℝ) := by
    rcases max_cases (v ((p : ℚ)⁻¹)) 1 with ⟨h, -⟩ | ⟨h, hlt⟩
    · rw [← h]; exact hheight
    · rw [h] at hheight; linarith
  have hvp' : v ((p : ℚ)) = ((p : ℝ))⁻¹ := by
    have h1 : v ((p : ℚ)) * v ((p : ℚ)⁻¹) = 1 := by
      rw [NumberField.FinitePlace.coe_apply, NumberField.FinitePlace.coe_apply, ← map_mul,
        mul_inv_cancel₀ (show ((p : ℚ)) ≠ 0 by exact_mod_cast hp.out.ne_zero), map_one]
    rw [hvp] at h1
    field_simp at h1 ⊢
    linarith
  have hc1 : c = 1 := by
    have h1 : ((p : ℝ))⁻¹ ^ c = ((p : ℝ))⁻¹ := by
      have := hv ((p : ℚ))
      rw [hvp'] at this
      rw [this, AbsoluteValue.padic_eq_padicNorm,
        show ((p : ℚ)) = ((p : ℕ) : ℚ) by norm_num, padicNorm.padicNorm_p_of_prime]
      push_cast
      ring
    have hne : ((p : ℝ))⁻¹ ≠ 1 := by
      intro h
      rw [inv_eq_one] at h
      linarith
    have h2 : ((p : ℝ))⁻¹ ^ c = ((p : ℝ))⁻¹ ^ (1 : ℝ) := by rw [Real.rpow_one]; exact h1
    exact (Real.rpow_right_inj (by positivity) hne).mp h2
  refine AbsoluteValue.ext fun x ↦ ?_
  have := hv x
  rw [hc1, Real.rpow_one] at this
  rw [← this, NumberField.FinitePlace.coe_apply]

theorem exists_finitePlace_val_eq_padic (p : ℕ) [Fact p.Prime] :
    ∃ v : FinitePlace ℚ, v.1 = AbsoluteValue.padic p := by
  have hp0 : ((p : ℚ)) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
  have hna : IsNonarchimedean ((AbsoluteValue.padic p : AbsoluteValue ℚ ℝ) : ℚ → ℝ) := by
    intro x y
    simpa [AbsoluteValue.padic_eq_padicNorm] using
      (show ((padicNorm p (x + y) : ℚ) : ℝ) ≤ ((max (padicNorm p x) (padicNorm p y) : ℚ) : ℝ) by
        exact_mod_cast padicNorm.nonarchimedean (p := p))
  have hle : ∀ y : 𝓞 ℚ, AbsoluteValue.padic p ((y : ℚ)) ≤ 1 := fun y ↦ by
    have hy : ((y : ℚ)) = ((Rat.ringOfIntegersEquiv y : ℤ) : ℚ) :=
      (Rat.ringOfIntegersEquiv_apply_coe y).symm
    rw [hy]
    exact AbsoluteValue.padic_le_one p _
  have hnt : ∃ y : 𝓞 ℚ, y ≠ 0 ∧ AbsoluteValue.padic p ((y : ℚ)) < 1 := by
    refine ⟨Rat.ringOfIntegersEquiv.symm (p : ℤ), ?_, ?_⟩
    · simpa using fun h ↦ (Fact.out (p := p.Prime)).ne_zero (by exact_mod_cast h)
    · rw [Rat.ringOfIntegersEquiv_symm_apply_coe]
      simpa [AbsoluteValue.padic_eq_padicNorm] using
        (show ((padicNorm p ((p : ℤ) : ℚ) : ℚ) : ℝ) < 1 by
          rw [show (((p : ℤ) : ℚ)) = ((p : ℕ) : ℚ) by push_cast; ring]
          exact_mod_cast padicNorm.padicNorm_p_lt_one_of_prime (p := p))
  obtain ⟨P, t, ht, hPt⟩ := AbsoluteValue.exists_heightOneSpectrum_rpow_eq hna hle hnt
  obtain ⟨q, hq, hqv⟩ := exists_prime_padic_eq (NumberField.FinitePlace.mk P)
  have hkey : ∀ x : ℚ, AbsoluteValue.padic p x = AbsoluteValue.padic q x ^ t := fun x ↦ by
    rw [hPt x, ← hqv, NumberField.FinitePlace.coe_apply]
  have hqp : q = p := by
    have h1 : AbsoluteValue.padic q ((p : ℚ)) ^ t = ((p : ℝ))⁻¹ := by
      rw [← hkey, AbsoluteValue.padic_eq_padicNorm,
        show ((p : ℚ)) = ((p : ℕ) : ℚ) by norm_num, padicNorm.padicNorm_p_of_prime]
      push_cast
      ring
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).two_le
    have hlt : AbsoluteValue.padic q ((p : ℚ)) < 1 := by
      by_contra hcon
      push Not at hcon
      have : (1 : ℝ) ≤ AbsoluteValue.padic q ((p : ℚ)) ^ t := Real.one_le_rpow hcon ht.le
      rw [h1] at this
      rw [le_inv_comm₀ (by norm_num) (by linarith)] at this
      linarith
    rw [AbsoluteValue.padic_eq_padicNorm, show ((p : ℚ)) = ((p : ℕ) : ℚ) by norm_num] at hlt
    have hdvd : q ∣ p := by
      by_contra hcon
      rw [show ((1 : ℝ)) = ((1 : ℚ) : ℝ) by norm_num, Rat.cast_lt] at hlt
      exact absurd ((padicNorm.nat_eq_one_iff (p := q) p).mpr hcon) (ne_of_lt hlt)
    exact (Nat.prime_dvd_prime_iff_eq hq.out (Fact.out (p := p.Prime))).mp hdvd
  subst hqp
  have ht1 : t = 1 := by
    have hp2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out (p := q.Prime)).two_le
    have h1 : ((q : ℝ))⁻¹ ^ t = ((q : ℝ))⁻¹ ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      have := hkey ((q : ℚ))
      rw [AbsoluteValue.padic_eq_padicNorm, show ((q : ℚ)) = ((q : ℕ) : ℚ) by norm_num,
        padicNorm.padicNorm_p_of_prime] at this
      push_cast at this
      rw [← this]
    have hne : ((q : ℝ))⁻¹ ≠ 1 := by
      intro h
      rw [inv_eq_one] at h
      linarith
    exact (Real.rpow_right_inj (by positivity) hne).mp h1
  subst ht1
  exact ⟨NumberField.FinitePlace.mk P, by simpa using hqv⟩

end Rat

instance Nat.Primes.instFactPrime (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

namespace Rat

noncomputable def finitePlace (p : Nat.Primes) : FinitePlace ℚ :=
  (exists_finitePlace_val_eq_padic (p : ℕ)).choose

@[simp] theorem finitePlace_val (p : Nat.Primes) :
    (finitePlace p).1 = AbsoluteValue.padic (p : ℕ) :=
  (exists_finitePlace_val_eq_padic (p : ℕ)).choose_spec

theorem finitePlace_apply (p : Nat.Primes) (x : ℚ) :
    finitePlace p x = ((padicNorm (p : ℕ) x : ℚ) : ℝ) := by
  rw [NumberField.FinitePlace.coe_apply, finitePlace_val]
  rfl

theorem finitePlace_injective : Function.Injective finitePlace := by
  intro p q hpq
  by_contra hne
  have hpq' : AbsoluteValue.padic (p : ℕ) = AbsoluteValue.padic (q : ℕ) := by
    rw [← finitePlace_val p, ← finitePlace_val q, hpq]
  have h1 : padicNorm (p : ℕ) ((p : ℕ) : ℚ) = padicNorm (q : ℕ) ((p : ℕ) : ℚ) := by
    have h := congrFun (congrArg (fun v : AbsoluteValue ℚ ℝ ↦ (v : ℚ → ℝ)) hpq') ((p : ℕ) : ℚ)
    simp only [AbsoluteValue.padic_eq_padicNorm] at h
    exact_mod_cast h
  rw [padicNorm.padicNorm_p_of_prime,
    (padicNorm.nat_eq_one_iff (p := (q : ℕ)) (p : ℕ)).mpr
      (fun hdvd ↦ hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 p.2).mp hdvd).symm))] at h1
  have hp2 : (2 : ℚ) ≤ ((p : ℕ) : ℚ) := by exact_mod_cast p.2.two_le
  rw [inv_eq_one] at h1
  linarith

theorem infinitePlace_val_ne_padic (p : Nat.Primes) :
    Rat.infinitePlace.1 ≠ AbsoluteValue.padic (p : ℕ) := by
  intro hcon
  have h1 : Rat.infinitePlace.1 ((p : ℕ) : ℚ) = ((p : ℕ) : ℝ) := by
    rw [← NumberField.InfinitePlace.coe_apply, Rat.infinitePlace_apply,
      abs_of_nonneg (by positivity)]
    push_cast
    ring
  have h2 : AbsoluteValue.padic (p : ℕ) ((p : ℕ) : ℚ) = (((p : ℕ) : ℝ))⁻¹ := by
    rw [AbsoluteValue.padic_eq_padicNorm, padicNorm.padicNorm_p_of_prime]
    push_cast
    ring
  rw [hcon, h2] at h1
  have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
  have : ((p : ℕ) : ℝ)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by linarith)]
    linarith
  linarith

end Rat

end

end SubspaceVendoredSource88

/- Upstream proof source: DiophantineApproximation.UnitNormalization; private names suffixed STV89. -/
section SubspaceVendoredSource89

@[expose] public section

open Height IsDedekindDomain NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open scoped Real

namespace NumberField.SUnit

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in

theorem exists_forall_abs_log_sub_le (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (a : InfinitePlace K → ℝ) (b : S → ℝ), ∑ w, a w + ∑ v, b v = 0 →
      ∃ u : ↥((S : Set (HeightOneSpectrum (𝓞 K))).unit K),
        (∀ w : InfinitePlace K, |(w.mult : ℝ) * Real.log (w ((u : Kˣ) : K)) - a w| ≤ R) ∧
        ∀ v : S, |Real.log (FinitePlace.mk v.1 ((u : Kˣ) : K)) - b v| ≤ R := by
  set Λ := unitLattice S
  let b₀ := Module.Free.chooseBasis ℤ Λ
  let B := b₀.ofZLatticeBasis ℝ Λ
  set R₀ : ℝ := ∑ i, ‖B i‖ with hR₀
  have hR₀0 : 0 ≤ R₀ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  set M : ℕ := Fintype.card ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S)
  refine ⟨(M + 1) * R₀, by positivity, fun a b hab ↦ ?_⟩
  set t : logSpace S := Sum.elim (fun w ↦ a w.1) b with ht
  have hmem : (ZSpan.floor B t : logSpace S) ∈ Λ := by
    have h := (ZSpan.floor B t).2
    have hs : Submodule.span ℤ (Set.range B) = Λ := b₀.ofZLatticeBasis_span ℝ Λ
    exact hs.le h
  obtain ⟨u, hu⟩ := mem_unitLattice_iff.1 hmem
  set ℓ : logSpace S := (ZSpan.floor B t : logSpace S)
  have hdist : ∀ j, |t j - ℓ j| ≤ R₀ := by
    intro j
    have h1 : ‖t - ℓ‖ ≤ R₀ := by
      have := ZSpan.norm_fract_le B t
      rwa [ZSpan.fract_apply] at this
    have h2 := norm_le_pi_norm (t - ℓ) j
    simp only [Pi.sub_apply, Real.norm_eq_abs] at h2
    linarith
  refine ⟨Additive.toMul u, fun w ↦ ?_, fun v ↦ ?_⟩
  · have hle : R₀ ≤ (M + 1) * R₀ := le_mul_of_one_le_left hR₀0 (by norm_cast; omega)
    by_cases hw : w = w₀
    · subst hw
      have hsum := sum_logEmbedding_eq (S := S) (Additive.toMul u)
      simp only [ofMul_toMul] at hsum
      have hu' : (logEmbedding S u : logSpace S) = ℓ := hu
      rw [hu'] at hsum
      have hsplit : a w₀ = -∑ j, t j := by
        rw [Fintype.sum_sum_type, ht]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hab
        linarith
      have hsum' : ((w₀ : InfinitePlace K).mult : ℝ) * Real.log (w₀ (((Additive.toMul u :
          ↥((S : Set (HeightOneSpectrum (𝓞 K))).unit K)) : Kˣ) : K)) = -∑ j, ℓ j := by
        rw [hsum]; ring
      rw [hsum', hsplit]
      have : |∑ j, (t j - ℓ j)| ≤ M * R₀ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun j _ ↦ hdist j).trans ?_
        simp [M]
      rw [Finset.sum_sub_distrib] at this
      rw [show -∑ j, ℓ j - -∑ j, t j = ∑ j, t j - ∑ j, ℓ j by ring]
      nlinarith
    · have := hdist (Sum.inl ⟨w, hw⟩)
      rw [← hu] at this
      change |a w - logEmbedding S (Additive.ofMul (Additive.toMul u)) (Sum.inl ⟨w, hw⟩)| ≤ R₀
        at this
      rw [abs_sub_comm, logEmbedding_apply_inl] at this
      linarith
  · have := hdist (Sum.inr v)
    rw [← hu] at this
    change |b v - logEmbedding S (Additive.ofMul (Additive.toMul u)) (Sum.inr v)| ≤ R₀ at this
    rw [abs_sub_comm, logEmbedding_apply_inr] at this
    linarith [this, le_mul_of_one_le_left hR₀0 (by norm_cast; omega : (1:ℝ) ≤ M + 1)]

end NumberField.SUnit

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem exists_forall_abs_log_apply_sub_le (Sfin : Finset (FinitePlace K)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (a : InfinitePlace K → ℝ) (b : FinitePlace K → ℝ),
      ∑ w, a w + ∑ v ∈ Sfin, b v = 0 →
      ∃ u : K, u ≠ 0 ∧ (∀ v : FinitePlace K, v ∉ Sfin → v u = 1) ∧
        (∀ w : InfinitePlace K, |(w.mult : ℝ) * Real.log (w u) - a w| ≤ R) ∧
        ∀ v ∈ Sfin, |Real.log (v u) - b v| ≤ R := by
  classical
  set S : Finset (HeightOneSpectrum (𝓞 K)) := Sfin.image FinitePlace.maximalIdeal with hS
  have hmemS : ∀ v : FinitePlace K, v.maximalIdeal ∈ S ↔ v ∈ Sfin := by
    intro v
    rw [hS, Finset.mem_image]
    refine ⟨fun ⟨w, hw, hwv⟩ ↦ ?_, fun h ↦ ⟨v, h, rfl⟩⟩
    rwa [← FinitePlace.mk_maximalIdeal v, ← hwv, FinitePlace.mk_maximalIdeal]
  obtain ⟨R, hR0, hR⟩ := SUnit.exists_forall_abs_log_sub_le S
  refine ⟨R, hR0, fun a b hab ↦ ?_⟩
  have hsum : ∑ v : S, b (FinitePlace.mk v.1) = ∑ v ∈ Sfin, b v := by
    rw [Finset.sum_coe_sort S (fun p ↦ b (FinitePlace.mk p)), hS,
      Finset.sum_image fun v _ w _ h ↦ by
        rw [← FinitePlace.mk_maximalIdeal v, h, FinitePlace.mk_maximalIdeal]]
    simp [FinitePlace.mk_maximalIdeal]
  obtain ⟨u, hinf, hfin⟩ := hR a (fun v ↦ b (FinitePlace.mk v.1)) (by rw [hsum]; exact hab)
  refine ⟨((u : Kˣ) : K), Units.ne_zero _, fun v hv ↦ ?_, hinf, fun v hv ↦ ?_⟩
  · have h := (Set.mem_unit_iff_finitePlace _ (u : Kˣ)).1 u.2 v.maximalIdeal
      (by simpa [hmemS] using hv)
    rwa [FinitePlace.mk_maximalIdeal] at h
  · have h := hfin ⟨v.maximalIdeal, (hmemS v).2 hv⟩
    simpa [FinitePlace.mk_maximalIdeal] using h

variable {ι : Type*}

theorem mulHeight_eq_prod_of_forall_iSup_eq_one {Sfin : Finset (FinitePlace K)} {x : ι → K}
    (hx : x ≠ 0) (h : ∀ v : FinitePlace K, v ∉ Sfin → ⨆ i, v (x i) = 1) :
    mulHeight x = (∏ w : InfinitePlace K, (⨆ i, w (x i)) ^ w.mult) * ∏ v ∈ Sfin, ⨆ i, v (x i) := by
  rw [NumberField.mulHeight_eq hx]
  congr 1
  exact finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ by
    by_contra hvS
    exact hv (h v hvS)

theorem logHeightAff_le_sum_posLog [Finite ι] {Sfin : Finset (FinitePlace K)} {x : ι → K}
    (h : ∀ v : FinitePlace K, v ∉ Sfin → ∀ i, v (x i) ≤ 1) :
    logHeightAff x ≤ ∑ w : InfinitePlace K, w.mult * log⁺ (⨆ i, w (x i)) +
      ∑ v ∈ Sfin, log⁺ (⨆ i, v (x i)) := by
  set z : Option ι → K := fun o ↦ o.elim 1 x with hz
  have hbdd : ∀ f : Option ι → ℝ, BddAbove (Set.range f) := fun f ↦ Finite.bddAbove_range f
  have hone : ∀ v : AbsoluteValue K ℝ, 1 ≤ ⨆ o, v (z o) := fun v ↦
    le_ciSup_of_le (hbdd _) none (by simp [hz])
  have honeI : ∀ w : InfinitePlace K, 1 ≤ ⨆ o, w (z o) := fun w ↦ hone w.1
  have honeF : ∀ v : FinitePlace K, 1 ≤ ⨆ o, v (z o) := fun v ↦ hone v.1
  have hle : ∀ v : AbsoluteValue K ℝ, (⨆ o, v (z o)) ≤ max 1 (⨆ i, v (x i)) := by
    intro v
    refine ciSup_le fun o ↦ ?_
    cases o with
    | none => simp [hz]
    | some i =>
      exact le_max_of_le_right (le_ciSup_of_le (Finite.bddAbove_range _) i le_rfl)
  have hfin : ∀ v : FinitePlace K, v ∉ Sfin → ⨆ o, v (z o) = 1 := by
    intro v hv
    refine le_antisymm (ciSup_le fun o ↦ ?_) (hone v.1)
    cases o with
    | none => simp [hz]
    | some i => exact h v hv i
  have hlog : ∀ v : AbsoluteValue K ℝ, Real.log (⨆ o, v (z o)) ≤ log⁺ (⨆ i, v (x i)) := by
    intro v
    rw [Real.posLog_eq_log_max_one (Real.iSup_nonneg fun i ↦ v.nonneg _)]
    exact Real.log_le_log (by linarith [hone v]) (hle v)
  rw [logHeightAff_eq_log_mulHeightAff, mulHeightAff,
    mulHeight_eq_prod_of_forall_iSup_eq_one (optionElim_one_ne_zero x) hfin,
    Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ ↦ pow_ne_zero _ (by linarith [honeI w]))
      (Finset.prod_ne_zero_iff.2 fun v _ ↦ by linarith [honeF v]),
    Real.log_prod (fun w _ ↦ pow_ne_zero _ (by linarith [honeI w])),
    Real.log_prod (fun v _ ↦ by linarith [honeF v])]
  simp only [Real.log_pow]
  gcongr with w _ v _
  · exact hlog w.1
  · exact hlog v.1

theorem exists_finset_superset_forall_exists_iSup_eq_one (Sfin : Finset (FinitePlace K)) :
    ∃ Sfin' : Finset (FinitePlace K), Sfin ⊆ Sfin' ∧
      ∀ {ι : Type*} [Finite ι] (x : ι → K), x ≠ 0 →
        ∃ t : K, t ≠ 0 ∧ ∀ v : FinitePlace K, v ∉ Sfin' → ⨆ i, v ((t • x) i) = 1 := by
  classical
  obtain ⟨T, hST, hTfin, hTprin⟩ := exists_finite_superset_isPrincipalIdealRing
    ((Sfin.image FinitePlace.maximalIdeal : Finset _) : Set (HeightOneSpectrum (𝓞 K)))
    (Finset.finite_toSet _)
  refine ⟨hTfin.toFinset.image FinitePlace.mk, fun v hv ↦ ?_, fun {ι} _ x hx ↦ ?_⟩
  · refine Finset.mem_image.2 ⟨v.maximalIdeal, hTfin.mem_toFinset.2 (hST ?_),
      FinitePlace.mk_maximalIdeal v⟩
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv)
  have : IsPrincipalIdealRing ↥(T.integer K) := hTprin
  obtain ⟨c, hc0, hprim⟩ := exists_isPrimitive_mul T hx
  refine ⟨c, hc0, fun v hv ↦ ?_⟩
  have hvT : v.maximalIdeal ∉ hTfin.toFinset := fun h ↦
    hv (Finset.mem_image.2 ⟨_, h, FinitePlace.mk_maximalIdeal v⟩)
  have h := iSup_mk_eq_one_of_isPrimitive hTfin.toFinset (by rwa [hTfin.coe_toFinset]) hvT
  simpa [FinitePlace.mk_maximalIdeal] using h

omit [NumberField K] in
private theorem mul_posLog_le_STV89 {m t B : ℝ} (hB : 0 ≤ B) (h : m * Real.log t ≤ B) :
    m * log⁺ t ≤ B := by
  change m * max 0 (Real.log t) ≤ B
  rcases le_total (Real.log t) 0 with ht | ht
  · rw [max_eq_left ht, mul_zero]; exact hB
  · rwa [max_eq_right ht]

theorem exists_forall_logHeightAff_smul_le (Sfin : Finset (FinitePlace K)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type*} [Finite ι] (x : ι → K), x ≠ 0 →
      (∀ v : FinitePlace K, v ∉ Sfin → ⨆ i, v (x i) = 1) →
      ∃ u : K, u ≠ 0 ∧ (∀ v : FinitePlace K, v ∉ Sfin → v u = 1) ∧
        logHeight x ≤ logHeightAff (u • x) ∧ logHeightAff (u • x) ≤ logHeight x + C := by
  obtain ⟨R, hR0, hR⟩ := exists_forall_abs_log_apply_sub_le Sfin
  refine ⟨R * (Fintype.card (InfinitePlace K) + Sfin.card), by positivity, ?_⟩
  intro ι _ x hx hprim
  have _i : Fintype ι := Fintype.ofFinite ι
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have hpos : ∀ v : AbsoluteValue K ℝ, 0 < ⨆ i, v (x i) := fun v ↦
    lt_of_lt_of_le (v.pos hi₀) (le_ciSup_of_le (Finite.bddAbove_range _) i₀ le_rfl)
  set h : ℝ := logHeight x with hh
  have hh0 : 0 ≤ h := logHeight_nonneg x
  have hH : h = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ i, w (x i)) +
      ∑ v ∈ Sfin, Real.log (⨆ i, v (x i)) := by
    rw [hh, logHeight_eq_log_mulHeight, mulHeight_eq_prod_of_forall_iSup_eq_one hx hprim,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ ↦ pow_ne_zero _ (hpos w.1).ne')
        (Finset.prod_ne_zero_iff.2 fun v _ ↦ (hpos v.1).ne'),
      Real.log_prod (fun w _ ↦ pow_ne_zero _ (hpos w.1).ne'),
      Real.log_prod (fun v _ ↦ (hpos v.1).ne')]
    simp only [Real.log_pow]
  set D : ℝ := ∑ w : InfinitePlace K, (w.mult : ℝ) + Sfin.card with hD
  have hD0 : 0 < D := by
    have : (0 : ℝ) < ∑ w : InfinitePlace K, (w.mult : ℝ) :=
      Finset.sum_pos (fun w _ ↦ by exact_mod_cast w.mult_pos) Finset.univ_nonempty
    positivity
  set a : InfinitePlace K → ℝ := fun w ↦ w.mult / D * h - w.mult * Real.log (⨆ i, w (x i))
  set b : FinitePlace K → ℝ := fun v ↦ h / D - Real.log (⨆ i, v (x i))
  have hab : ∑ w, a w + ∑ v ∈ Sfin, b v = 0 := by
    simp only [a, b, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.sum_mul, ← Finset.sum_div]
    have : (∑ w : InfinitePlace K, (w.mult : ℝ)) / D * h + Sfin.card * (h / D) = h := by
      field_simp
      ring
    linarith
  obtain ⟨u, hu0, huS, hinf, hfin⟩ := hR a b hab
  refine ⟨u, hu0, huS, ?_, ?_⟩
  · rw [hh, ← logHeight_smul_eq_logHeight x hu0]
    exact logHeight_le_logHeightAff _
  have hsup : ∀ v : AbsoluteValue K ℝ, (⨆ i, v ((u • x) i)) = v u * ⨆ i, v (x i) := by
    intro v
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact (Real.mul_iSup_of_nonneg (v.nonneg u) _).symm
  have hsupI : ∀ w : InfinitePlace K, (⨆ i, w ((u • x) i)) = w u * ⨆ i, w (x i) :=
    fun w ↦ hsup w.1
  have hsupF : ∀ v : FinitePlace K, (⨆ i, v ((u • x) i)) = v u * ⨆ i, v (x i) :=
    fun v ↦ hsup v.1
  have hposI : ∀ w : InfinitePlace K, 0 < ⨆ i, w (x i) := fun w ↦ hpos w.1
  have hposF : ∀ v : FinitePlace K, 0 < ⨆ i, v (x i) := fun v ↦ hpos v.1
  have hint : ∀ v : FinitePlace K, v ∉ Sfin → ∀ i, v ((u • x) i) ≤ 1 := by
    intro v hv i
    rw [Pi.smul_apply, smul_eq_mul, map_mul, huS v hv, one_mul, ← hprim v hv]
    exact le_ciSup_of_le (Finite.bddAbove_range _) i le_rfl
  refine (logHeightAff_le_sum_posLog hint).trans ?_
  have hI : ∀ w : InfinitePlace K, (w.mult : ℝ) * log⁺ (⨆ i, w ((u • x) i)) ≤
      w.mult / D * h + R := by
    intro w
    refine mul_posLog_le_STV89 (by positivity) ?_
    rw [hsupI w]
    have hw := hinf w
    rw [abs_le] at hw
    have : Real.log (w u * ⨆ i, w (x i)) = Real.log (w u) + Real.log (⨆ i, w (x i)) :=
      Real.log_mul (w.pos_iff.2 hu0).ne' (hposI w).ne'
    rw [this]
    simp only [a] at hw
    linarith
  have hF : ∀ v ∈ Sfin, log⁺ (⨆ i, v ((u • x) i)) ≤ h / D + R := by
    intro v hv
    have := mul_posLog_le_STV89 (m := 1) (by positivity) (t := ⨆ i, v ((u • x) i))
      (B := h / D + R) ?_
    · simpa using this
    rw [hsupF v, one_mul]
    have hw := hfin v hv
    rw [abs_le] at hw
    have : Real.log (v u * ⨆ i, v (x i)) = Real.log (v u) + Real.log (⨆ i, v (x i)) :=
      Real.log_mul (FinitePlace.pos_iff.2 hu0).ne' (hposF v).ne'
    rw [this]
    simp only [b] at hw
    linarith
  calc ∑ w : InfinitePlace K, (w.mult : ℝ) * log⁺ (⨆ i, w ((u • x) i)) +
        ∑ v ∈ Sfin, log⁺ (⨆ i, v ((u • x) i))
      ≤ ∑ w : InfinitePlace K, ((w.mult : ℝ) / D * h + R) + ∑ v ∈ Sfin, (h / D + R) :=
        add_le_add (Finset.sum_le_sum fun w _ ↦ hI w) (Finset.sum_le_sum hF)
    _ = h + R * (Fintype.card (InfinitePlace K) + Sfin.card) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        rw [← Finset.sum_mul, ← Finset.sum_div]
        have : (∑ w : InfinitePlace K, (w.mult : ℝ)) / D * h + Sfin.card * (h / D) = h := by
          field_simp
          ring
        linarith

theorem InfinitePlace.abs_mult_mul_log_le_logHeight₁ (w : InfinitePlace K) {α : K} (hα : α ≠ 0) :
    |(w.mult : ℝ) * Real.log (w α)| ≤ logHeight₁ α := by
  have key : ∀ β : K, β ≠ 0 → (w.mult : ℝ) * Real.log (w β) ≤ logHeight₁ β := by
    intro β hβ
    have h := prod_apply_le_mulHeight₁ {w} ∅ hβ
    simp only [Finset.prod_singleton, Finset.prod_empty, mul_one] at h
    rw [logHeight₁_eq_log_mulHeight₁, ← Real.log_pow]
    exact Real.log_le_log (pow_pos (w.pos_iff.2 hβ) _) h
  rw [abs_le]
  refine ⟨?_, key α hα⟩
  have h := key α⁻¹ (inv_ne_zero hα)
  rw [map_inv₀, Real.log_inv, logHeight₁_inv] at h
  linarith

theorem FinitePlace.abs_log_le_logHeight₁ (v : FinitePlace K) {α : K} (hα : α ≠ 0) :
    |Real.log (v α)| ≤ logHeight₁ α := by
  have key : ∀ β : K, β ≠ 0 → Real.log (v β) ≤ logHeight₁ β := by
    intro β hβ
    have h := prod_apply_le_mulHeight₁ ∅ {v} hβ
    simp only [Finset.prod_singleton, Finset.prod_empty, one_mul] at h
    rw [logHeight₁_eq_log_mulHeight₁]
    exact Real.log_le_log (FinitePlace.pos_iff.2 hβ) h
  rw [abs_le]
  refine ⟨?_, key α hα⟩
  have h := key α⁻¹ (inv_ne_zero hα)
  rw [map_inv₀, Real.log_inv, logHeight₁_inv] at h
  linarith

omit [NumberField K] in

theorem _root_.LinearMap.apply_eq_sum_mul_basisFun [Fintype ι] (l : (ι → K) →ₗ[K] K)
    (y : ι → K) : l y = ∑ j, l (Pi.basisFun K ι j) * y j := by
  conv_lhs => rw [← (Pi.basisFun K ι).sum_repr y]
  simp [map_sum, mul_comm]

theorem exists_forall_logHeight₁_apply_smul_le [Finite ι] (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Module.Dual K (ι → K)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ι → K, x ≠ 0 →
      (∀ v : FinitePlace K, v ∉ Sfin → ⨆ i, v (x i) = 1) →
      ∃ u : K, u ≠ 0 ∧ (∀ v : FinitePlace K, v ∉ Sfin → v u = 1) ∧
        (∀ (w : InfinitePlace K) (i : ι), logHeight₁ (L w.1 i (u • x)) ≤ logHeight x + C) ∧
        ∀ v ∈ Sfin, ∀ i : ι, logHeight₁ (L v.1 i (u • x)) ≤ logHeight x + C := by
  let _i : Fintype ι := Fintype.ofFinite ι
  obtain ⟨C₀, hC₀, h₀⟩ := exists_forall_logHeightAff_smul_le Sfin
  set A : ℝ := ∑ w : InfinitePlace K, ∑ i, logHeightAff (fun j ↦ L w.1 i (Pi.basisFun K ι j)) +
    ∑ v ∈ Sfin, ∑ i, logHeightAff (fun j ↦ L v.1 i (Pi.basisFun K ι j)) with hA
  have hA0 : ∀ l : Module.Dual K (ι → K), 0 ≤ logHeightAff (fun j ↦ l (Pi.basisFun K ι j)) :=
    fun l ↦ logHeightAff_nonneg _
  have hAI : ∀ (w : InfinitePlace K) i, logHeightAff (fun j ↦ L w.1 i (Pi.basisFun K ι j)) ≤ A := by
    intro w i
    refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun v _ ↦
      Finset.sum_nonneg fun i _ ↦ hA0 _))
    refine le_trans ?_ (Finset.single_le_sum (fun w _ ↦ Finset.sum_nonneg fun i _ ↦ hA0 _)
      (Finset.mem_univ w))
    exact Finset.single_le_sum (fun i _ ↦ hA0 _) (Finset.mem_univ i)
  have hAF : ∀ v ∈ Sfin, ∀ i, logHeightAff (fun j ↦ L v.1 i (Pi.basisFun K ι j)) ≤ A := by
    intro v hv i
    refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun w _ ↦
      Finset.sum_nonneg fun i _ ↦ hA0 _))
    refine le_trans ?_ (Finset.single_le_sum (fun v _ ↦ Finset.sum_nonneg fun i _ ↦ hA0 _) hv)
    exact Finset.single_le_sum (fun i _ ↦ hA0 _) (Finset.mem_univ i)
  have hA00 : 0 ≤ A := add_nonneg (Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun i _ ↦ hA0 _)
    (Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun i _ ↦ hA0 _)
  set B : ℝ := totalWeight K * Real.log (Fintype.card ι) with hB
  have hB0 : 0 ≤ B := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp [hB]
    · exact mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))
  refine ⟨B + A + C₀, by positivity, fun x hx hprim ↦ ?_⟩
  have hι : Nonempty ι := by
    obtain ⟨i, -⟩ := Function.ne_iff.mp hx
    exact ⟨i⟩
  obtain ⟨u, hu0, huS, -, hle⟩ := h₀ x hx hprim
  have key : ∀ l : Module.Dual K (ι → K), logHeightAff (fun j ↦ l (Pi.basisFun K ι j)) ≤ A →
      logHeight₁ (l (u • x)) ≤ logHeight x + (B + A + C₀) := by
    intro l hl
    rw [LinearMap.apply_eq_sum_mul_basisFun]
    have h := logHeight₁_sum_mul_le (fun j ↦ l (Pi.basisFun K ι j)) (u • x)
    rw [Nat.card_eq_fintype_card] at h
    linarith
  exact ⟨u, hu0, huS, fun w i ↦ key _ (hAI w i), fun v hv i ↦ key _ (hAF v hv i)⟩

end NumberField

section Tests

open NumberField

end Tests

end

end SubspaceVendoredSource89

/- Upstream proof source: DiophantineApproximation.SubspaceReduction; private names suffixed STV90. -/
section SubspaceVendoredSource90

@[expose] public section

open Height Module

namespace AbsoluteValue

variable {K : Type*} [Field K]

theorem liesOver_self (v : AbsoluteValue K ℝ) : v.LiesOver v :=
  ⟨AbsoluteValue.ext fun _ ↦ rfl⟩

end AbsoluteValue

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

private theorem InfinitePlace.coe_ne_coe_STV90 (w : InfinitePlace K) (v : FinitePlace K) :
    w.1 ≠ v.1 := by
  intro h
  have h2 := FinitePlace.add_le v 1 1
  change v.1 (1 + 1) ≤ max (v.1 1) (v.1 1) at h2
  have h3 : w.1 (1 + 1) = 2 := by
    have := w.map_natCast 2
    rw [Nat.cast_ofNat, Nat.cast_ofNat] at this
    rw [one_add_one_eq_two]
    exact this
  rw [← h, h3, map_one, max_self] at h2
  norm_num at h2

omit [NumberField K] in

theorem linearIndependent_proj [Finite ι] :
    LinearIndependent K fun i : ι ↦ (LinearMap.proj i : Dual K (ι → K)) := by
  let _i : Fintype ι := Fintype.ofFinite ι
  classical
  refine linearIndependent_iff'.2 fun s g hg i hi ↦ ?_
  have := congrArg (fun f : Dual K (ι → K) ↦ f (Pi.single i 1)) hg
  simpa [Finset.sum_apply, Pi.single_apply, hi] using this

variable {F : Type*} [Field F] [Algebra K F]

omit [NumberField K] in

theorem prod_proj_div_iSup_le_one [Fintype ι] (W : AbsoluteValue F ℝ)
    (v : AbsoluteValue K ℝ) [W.LiesOver v] (x : ι → K) :
    ∏ i, W ((LinearMap.proj i : Dual F (ι → F)) fun j ↦ algebraMap K F (x j)) /
      ⨆ j, v (x j) ≤ 1 := by
  refine Finset.prod_le_one₀ (fun i _ ↦ div_nonneg (W.nonneg _)
    (Real.iSup_nonneg fun j ↦ v.nonneg _)) fun i _ ↦ ?_
  rw [LinearMap.proj_apply, AbsoluteValue.apply_algebraMap_of_liesOver (v := v) W]
  exact div_le_one_of_le₀ (le_ciSup_of_le (Finite.bddAbove_range _) i le_rfl)
    (Real.iSup_nonneg fun j ↦ v.nonneg _)

theorem approxProd_le_approxProd_of_subset [Fintype ι] {Sinf Sinf' : Finset (InfinitePlace K)}
    {Sfin Sfin' : Finset (FinitePlace K)} (hinf : Sinf ⊆ Sinf') (hfin : Sfin ⊆ Sfin')
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) {L L' : AbsoluteValue K ℝ → ι → Dual F (ι → F)}
    (hLinf : ∀ v ∈ Sinf, L' v.1 = L v.1) (hLfin : ∀ v ∈ Sfin, L' v.1 = L v.1) (x : ι → K)
    (hnewInf : ∀ v ∈ Sinf', v ∉ Sinf →
      ∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) ≤ 1)
    (hnewFin : ∀ v ∈ Sfin', v ∉ Sfin →
      ∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) ≤ 1) :
    approxProd Sinf' Sfin' w L' x ≤ approxProd Sinf Sfin w L x := by
  classical
  have hfac : ∀ (v : AbsoluteValue K ℝ) (M : ι → Dual F (ι → F)),
      (0 : ℝ) ≤ ∏ i, w v (M i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) := fun v M ↦
    Finset.prod_nonneg fun i _ ↦ div_nonneg (AbsoluteValue.nonneg _ _)
      (Real.iSup_nonneg fun j ↦ v.nonneg _)
  have e1 : ∏ v ∈ Sinf, (∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) /
      ⨆ j, v (x j)) ^ v.mult = ∏ v ∈ Sinf, (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) /
      ⨆ j, v (x j)) ^ v.mult := Finset.prod_congr rfl fun v hv ↦ by rw [hLinf v hv]
  have e2 : ∏ v ∈ Sfin, ∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) =
      ∏ v ∈ Sfin, ∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) :=
    Finset.prod_congr rfl fun v hv ↦ by rw [hLfin v hv]
  unfold approxProd
  rw [← Finset.prod_sdiff hinf, ← Finset.prod_sdiff hfin, e1, e2]
  have h1 : ∏ v ∈ Sinf' \ Sinf,
      (∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)) ^ v.mult ≤ 1 :=
    Finset.prod_le_one₀ (fun v _ ↦ pow_nonneg (hfac _ _) _) fun v hv ↦
      pow_le_one₀ (hfac _ _) (hnewInf v (Finset.mem_sdiff.1 hv).1 (Finset.mem_sdiff.1 hv).2)
  have h2 : ∏ v ∈ Sfin' \ Sfin,
      ∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) ≤ 1 :=
    Finset.prod_le_one₀ (fun v _ ↦ hfac _ _) fun v hv ↦
      hnewFin v (Finset.mem_sdiff.1 hv).1 (Finset.mem_sdiff.1 hv).2
  have h3 : 0 ≤ ∏ v ∈ Sinf, (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) /
      ⨆ j, v (x j)) ^ v.mult := Finset.prod_nonneg fun v _ ↦ pow_nonneg (hfac _ _) _
  have h4 : 0 ≤ ∏ v ∈ Sfin, ∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) /
      ⨆ j, v (x j) := Finset.prod_nonneg fun v _ ↦ hfac _ _
  calc _ ≤ (1 * ∏ v ∈ Sinf, (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) /
        ⨆ j, v (x j)) ^ v.mult) * (1 * ∏ v ∈ Sfin, ∏ i, w v.1 (L v.1 i fun j ↦
          algebraMap K F (x j)) / ⨆ j, v (x j)) := by
        gcongr
        · exact mul_nonneg (Finset.prod_nonneg fun v _ ↦ hfac _ _) h4
    _ = _ := by rw [one_mul, one_mul]

theorem exists_finset_superset_forall_approxProd_le [Fintype ι]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (hLInf : ∀ v ∈ Sinf, LinearIndependent K (L v.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) :
    ∃ Sfin' : Finset (FinitePlace K), Sfin ⊆ Sfin' ∧
      (∀ x : ι → K, x ≠ 0 → ∃ t : K, t ≠ 0 ∧
        ∀ v : FinitePlace K, v ∉ Sfin' → ⨆ i, v ((t • x) i) = 1) ∧
      ∃ L' : AbsoluteValue K ℝ → ι → Dual K (ι → K),
        (∀ v ∈ Sinf, L' v.1 = L v.1) ∧ (∀ v ∈ Sfin, L' v.1 = L v.1) ∧
        (∀ w : InfinitePlace K, LinearIndependent K (L' w.1)) ∧
        (∀ v ∈ Sfin', LinearIndependent K (L' v.1)) ∧
        ∀ x : ι → K,
          approxProd Finset.univ Sfin' (fun v ↦ v) L' x ≤ approxProd Sinf Sfin (fun v ↦ v) L x := by
  classical
  obtain ⟨Sfin', hsub, hprim⟩ := exists_finset_superset_forall_exists_iSup_eq_one Sfin
  set P : Set (AbsoluteValue K ℝ) := (fun w : InfinitePlace K ↦ w.1) '' (Sinf : Set _) ∪
    (fun v : FinitePlace K ↦ v.1) '' (Sfin : Set _) with hP
  set L' : AbsoluteValue K ℝ → ι → Dual K (ι → K) := fun v ↦
    if v ∈ P then L v else fun i ↦ LinearMap.proj i with hL'
  have hPI : ∀ w : InfinitePlace K, w.1 ∈ P ↔ w ∈ Sinf := by
    intro w
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨w, h, rfl⟩⟩
    rcases h with ⟨w', hw', h⟩ | ⟨v, -, h⟩
    · rwa [← Subtype.ext h]
    · exact absurd h.symm (InfinitePlace.coe_ne_coe_STV90 w v)
  have hPF : ∀ v : FinitePlace K, v.1 ∈ P ↔ v ∈ Sfin := by
    intro v
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨v, h, rfl⟩⟩
    rcases h with ⟨w, -, h⟩ | ⟨v', hv', h⟩
    · exact absurd h (InfinitePlace.coe_ne_coe_STV90 w v)
    · rwa [← Subtype.ext h]
  have hL'I : ∀ w : InfinitePlace K, L' w.1 = if w ∈ Sinf then L w.1 else
      fun i ↦ LinearMap.proj i := fun w ↦ by simp only [hL', hPI]
  have hL'F : ∀ v : FinitePlace K, L' v.1 = if v ∈ Sfin then L v.1 else
      fun i ↦ LinearMap.proj i := fun v ↦ by simp only [hL', hPF]
  refine ⟨Sfin', hsub, fun x hx ↦ hprim x hx, L', fun v hv ↦ by simp [hL'I, hv],
    fun v hv ↦ by simp [hL'F, hv], fun w ↦ ?_, fun v _ ↦ ?_, fun x ↦ ?_⟩
  · rw [hL'I]
    split_ifs with hw
    · exact hLInf w hw
    · exact linearIndependent_proj
  · rw [hL'F]
    split_ifs with hv
    · exact hLFin v hv
    · exact linearIndependent_proj
  · refine approxProd_le_approxProd_of_subset (Finset.subset_univ _) hsub _
      (fun v hv ↦ by simp [hL'I, hv]) (fun v hv ↦ by simp [hL'F, hv]) x
      (fun v _ hv ↦ ?_) (fun v _ hv ↦ ?_)
    · have := AbsoluteValue.liesOver_self v.1
      simp only [hL'I, hv, ↓reduceIte]
      exact prod_proj_div_iSup_le_one (F := K) _ v.1 x
    · have := AbsoluteValue.liesOver_self v.1
      simp only [hL'F, hv, ↓reduceIte]
      exact prod_proj_div_iSup_le_one (F := K) _ v.1 x

omit [NumberField K] in
private theorem log_prod_div_eq_STV90 {W V κ : Type*} [Fintype W] [Fintype κ] (S : Finset V)
    (m : W → ℕ) (a : W → κ → ℝ) (s : W → ℝ) (b : V → κ → ℝ) (t : V → ℝ)
    (ha : ∀ w i, 0 < a w i) (hs : ∀ w, 0 < s w) (hb : ∀ v ∈ S, ∀ i, 0 < b v i)
    (ht : ∀ v ∈ S, 0 < t v) :
    Real.log ((∏ w, (∏ i, a w i / s w) ^ m w) * ∏ v ∈ S, ∏ i, b v i / t v) =
      (∑ w, (m w : ℝ) * ∑ i, Real.log (a w i) + ∑ v ∈ S, ∑ i, Real.log (b v i)) -
        Fintype.card κ * (∑ w, (m w : ℝ) * Real.log (s w) + ∑ v ∈ S, Real.log (t v)) := by
  have hfa : ∀ w, 0 < ∏ i, a w i / s w := fun w ↦
    Finset.prod_pos fun i _ ↦ div_pos (ha w i) (hs w)
  have hfb : ∀ v ∈ S, 0 < ∏ i, b v i / t v := fun v hv ↦
    Finset.prod_pos fun i _ ↦ div_pos (hb v hv i) (ht v hv)
  rw [Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ ↦ pow_ne_zero _ (hfa w).ne')
      (Finset.prod_ne_zero_iff.2 fun v hv ↦ (hfb v hv).ne'),
    Real.log_prod (fun w _ ↦ pow_ne_zero _ (hfa w).ne'),
    Real.log_prod (fun v hv ↦ (hfb v hv).ne')]
  have e1 : ∀ w, Real.log ((∏ i, a w i / s w) ^ m w) =
      m w * ∑ i, Real.log (a w i) - Fintype.card κ * (m w * Real.log (s w)) := by
    intro w
    rw [Real.log_pow, Real.log_prod fun i _ ↦ (div_pos (ha w i) (hs w)).ne']
    simp only [Real.log_div (ha w _).ne' (hs w).ne', Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  have e2 : ∀ v ∈ S, Real.log (∏ i, b v i / t v) =
      ∑ i, Real.log (b v i) - Fintype.card κ * Real.log (t v) := by
    intro v hv
    rw [Real.log_prod fun i _ ↦ (div_pos (hb v hv i) (ht v hv)).ne']
    simp only [Real.log_div (hb v hv _).ne' (ht v hv).ne', Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun w _ ↦ e1 w, Finset.sum_congr rfl e2, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem approxProd_univ_self_eq [Fintype ι] (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (y : ι → K) :
    approxProd Finset.univ Sfin (fun v ↦ v) L y =
      (∏ w : InfinitePlace K, (∏ i, w (L w.1 i y) / ⨆ j, w (y j)) ^ w.mult) *
        ∏ v ∈ Sfin, ∏ i, v (L v.1 i y) / ⨆ j, v (y j) := by
  simp only [approxProd, Algebra.algebraMap_self, RingHom.id_apply]
  rfl

theorem approxProd_univ_self_pos [Fintype ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {y : ι → K} (hy : y ≠ 0)
    (hLI : ∀ (w : InfinitePlace K) i, L w.1 i y ≠ 0) (hLF : ∀ v ∈ Sfin, ∀ i, L v.1 i y ≠ 0) :
    0 < approxProd Finset.univ Sfin (fun v ↦ v) L y := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.mp hy
  have hpos : ∀ v : AbsoluteValue K ℝ, 0 < ⨆ i, v (y i) := fun v ↦
    lt_of_lt_of_le (v.pos hi₀) (le_ciSup_of_le (Finite.bddAbove_range _) i₀ le_rfl)
  rw [approxProd_univ_self_eq]
  refine mul_pos (Finset.prod_pos fun w _ ↦ pow_pos (Finset.prod_pos fun i _ ↦
    div_pos (w.pos_iff.2 (hLI w i)) (hpos w.1)) _) (Finset.prod_pos fun v hv ↦
    Finset.prod_pos fun i _ ↦ div_pos (FinitePlace.pos_iff.2 (hLF v hv i)) (hpos v.1))

theorem log_approxProd_eq [Fintype ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {y : ι → K} (hy : y ≠ 0)
    (hprim : ∀ v : FinitePlace K, v ∉ Sfin → ⨆ i, v (y i) = 1)
    (hLI : ∀ (w : InfinitePlace K) i, L w.1 i y ≠ 0) (hLF : ∀ v ∈ Sfin, ∀ i, L v.1 i y ≠ 0) :
    Real.log (approxProd Finset.univ Sfin (fun v ↦ v) L y) =
      (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L w.1 i y)) +
        ∑ v ∈ Sfin, ∑ i, Real.log (v (L v.1 i y))) - Fintype.card ι * logHeight y := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.mp hy
  have hpos : ∀ v : AbsoluteValue K ℝ, 0 < ⨆ i, v (y i) := fun v ↦
    lt_of_lt_of_le (v.pos hi₀) (le_ciSup_of_le (Finite.bddAbove_range _) i₀ le_rfl)
  have hposI : ∀ w : InfinitePlace K, 0 < ⨆ i, w (y i) := fun w ↦ hpos w.1
  have hposF : ∀ v : FinitePlace K, 0 < ⨆ i, v (y i) := fun v ↦ hpos v.1
  have hH : logHeight y = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ i, w (y i)) +
      ∑ v ∈ Sfin, Real.log (⨆ i, v (y i)) := by
    rw [logHeight_eq_log_mulHeight, mulHeight_eq_prod_of_forall_iSup_eq_one hy hprim,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ ↦ pow_ne_zero _ (hposI w).ne')
        (Finset.prod_ne_zero_iff.2 fun v _ ↦ (hposF v).ne'),
      Real.log_prod (fun w _ ↦ pow_ne_zero _ (hposI w).ne'),
      Real.log_prod (fun v _ ↦ (hposF v).ne')]
    simp only [Real.log_pow]
  rw [approxProd_univ_self_eq, hH]
  exact log_prod_div_eq_STV90 (W := InfinitePlace K) (V := FinitePlace K) (κ := ι) Sfin
    (fun w : InfinitePlace K ↦ w.mult) (fun (w : InfinitePlace K) (i : ι) ↦ w (L w.1 i y))
    (fun w : InfinitePlace K ↦ ⨆ j, w (y j)) (fun (v : FinitePlace K) (i : ι) ↦ v (L v.1 i y))
    (fun v : FinitePlace K ↦ ⨆ j, v (y j)) (fun w i ↦ w.pos_iff.2 (hLI w i)) hposI
    (fun v hv i ↦ FinitePlace.pos_iff.2 (hLF v hv i)) (fun v _ ↦ hposF v)

omit [NumberField K] in
private theorem finite_setOf_forall_notMem_eq_zero_STV90 {α κ : Type*} [Finite κ] {P : Set α}
    (hP : P.Finite) (G : Finset ℝ) :
    {c : α → κ → ℝ | (∀ v ∉ P, ∀ i, c v i = 0) ∧ ∀ v ∈ P, ∀ i, c v i ∈ G}.Finite := by
  have : Finite P := hP.to_subtype
  refine Set.Finite.of_finite_image (f := fun c (v : P) (i : κ) ↦ c v i) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ : P ↦ Set.univ.pi fun _ : κ ↦ (G : Set ℝ))
      fun v ↦ Set.Finite.pi fun i ↦ G.finite_toSet).subset ?_
    rintro _ ⟨c, ⟨-, hc⟩, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe]
    exact fun v i ↦ hc v v.2 i
  · intro c hc c' hc' h
    funext v i
    by_cases hv : v ∈ P
    · exact congrFun (congrFun h ⟨v, hv⟩) i
    · rw [hc.1 v hv i, hc'.1 v hv i]

omit [NumberField K] in
private theorem rpow_div_log_eq_STV90 {Q a : ℝ} (hQ : 1 < Q) (ha : 0 < a) :
    Q ^ (Real.log a / Real.log Q) = a := by
  rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ (Real.log_pos hQ).ne',
    Real.exp_log ha]

theorem exists_finset_forall_exists_smul_mem_approxDomain [Fintype ι]
    (Sfin : Finset (FinitePlace K))
    (hS : ∀ x : ι → K, x ≠ 0 → ∃ t : K, t ≠ 0 ∧
      ∀ v : FinitePlace K, v ∉ Sfin → ⨆ i, v ((t • x) i) = 1)
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒞 : Finset (AbsoluteValue K ℝ → ι → ℝ), (∀ c ∈ 𝒞, approxWeight Sfin c ≤ -ε / 2) ∧
      ∃ Q₀ : ℝ, ∀ x : ι → K, x ≠ 0 →
        (∀ (w : InfinitePlace K) (i : ι), L w.1 i x ≠ 0) → (∀ v ∈ Sfin, ∀ i, L v.1 i x ≠ 0) →
        approxProd Finset.univ Sfin (fun v ↦ v) L x ≤
          mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        Q₀ ≤ mulHeight x →
        ∃ c ∈ 𝒞, ∃ t : K, t ≠ 0 ∧ t • x ∈ approxDomain Sfin L c (mulHeight x) := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_forall_logHeight₁_apply_smul_le Sfin L
  set n : ℕ := Fintype.card ι with hn
  set D : ℝ := ∑ w : InfinitePlace K, (w.mult : ℝ) + Sfin.card with hD
  have hD0 : 0 ≤ D := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * n * D / ε < N := exists_nat_gt _
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hnD : n * D / N ≤ ε / 2 := by
    rw [div_le_iff₀ hN0]
    rw [div_lt_iff₀ hε] at hN
    nlinarith
  set G : Finset ℝ := (Finset.Icc (-(2 * N : ℤ)) (2 * N)).image fun k : ℤ ↦ (k : ℝ) / N with hG
  set P : Set (AbsoluteValue K ℝ) := Set.range (fun w : InfinitePlace K ↦ w.1) ∪
    (fun v : FinitePlace K ↦ v.1) '' (Sfin : Set (FinitePlace K)) with hP
  have hPfin : P.Finite := (Set.finite_range _).union (Sfin.finite_toSet.image _)
  set 𝒞' : Set (AbsoluteValue K ℝ → ι → ℝ) := {c | ((∀ v ∉ P, ∀ i, c v i = 0) ∧
    ∀ v ∈ P, ∀ i, c v i ∈ G) ∧ approxWeight Sfin c ≤ -ε / 2} with h𝒞'
  have h𝒞 : 𝒞'.Finite := (finite_setOf_forall_notMem_eq_zero_STV90 hPfin G).subset fun c hc ↦ hc.1
  refine ⟨h𝒞.toFinset, fun c hc ↦ (h𝒞.mem_toFinset.1 hc).2, max 2 (Real.exp C), ?_⟩
  intro x hx hLI hLF happ hQ
  set Q : ℝ := mulHeight x with hQdef
  have hQ1 : 1 < Q := by linarith [le_trans (le_max_left _ _) hQ]
  have hlogQ : C ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact le_trans (le_max_right _ _) hQ
  have hlogQpos : 0 < Real.log Q := Real.log_pos hQ1
  obtain ⟨t₁, ht₁, hprim₁⟩ := hS x hx
  have hx' : t₁ • x ≠ 0 := smul_ne_zero ht₁ hx
  obtain ⟨u, hu0, huS, hHI, hHF⟩ := hC (t₁ • x) hx' hprim₁
  set s : K := u * t₁ with hsdef
  have hs : s ≠ 0 := mul_ne_zero hu0 ht₁
  have hyx : u • t₁ • x = s • x := smul_smul u t₁ x
  rw [hyx] at hHI hHF
  have hlogx' : logHeight (t₁ • x) = Real.log Q := by
    rw [logHeight_smul_eq_logHeight x ht₁, logHeight_eq_log_mulHeight]
  rw [hlogx'] at hHI hHF
  have hprim : ∀ v : FinitePlace K, v ∉ Sfin → ⨆ i, v ((s • x) i) = 1 := by
    intro v hv
    have : ∀ i, v ((s • x) i) = v ((t₁ • x) i) := fun i ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, hsdef, mul_assoc, map_mul, huS v hv, one_mul]
    simp only [this]
    exact hprim₁ v hv
  have hsx : s • x ≠ 0 := smul_ne_zero hs hx
  have hLIy : ∀ (w : InfinitePlace K) i, L w.1 i (s • x) ≠ 0 := fun w i ↦ by
    rw [map_smul, smul_eq_mul]; exact mul_ne_zero hs (hLI w i)
  have hLFy : ∀ v ∈ Sfin, ∀ i, L v.1 i (s • x) ≠ 0 := fun v hv i ↦ by
    rw [map_smul, smul_eq_mul]; exact mul_ne_zero hs (hLF v hv i)
  have hbI : ∀ (w : InfinitePlace K) i, |Real.log (w (L w.1 i (s • x)))| ≤ Real.log Q + C := by
    intro w i
    refine le_trans ?_ ((w.abs_mult_mul_log_le_logHeight₁ (hLIy w i)).trans (hHI w i))
    rw [abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast w.mult_pos)
  have hbF : ∀ v ∈ Sfin, ∀ i, |Real.log (v (L v.1 i (s • x)))| ≤ Real.log Q + C := fun v hv i ↦
    (v.abs_log_le_logHeight₁ (hLFy v hv i)).trans (hHF v hv i)
  have hratio : ∀ a : ℝ, |Real.log a| ≤ Real.log Q + C → |Real.log a / Real.log Q| ≤ 2 := by
    intro a ha
    rw [abs_div, abs_of_pos hlogQpos, div_le_iff₀ hlogQpos]
    linarith
  have hround : ∀ r : ℝ, r ≤ (⌈N * r⌉ : ℝ) / N ∧ (⌈N * r⌉ : ℝ) / N ≤ r + 1 / N := by
    intro r
    constructor
    · rw [le_div_iff₀ hN0, mul_comm]; exact Int.le_ceil _
    · rw [div_le_iff₀ hN0, add_mul, one_div, inv_mul_cancel₀ hN0.ne', mul_comm]
      exact (Int.ceil_lt_add_one _).le
  have hgrid : ∀ r : ℝ, |r| ≤ 2 → (⌈N * r⌉ : ℝ) / N ∈ G := by
    intro r hr
    rw [abs_le] at hr
    refine Finset.mem_image.2 ⟨⌈N * r⌉, Finset.mem_Icc.2 ⟨?_, ?_⟩, rfl⟩
    · rw [Int.le_ceil_iff]
      push_cast; nlinarith
    · refine Int.ceil_le.2 ?_
      push_cast; nlinarith
  set g : AbsoluteValue K ℝ → ι → ℝ := fun v i ↦
    (⌈N * (Real.log (v (L v i (s • x))) / Real.log Q)⌉ : ℝ) / N with hg
  set c : AbsoluteValue K ℝ → ι → ℝ := fun v i ↦ if v ∈ P then g v i else 0 with hc
  have hcI : ∀ (w : InfinitePlace K) i, c w.1 i = g w.1 i := fun w i ↦
    ite_eq_left_iff.2 fun h ↦ absurd (Or.inl ⟨w, rfl⟩) h
  have hcF : ∀ v ∈ Sfin, ∀ i, c v.1 i = g v.1 i := fun v hv i ↦
    ite_eq_left_iff.2 fun h ↦ absurd (Or.inr ⟨v, hv, rfl⟩) h

  have hsum : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L w.1 i (s • x))) +
      ∑ v ∈ Sfin, ∑ i, Real.log (v (L v.1 i (s • x))) ≤ -ε * Real.log Q := by
    have h1 := log_approxProd_eq hsx hprim hLIy hLFy
    have h2 : approxProd Finset.univ Sfin (fun v ↦ v) L (s • x) =
        approxProd Finset.univ Sfin (fun v ↦ v) L x :=
      approxProd_smul Finset.univ Sfin (fun v ↦ v) (fun v _ ↦ AbsoluteValue.liesOver_self v.1)
        (fun v _ ↦ AbsoluteValue.liesOver_self v.1) L x hs
    have h3 : Real.log (approxProd Finset.univ Sfin (fun v ↦ v) L (s • x)) ≤
        (-(n : ℝ) - ε) * Real.log Q := by
      rw [← Real.log_rpow (by linarith)]
      exact Real.log_le_log (approxProd_univ_self_pos hsx hLIy hLFy) (h2 ▸ happ)
    rw [h1, logHeight_smul_eq_logHeight x hs, logHeight_eq_log_mulHeight] at h3
    linarith
  have hwt : approxWeight Sfin c ≤ -ε / 2 := by
    have hle : approxWeight Sfin c ≤
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ i, (Real.log (w (L w.1 i (s • x))) / Real.log Q + 1 / N) +
        ∑ v ∈ Sfin, ∑ i, (Real.log (v (L v.1 i (s • x))) / Real.log Q + 1 / N) := by
      unfold approxWeight
      simp only [hcI]
      rw [Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun i _ ↦ hcF v hv i]
      gcongr with w _ i _ v _ i _
      · exact (hround _).2
      · exact (hround _).2
    have heq : ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ i, (Real.log (w (L w.1 i (s • x))) / Real.log Q + 1 / N) +
        ∑ v ∈ Sfin, ∑ i, (Real.log (v (L v.1 i (s • x))) / Real.log Q + 1 / N) =
        (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L w.1 i (s • x))) +
          ∑ v ∈ Sfin, ∑ i, Real.log (v (L v.1 i (s • x)))) / Real.log Q + n * D / N := by
      have e1 : ∀ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ i, (Real.log (w (L w.1 i (s • x))) / Real.log Q + 1 / N) =
          (w.mult * ∑ i, Real.log (w (L w.1 i (s • x)))) / Real.log Q + n / N * w.mult := by
        intro w
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← hn]
        ring
      have e2 : ∀ v : FinitePlace K,
          ∑ i, (Real.log (v (L v.1 i (s • x))) / Real.log Q + 1 / N) =
          (∑ i, Real.log (v (L v.1 i (s • x)))) / Real.log Q + n / N := by
        intro v
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← hn]
        ring
      rw [Finset.sum_congr rfl fun w _ ↦ e1 w, Finset.sum_congr rfl fun v _ ↦ e2 v,
        Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hD]
      ring
    have hdiv : (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L w.1 i (s • x))) +
          ∑ v ∈ Sfin, ∑ i, Real.log (v (L v.1 i (s • x)))) / Real.log Q ≤ -ε := by
      rw [div_le_iff₀ hlogQpos]; linarith
    linarith
  refine ⟨c, h𝒞.mem_toFinset.2 ⟨⟨fun v hv i ↦ ite_eq_right_iff.2 fun h ↦ absurd h hv,
    fun v hv i ↦ ?_⟩, hwt⟩, s, hs,
    fun w i ↦ ?_, fun v hv i ↦ ?_, fun v hv j ↦ ?_⟩
  · simp only [hc, hv, ↓reduceIte]
    rcases hv with ⟨w, rfl⟩ | ⟨v, hv, rfl⟩
    · exact hgrid _ (hratio _ (hbI w i))
    · exact hgrid _ (hratio _ (hbF v hv i))
  · rw [hcI]
    calc w (L w.1 i (s • x)) = Q ^ (Real.log (w (L w.1 i (s • x))) / Real.log Q) :=
          (rpow_div_log_eq_STV90 hQ1 (w.pos_iff.2 (hLIy w i))).symm
      _ ≤ Q ^ g w.1 i := Real.rpow_le_rpow_of_exponent_le hQ1.le (hround _).1
  · rw [hcF v hv]
    calc v (L v.1 i (s • x)) = Q ^ (Real.log (v (L v.1 i (s • x))) / Real.log Q) :=
          (rpow_div_log_eq_STV90 hQ1 (FinitePlace.pos_iff.2 (hLFy v hv i))).symm
      _ ≤ Q ^ g v.1 i := Real.rpow_le_rpow_of_exponent_le hQ1.le (hround _).1
  · rw [← hprim v hv]
    exact le_ciSup_of_le (Finite.bddAbove_range _) j le_rfl

theorem exists_forall_approxProd_le_imp [Fintype ι]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (hLInf : ∀ v ∈ Sinf, LinearIndependent K (L v.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Sfin' : Finset (FinitePlace K), Sfin ⊆ Sfin' ∧
      ∃ L' : AbsoluteValue K ℝ → ι → Dual K (ι → K),
        (∀ v ∈ Sinf, L' v.1 = L v.1) ∧ (∀ v ∈ Sfin, L' v.1 = L v.1) ∧
        (∀ w : InfinitePlace K, LinearIndependent K (L' w.1)) ∧
        (∀ v ∈ Sfin', LinearIndependent K (L' v.1)) ∧
        ∃ 𝒞 : Finset (AbsoluteValue K ℝ → ι → ℝ), (∀ c ∈ 𝒞, approxWeight Sfin' c ≤ -ε / 2) ∧
          ∃ Q₀ : ℝ, ∀ x : ι → K, x ≠ 0 →
            approxProd Sinf Sfin (fun v ↦ v) L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
            Q₀ ≤ mulHeight x →
            (∃ (w : InfinitePlace K) (i : ι), L' w.1 i x = 0) ∨
              (∃ v ∈ Sfin', ∃ i, L' v.1 i x = 0) ∨
              ∃ c ∈ 𝒞, ∃ t : K, t ≠ 0 ∧ t • x ∈ approxDomain Sfin' L' c (mulHeight x) := by
  obtain ⟨Sfin', hsub, hprim, L', hLI, hLF, hIndI, hIndF, hle⟩ :=
    exists_finset_superset_forall_approxProd_le Sinf Sfin L hLInf hLFin
  obtain ⟨𝒞, h𝒞, Q₀, hQ₀⟩ := exists_finset_forall_exists_smul_mem_approxDomain Sfin' hprim L' hε
  refine ⟨Sfin', hsub, L', hLI, hLF, hIndI, hIndF, 𝒞, h𝒞, Q₀, fun x hx happ hQ ↦ ?_⟩
  by_cases hI : ∃ (w : InfinitePlace K) (i : ι), L' w.1 i x = 0
  · exact Or.inl hI
  by_cases hF : ∃ v ∈ Sfin', ∃ i, L' v.1 i x = 0
  · exact Or.inr (Or.inl hF)
  push Not at hI hF
  exact Or.inr (Or.inr (hQ₀ x hx hI hF ((hle x).trans happ) hQ))

end NumberField

end

end SubspaceVendoredSource90

/- Upstream proof source: DiophantineApproximation.ApproximationVolume; private names suffixed STV91. -/
section SubspaceVendoredSource91

@[expose] public section

open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

section Volume

open MeasureTheory

open scoped Classical in

noncomputable def placeHom (w : InfinitePlace K) : mixedSpace K →+* ℂ :=
  if hw : IsReal w then
    Complex.ofRealHom.comp ((Pi.evalRingHom _ (⟨w, hw⟩ : {w // IsReal w})).comp (RingHom.fst _ _))
  else (Pi.evalRingHom _ (⟨w, not_isReal_iff_isComplex.1 hw⟩ : {w // IsComplex w})).comp
    (RingHom.snd _ _)

omit [NumberField K] [Fintype ι] in

theorem normAtPlace_eq_norm_placeHom (w : InfinitePlace K) (x : mixedSpace K) :
    normAtPlace w x = ‖placeHom w x‖ := by
  by_cases hw : IsReal w
  · simp [placeHom, hw, normAtPlace_apply_of_isReal hw]
  · simp [placeHom, hw, normAtPlace_apply_of_isComplex (not_isReal_iff_isComplex.1 hw)]

omit [NumberField K] [Fintype ι] in

theorem placeHom_mixedEmbedding (w : InfinitePlace K) (x : K) :
    placeHom w (mixedEmbedding K x) = w.embedding x := by
  by_cases hw : IsReal w
  · simp [placeHom, hw]
  · simp [placeHom, hw]

private noncomputable def assemble_STV91 (f : InfinitePlace K → K) : mixedSpace K :=
  (fun w ↦ embedding_of_isReal w.2 (f w.1), fun w ↦ w.1.embedding (f w.1))

omit [NumberField K] [Fintype ι] in
private theorem placeHom_assemble_STV91 (w : InfinitePlace K) (f : InfinitePlace K → K) :
    placeHom w (assemble_STV91 f) = w.embedding (f w) := by
  by_cases hw : IsReal w
  · simp [placeHom, hw, assemble_STV91]
  · simp [placeHom, hw, assemble_STV91]

def mixedBox (r : InfinitePlace K → ℝ) : Set (mixedSpace K) :=
  {x | ∀ w, normAtPlace w x ≤ r w}

omit [NumberField K] [Fintype ι] in

theorem mixedBox_eq (r : InfinitePlace K → ℝ) :
    mixedBox r = (Set.univ.pi fun w : {w // IsReal w} ↦ Metric.closedBall 0 (r w.1)) ×ˢ
      (Set.univ.pi fun w : {w // IsComplex w} ↦ Metric.closedBall 0 (r w.1)) := by
  ext x
  simp only [mixedBox, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies,
    mem_closedBall_zero_iff]
  refine ⟨fun h ↦ ⟨fun w ↦ ?_, fun w ↦ ?_⟩, fun ⟨h1, h2⟩ w ↦ ?_⟩
  · simpa [normAtPlace_apply_of_isReal w.2] using h w.1
  · simpa [normAtPlace_apply_of_isComplex w.2] using h w.1
  · rcases isReal_or_isComplex w with hw | hw
    · rw [normAtPlace_apply_of_isReal hw]; exact h1 ⟨w, hw⟩
    · rw [normAtPlace_apply_of_isComplex hw]; exact h2 ⟨w, hw⟩

open scoped Classical in

theorem volume_mixedBox (r : InfinitePlace K → ℝ) (hr : ∀ w, 0 ≤ r w) :
    volume (mixedBox r) = ENNReal.ofReal (2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K *
      ∏ w, r w ^ w.mult) := by
  rw [mixedBox_eq, Measure.volume_eq_prod, Measure.prod_prod, volume_pi, Measure.pi_pi, volume_pi,
    Measure.pi_pi]
  simp_rw [Real.volume_closedBall, Complex.volume_closedBall]
  rw [prod_eq_prod_mul_prod]
  simp_rw [mult_isReal, mult_isComplex, pow_one]
  have hπ : (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  simp_rw [hπ, ← ENNReal.ofReal_pow (hr _), ← ENNReal.ofReal_mul (pow_nonneg (hr _) 2)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun w _ ↦ mul_nonneg zero_le_two (hr _)),
    ← ENNReal.ofReal_prod_of_nonneg (fun w _ ↦ mul_nonneg (pow_nonneg (hr _) 2) Real.pi_pos.le),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun w _ ↦ mul_nonneg zero_le_two (hr _))]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Finset.card_univ]
  simp only [nrRealPlaces, nrComplexPlaces]
  ring

open scoped Classical in

theorem volume_approxBody {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hL : ∀ w : InfinitePlace K, LinearIndependent K (L w.1)) (c : AbsoluteValue K ℝ → ι → ℝ)
    {Q : ℝ} (hQ : 0 < Q) :
    volume (approxBody L c Q) = ENNReal.ofReal (2 ^ (nrRealPlaces K * Fintype.card ι) *
      Real.pi ^ (nrComplexPlaces K * Fintype.card ι) *
      ∏ w : InfinitePlace K,
        ((w (LinearMap.det (LinearMap.pi (L w.1))))⁻¹ * ∏ i, Q ^ c w.1 i) ^ w.mult) := by
  set A : Matrix ι ι (mixedSpace K) :=
    Matrix.of fun i j ↦ assemble_STV91 fun w ↦ L w.1 i (Pi.basisFun K ι j) with hA
  set T : (ι → mixedSpace K) →ₗ[ℝ] (ι → mixedSpace K) :=
    (Matrix.toLin' A).restrictScalars ℝ with hT
  have hB : approxBody L c Q = T ⁻¹' (Set.univ.pi fun i ↦ mixedBox fun w ↦ Q ^ c w.1 i) := by
    ext z
    have key : ∀ (w : InfinitePlace K) i,
        normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j)
          = normAtPlace w (T z i) := by
      intro w i
      rw [normAtPlace_eq_norm_placeHom, normAtPlace_eq_norm_placeHom, hT,
        LinearMap.restrictScalars_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        map_sum, map_sum]
      simp_rw [map_mul, placeHom_mixedEmbedding, hA, Matrix.of_apply, placeHom_assemble_STV91]
    simp only [approxBody, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      true_implies, mixedBox, key]
    exact forall_comm
  set M : InfinitePlace K → Matrix ι ι K :=
    fun w ↦ Matrix.of fun i j ↦ L w.1 i (Pi.basisFun K ι j) with hM
  have hMdet : ∀ w, (M w).det = LinearMap.det (LinearMap.pi (L w.1)) := fun w ↦ by
    rw [← LinearMap.det_toMatrix']
    congr 1
  have hdetA : ∀ w, placeHom w A.det = w.embedding (M w).det := fun w ↦ by
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply, hA, hM, placeHom_assemble_STV91]
  have hdetT : LinearMap.det T = Algebra.norm ℝ A.det := by
    rw [hT, LinearMap.det_restrictScalars, LinearMap.det_toLin']
  have habsT : |LinearMap.det T| =
      ∏ w : InfinitePlace K, (w (LinearMap.det (LinearMap.pi (L w.1)))) ^ w.mult := by
    rw [hdetT, mixedEmbedding.abs_algebraNorm_eq_norm, mixedEmbedding.norm_apply]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [normAtPlace_eq_norm_placeHom, hdetA, InfinitePlace.norm_embedding_eq, hMdet]
  have hdet0 : LinearMap.det T ≠ 0 := by
    intro h
    have h0 := habsT
    rw [h, abs_zero, eq_comm, Finset.prod_eq_zero_iff] at h0
    obtain ⟨w, -, hw⟩ := h0
    have hw' := pow_eq_zero_iff (n := w.mult) mult_pos.ne' |>.1 hw
    exact LinearMap.det_pi_ne_zero (hL w) ((w.pos_iff.not_left).1 (by rw [hw']; simp))
  rw [hB, Measure.addHaar_preimage_linearMap _ hdet0, volume_pi_pi]
  simp_rw [volume_mixedBox _ (fun w ↦ (Real.rpow_pos_of_pos hQ _).le)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by positivity),
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [abs_inv, habsT]
  have h1 : ∏ i : ι, 2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K *
      ∏ w : InfinitePlace K, (Q ^ c w.1 i) ^ w.mult
      = 2 ^ (nrRealPlaces K * Fintype.card ι) * Real.pi ^ (nrComplexPlaces K * Fintype.card ι) *
        ∏ w : InfinitePlace K, (∏ i, Q ^ c w.1 i) ^ w.mult := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, ← pow_mul, ← pow_mul, Finset.prod_comm]
    simp_rw [Finset.prod_pow]
  have h2 : ∏ w : InfinitePlace K,
      ((w (LinearMap.det (LinearMap.pi (L w.1))))⁻¹ * ∏ i, Q ^ c w.1 i) ^ w.mult
      = (∏ w : InfinitePlace K, (w (LinearMap.det (LinearMap.pi (L w.1)))) ^ w.mult)⁻¹ *
        ∏ w : InfinitePlace K, (∏ i, Q ^ c w.1 i) ^ w.mult := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, inv_pow, Finset.prod_inv_distrib]
  rw [h1, h2]
  ring

end Volume

section Ratio

open MeasureTheory

theorem rpow_approxWeight (Sfin : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → ι → ℝ)
    {Q : ℝ} (hQ : 0 < Q) :
    Q ^ approxWeight Sfin c = (∏ w : InfinitePlace K, (∏ i, Q ^ c w.1 i) ^ w.mult) *
      ∏ v ∈ Sfin, ∏ i, Q ^ c v.1 i := by
  rw [approxWeight, Real.rpow_add hQ, Real.rpow_sum_of_pos hQ, Real.rpow_sum_of_pos hQ]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [mul_comm, Real.rpow_mul_natCast hQ.le, Real.rpow_sum_of_pos hQ]
  · exact Finset.prod_congr rfl fun v _ ↦ Real.rpow_sum_of_pos hQ _ _

open scoped Classical in

noncomputable def approxConst (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) : ℝ :=
  2 ^ (nrRealPlaces K * Fintype.card ι) * Real.pi ^ (nrComplexPlaces K * Fintype.card ι) /
    (ZLattice.covolume (mixedEmbedding.integerLattice K) ^ Fintype.card ι *
      (∏ w : InfinitePlace K, w (LinearMap.det (LinearMap.pi (L w.1))) ^ w.mult) *
      ∏ v ∈ Sfin, v (LinearMap.det (LinearMap.pi (L v.1))))

open scoped Classical in

private theorem volume_div_covolume_eq_STV91 {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    (volume (approxBody L c Q)).toReal / ZLattice.covolume (approxLattice Sfin L c Q) =
      approxConst Sfin L * (∏ w : InfinitePlace K, (∏ i, Q ^ c w.1 i) ^ w.mult) *
        ∏ v ∈ Sfin, ∏ i, v.floorValue (Q ^ c v.1 i) := by
  have hdInf : ∀ w : InfinitePlace K, 0 < w (LinearMap.det (LinearMap.pi (L w.1))) := fun w ↦
    w.pos_iff.2 (LinearMap.det_pi_ne_zero (hLInf w))
  have hdFin : ∀ v ∈ Sfin, 0 < v (LinearMap.det (LinearMap.pi (L v.1))) := fun v hv ↦
    FinitePlace.pos_iff.2 (LinearMap.det_pi_ne_zero (hLFin v hv))
  have ha : ∀ (v : FinitePlace K) i, 0 < v.floorValue (Q ^ c v.1 i) := fun v i ↦
    v.floorValue_pos _
  have hO : 0 < ZLattice.covolume (mixedEmbedding.integerLattice K) :=
    ZLattice.covolume_pos _ _
  rw [volume_approxBody hLInf c hQ, ENNReal.toReal_ofReal (by
      refine mul_nonneg (by positivity) (Finset.prod_nonneg fun w _ ↦ pow_nonneg (mul_nonneg
        (inv_nonneg.2 (hdInf w).le) (Finset.prod_nonneg fun i _ ↦
          (Real.rpow_pos_of_pos hQ _).le)) _)),
    covolume_approxLattice hLFin c hQ, approxConst]
  simp_rw [mul_pow, Finset.prod_mul_distrib, inv_pow, Finset.prod_inv_distrib]
  have h1 : ∏ w : InfinitePlace K, w (LinearMap.det (LinearMap.pi (L w.1))) ^ w.mult ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun w _ ↦ (pow_pos (hdInf w) _).ne'
  have h2 : ∏ v ∈ Sfin, v (LinearMap.det (LinearMap.pi (L v.1))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun v hv ↦ (hdFin v hv).ne'
  have h3 : ∏ v ∈ Sfin, ∏ i, v.floorValue (Q ^ c v.1 i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun v _ ↦ Finset.prod_ne_zero_iff.2 fun i _ ↦ (ha v i).ne'
  field_simp

open scoped Classical in

theorem approxConst_pos {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) : 0 < approxConst Sfin L := by
  have hdInf : ∀ w : InfinitePlace K, 0 < w (LinearMap.det (LinearMap.pi (L w.1))) := fun w ↦
    w.pos_iff.2 (LinearMap.det_pi_ne_zero (hLInf w))
  have hdFin : ∀ v ∈ Sfin, 0 < v (LinearMap.det (LinearMap.pi (L v.1))) := fun v hv ↦
    FinitePlace.pos_iff.2 (LinearMap.det_pi_ne_zero (hLFin v hv))
  have hO : 0 < ZLattice.covolume (mixedEmbedding.integerLattice K) :=
    ZLattice.covolume_pos _ _
  unfold approxConst
  refine div_pos (by positivity) (mul_pos (mul_pos (pow_pos hO _)
    (Finset.prod_pos fun w _ ↦ pow_pos (hdInf w) _)) (Finset.prod_pos hdFin))

open scoped Classical in

theorem volume_div_covolume_le {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    (volume (approxBody L c Q)).toReal / ZLattice.covolume (approxLattice Sfin L c Q) ≤
      approxConst Sfin L * Q ^ approxWeight Sfin c := by
  rw [volume_div_covolume_eq_STV91 hLInf hLFin c hQ, rpow_approxWeight _ _ hQ, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun v _ ↦ Finset.prod_nonneg fun i _ ↦
    (v.floorValue_pos _).le) fun v _ ↦ Finset.prod_le_prod₀ (fun i _ ↦ (v.floorValue_pos _).le)
      fun i _ ↦ v.floorValue_le (Real.rpow_pos_of_pos hQ _)) ?_
  exact mul_nonneg (approxConst_pos hLInf hLFin).le (Finset.prod_nonneg fun w _ ↦ pow_nonneg
    (Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos hQ _).le) _)

open scoped Classical in

theorem le_volume_div_covolume {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    approxConst Sfin L *
        (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι)⁻¹ *
        Q ^ approxWeight Sfin c ≤
      (volume (approxBody L c Q)).toReal / ZLattice.covolume (approxLattice Sfin L c Q) := by
  rw [volume_div_covolume_eq_STV91 hLInf hLFin c hQ, rpow_approxWeight _ _ hQ]
  have hN : ∀ v : FinitePlace K, 0 < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := fun v ↦
    zero_lt_one.trans v.one_lt_absNorm
  have hle : (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι)⁻¹ *
      ∏ v ∈ Sfin, ∏ i, Q ^ c v.1 i ≤ ∏ v ∈ Sfin, ∏ i, v.floorValue (Q ^ c v.1 i) := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun v _ ↦ mul_nonneg (inv_nonneg.2 (pow_pos (hN v) _).le)
      (Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos hQ _).le)) fun v _ ↦ ?_
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_inv_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (inv_nonneg.2 (hN v).le)
      (Real.rpow_pos_of_pos hQ _).le) fun i _ ↦ ?_
    rw [inv_mul_le_iff₀ (hN v)]
    exact (v.lt_mul_floorValue (Real.rpow_pos_of_pos hQ _)).le
  calc approxConst Sfin L *
        (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι)⁻¹ *
        ((∏ w : InfinitePlace K, (∏ i, Q ^ c w.1 i) ^ w.mult) * ∏ v ∈ Sfin, ∏ i, Q ^ c v.1 i)
      = approxConst Sfin L * (∏ w : InfinitePlace K, (∏ i, Q ^ c w.1 i) ^ w.mult) *
          ((∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι)⁻¹ *
            ∏ v ∈ Sfin, ∏ i, Q ^ c v.1 i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (mul_nonneg (approxConst_pos hLInf hLFin).le
        (Finset.prod_nonneg fun w _ ↦ pow_nonneg
          (Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos hQ _).le) _))

end Ratio

open MeasureTheory

end NumberField

end

end SubspaceVendoredSource91
