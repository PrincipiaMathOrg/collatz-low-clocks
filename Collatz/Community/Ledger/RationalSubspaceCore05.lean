/-
Copyright (c) 2026 Ralf Stephan. All rights reserved. Original author: Ralf Stephan.
Apache 2.0; full license retained in RationalSubspaceLibrary01.
https://github.com/rwst/Subspace-Theorems, commit 2fc7bea12d398fbc8ea758ecb8516efe8e3ef33d.
Ported proof dependency for the exact Principia rational Subspace Theorem input.
Unused declarations are omitted based on the final theorem's kernel dependencies.
All retained statements and mathematical proof bodies remain the upstream ones.
-/
module
public import Collatz.Community.Ledger.RationalSubspaceCore04

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

/- Upstream proof source: ArithmeticHeights.MinimaBasis; private names suffixed STV92. -/
section SubspaceVendoredSource92

public section

open Metric Module Set Submodule

open scoped Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Set E}

theorem gauge_smul_of_symmetric (hB₁ : ∀ x ∈ B, -x ∈ B) (r : ℝ) (x : E) :
    gauge B (r • x) = |r| * gauge B x := by
  rcases le_or_gt 0 r with hr | hr
  · rw [gauge_smul_of_nonneg hr, abs_of_nonneg hr, smul_eq_mul]
  · rw [← gauge_neg hB₁ (r • x), ← neg_smul, gauge_smul_of_nonneg (neg_nonneg.2 hr.le),
      abs_of_neg hr, smul_eq_mul]

namespace ZLattice

theorem exists_basis_gauge_le [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty)
    {n : ℕ} (hn : n = finrank ℝ E) {a : Fin n → E} (haL : ∀ i, a i ∈ L)
    (ha : LinearIndependent ℝ a) :
    ∃ b : Basis (Fin n) ℤ L, ∀ j : Fin n,
      gauge B ((b j : L) : E) ≤
        max (gauge B (a j)) ((∑ i ∈ Finset.Iic j, gauge B (a i)) / 2) := by
  classical
  have h₀ : B ∈ 𝓝 (0 : E) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  have habs : Absorbent ℝ B := absorbent_nhds_zero h₀
  set A : ℕ → E := fun m ↦ if h : m < n then a ⟨m, h⟩ else 0 with hAdef
  have hA : ∀ (m : ℕ) (h : m < n), A m = a ⟨m, h⟩ := fun m h ↦ by simp [hAdef, h]
  set S : ℕ → ℝ := fun m ↦ ∑ i ∈ Finset.range m, gauge B (A i) with hSdef
  have hS : ∀ m : ℕ, S m = ∑ i ∈ Finset.range m, gauge B (A i) := fun _ ↦ rfl
  have hAmem : ∀ {m k : ℕ}, m < k → k ≤ n → A m ∈ flagPart L a k := by
    intro m k hmk hkn
    have hmn : m < n := lt_of_lt_of_le hmk hkn
    rw [hA m hmn]
    exact mem_flagPart_of_lt L a haL (i := ⟨m, hmn⟩) hmk
  have key : ∀ j, j ≤ n → ∃ b : Basis (Fin j) ℤ (flagPart L a j), ∀ k : Fin j,
      gauge B ((b k : flagPart L a j) : E) ≤
        max (gauge B (A (k : ℕ))) (S ((k : ℕ) + 1) / 2) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : flagPart L a 0 = ⊥ := flagPart_zero L a
      have : Subsingleton (flagPart L a 0) := by rw [h0]; infer_instance
      exact ⟨Basis.empty _, fun k ↦ k.elim0⟩
    | succ j ih =>
      intro hj
      have hjn : j < n := hj
      have hj' : j ≤ n := le_of_lt hjn
      obtain ⟨b, hb⟩ := ih hj'
      have hdisc : DiscreteTopology (flagPart L a (j + 1)) :=
        discreteTopology_of_le (flagPart_le L a (j + 1))
      have hmono : flagPart L a j ≤ flagPart L a (j + 1) := flagPart_mono L a (Nat.le_succ j)
      obtain ⟨y, hyN, hli, hsp⟩ := exists_extending hmono
        (fun c hc z hz hcz ↦ flagPart_saturated L a hc (flagPart_le L a (j + 1) hz) hcz)
        (by rw [finrank_flagPart L a ha haL hj, finrank_flagPart L a ha haL hj'])
      obtain ⟨c, hc⟩ :=
        hsp (a ⟨j, hjn⟩) (mem_flagPart_of_lt L a haL (i := ⟨j, hjn⟩) (Nat.lt_succ_self j))
      have hnotmem : a ⟨j, hjn⟩ ∉ span ℝ (a '' {i : Fin n | (i : ℕ) < j}) :=
        ha.notMem_span_image (by simp)
      have hc₀ne : -c ≠ 0 := by
        intro h
        have hc0 : c = 0 := by omega
        refine hnotmem ?_
        have hmem := ((mem_flagPart L a j).1 hc).2
        rwa [hc0, zero_smul, add_zero] at hmem
      have hnew : ∃ y₂ : E, y₂ - y ∈ flagPart L a j ∧
          gauge B y₂ ≤ max (gauge B (A j)) (S (j + 1) / 2) := by
        by_cases hunit : -c = 1 ∨ -c = -1
        · have hcval : c = -1 ∨ c = 1 := by omega
          refine ⟨(-c) • a ⟨j, hjn⟩, ?_, ?_⟩
          · have hcc : (-c) * c = -1 := by rcases hcval with h | h <;> rw [h] <;> ring
            have hstep : (-c) • a ⟨j, hjn⟩ - y = (-c) • (a ⟨j, hjn⟩ + c • y) := by
              rw [smul_add, smul_smul, hcc, neg_one_zsmul]
              abel
            rw [hstep]
            exact Submodule.smul_mem _ _ hc
          · have habs1 : |((-c : ℤ) : ℝ)| = 1 := by
              rcases hunit with h | h <;> rw [h] <;> norm_num
            have hg : gauge B ((-c) • a ⟨j, hjn⟩) = gauge B (a ⟨j, hjn⟩) := by
              rw [← Int.cast_smul_eq_zsmul ℝ, gauge_smul_of_symmetric hB₁, habs1, one_mul]
            rw [hg, hA j hjn]
            exact le_max_left _ _
        · push Not at hunit
          have h2 : (2 : ℤ) ≤ |(-c)| := by
            rcases abs_cases (-c) with ⟨he, hs⟩ | ⟨he, hs⟩ <;> rw [he] <;> omega
          have hcR : ((-c : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hc₀ne
          have hfun : (fun i : Fin j ↦ A (i : ℕ)) = a ∘ Fin.castLE hj' := by
            funext i
            rw [hA (i : ℕ) (lt_of_lt_of_le i.isLt hj')]
            rfl
          have hrange : a '' {i : Fin n | (i : ℕ) < j}
              = Set.range (fun i : Fin j ↦ A (i : ℕ)) := by
            rw [hfun, Set.range_comp, Fin.range_castLE hj']
          have hwspan : a ⟨j, hjn⟩ + c • y ∈ span ℝ (Set.range (fun i : Fin j ↦ A (i : ℕ))) := by
            rw [← hrange]
            exact ((mem_flagPart L a j).1 hc).2
          obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hwspan
          set t : Fin j → ℝ := fun i ↦ -(((-c : ℤ) : ℝ)⁻¹ * s i) with htdef
          have ht : ∀ i, t i = -(((-c : ℤ) : ℝ)⁻¹ * s i) := fun _ ↦ rfl
          have hyexp : y = ((-c : ℤ) : ℝ)⁻¹ • a ⟨j, hjn⟩ + ∑ i : Fin j, t i • A (i : ℕ) := by
            have h1 : ((-c : ℤ) : ℝ) • y = a ⟨j, hjn⟩ - ∑ i : Fin j, s i • A (i : ℕ) := by
              rw [hs, Int.cast_smul_eq_zsmul, neg_smul]
              abel
            have hy2 : y = ((-c : ℤ) : ℝ)⁻¹ • (((-c : ℤ) : ℝ) • y) := by
              rw [smul_smul, inv_mul_cancel₀ hcR, one_smul]
            have hsum : ∑ i : Fin j, t i • A (i : ℕ)
                = -∑ i : Fin j, ((-c : ℤ) : ℝ)⁻¹ • (s i • A (i : ℕ)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [ht i, smul_smul, neg_smul]
            rw [hsum]
            conv_lhs => rw [hy2, h1]
            rw [smul_sub, Finset.smul_sum]
            abel
          refine ⟨y - ∑ i : Fin j, (round (t i) : ℤ) • A (i : ℕ), ?_, ?_⟩
          · have hsub : y - ∑ i : Fin j, (round (t i) : ℤ) • A (i : ℕ) - y
                = -∑ i : Fin j, (round (t i) : ℤ) • A (i : ℕ) := by abel
            rw [hsub]
            exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦
              Submodule.smul_mem _ _ (hAmem i.isLt hj'))
          · have hsplit : ∑ i : Fin j, (t i - (round (t i) : ℝ)) • A (i : ℕ)
                = (∑ i : Fin j, t i • A (i : ℕ))
                  - ∑ i : Fin j, (round (t i) : ℤ) • A (i : ℕ) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [sub_smul, Int.cast_smul_eq_zsmul]
            have hy₂exp : y - ∑ i : Fin j, (round (t i) : ℤ) • A (i : ℕ)
                = ((-c : ℤ) : ℝ)⁻¹ • a ⟨j, hjn⟩
                  + ∑ i : Fin j, (t i - (round (t i) : ℝ)) • A (i : ℕ) := by
              rw [hsplit]
              conv_lhs => rw [hyexp]
              abel
            have habs2 : (2 : ℝ) ≤ |((-c : ℤ) : ℝ)| := by
              rw [← Int.cast_abs]
              exact_mod_cast h2
            have hκ : |(((-c : ℤ) : ℝ))⁻¹| ≤ 1 / 2 := by
              rw [abs_inv, one_div]
              exact inv_anti₀ (by norm_num) habs2
            have hfirst : gauge B (((-c : ℤ) : ℝ)⁻¹ • a ⟨j, hjn⟩) ≤ 1 / 2 * gauge B (A j) := by
              rw [gauge_smul_of_symmetric hB₁, hA j hjn]
              exact mul_le_mul_of_nonneg_right hκ (gauge_nonneg _)
            have hSj : S j = ∑ i : Fin j, gauge B (A (i : ℕ)) := by
              rw [hS]
              exact (Fin.sum_univ_eq_sum_range (fun m ↦ gauge B (A m)) j).symm
            have hsumbound : ∑ i : Fin j, gauge B ((t i - (round (t i) : ℝ)) • A (i : ℕ))
                ≤ 1 / 2 * S j := by
              rw [hSj, Finset.mul_sum]
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [gauge_smul_of_symmetric hB₁]
              exact mul_le_mul_of_nonneg_right (abs_sub_round (t i)) (gauge_nonneg _)
            have hSsucc : S (j + 1) = S j + gauge B (A j) := by
              rw [hS, hS, Finset.sum_range_succ]
            rw [hy₂exp]
            refine le_trans (gauge_add_le hB₀ habs _ _) ?_
            refine le_trans (add_le_add hfirst
              (le_trans (gauge_sum_le hB₀ habs _ _) hsumbound)) ?_
            rw [hSsucc]
            have hmax := le_max_right (gauge B (A j)) ((S j + gauge B (A j)) / 2)
            linarith
      obtain ⟨y₂, hy₂sub, hy₂gauge⟩ := hnew
      have hy₂mem : y₂ ∈ flagPart L a (j + 1) := by
        have heq : y₂ = y + (y₂ - y) := by abel
        rw [heq]
        exact Submodule.add_mem _ hyN (hmono hy₂sub)
      obtain ⟨hli₂, hsp₂⟩ := extending_congr hy₂sub hli hsp
      refine ⟨Basis.mkFinSnocOfLE b hmono y₂ hy₂mem hli₂ hsp₂, fun k ↦ ?_⟩
      refine Fin.lastCases ?_ (fun k' ↦ ?_) k
      · have hlast : ((Basis.mkFinSnocOfLE b hmono y₂ hy₂mem hli₂ hsp₂ (Fin.last j) :
            flagPart L a (j + 1)) : E) = y₂ := by simp
        rw [hlast]
        simpa using hy₂gauge
      · have hcast : ((Basis.mkFinSnocOfLE b hmono y₂ hy₂mem hli₂ hsp₂ (Fin.castSucc k') :
            flagPart L a (j + 1)) : E) = ((b k' : flagPart L a j) : E) := by simp
        rw [hcast]
        simpa using hb k'
  obtain ⟨b, hb⟩ := key n le_rfl
  have hLn : flagPart L a n = L := flagPart_eq_self L a hn ha
  refine ⟨b.map (LinearEquiv.ofEq _ _ hLn), fun j ↦ ?_⟩
  have hcoe : (((b.map (LinearEquiv.ofEq _ _ hLn)) j : L) : E)
      = ((b j : flagPart L a n) : E) := by simp
  rw [hcoe]
  refine (hb j).trans ?_
  have h1 : A (j : ℕ) = a j := by rw [hA (j : ℕ) j.isLt]
  have h2 : S ((j : ℕ) + 1) = ∑ i ∈ Finset.Iic j, gauge B (a i) := by
    rw [hS, Nat.range_succ_eq_Iic, ← Fin.map_valEmbedding_Iic, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.valEmbedding_apply, hA (i : ℕ) i.isLt]
  rw [h1, h2]

theorem exists_basis_mem_smul_successiveMinimum [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) (hB₄ : IsClosed B) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, ∀ i : Fin (finrank ℝ E),
      ((b i : L) : E) ∈ (max 1 ((((i : ℕ) : ℝ) + 1) / 2) * successiveMinimum L B i) • B := by
  obtain ⟨v, hvL, hvind, hvg⟩ :=
    exists_linearIndependent_gauge_eq_successiveMinimum L hB₀ hB₁ hB₂ hB₃
  obtain ⟨b, hb⟩ := exists_basis_gauge_le L hB₀ hB₁ hB₂ rfl (fun i ↦ hvL i) hvind
  refine ⟨b, fun i ↦ ?_⟩
  have hpos : 0 < successiveMinimum L B i := successiveMinimum_pos L hB₀ hB₁ hB₂ hB₃ i.isLt
  have hone : (1 : ℝ) ≤ max 1 ((((i : ℕ) : ℝ) + 1) / 2) := le_max_left _ _
  rw [← gauge_le_iff_mem_smul hB₀ hB₄ (hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂) (by positivity)]
  refine (hb i).trans ?_
  have hsum : ∑ k ∈ Finset.Iic i, gauge B (v k)
      ≤ (((i : ℕ) : ℝ) + 1) * successiveMinimum L B i := by
    calc ∑ k ∈ Finset.Iic i, gauge B (v k)
        = ∑ k ∈ Finset.Iic i, successiveMinimum L B (k : ℕ) :=
          Finset.sum_congr rfl fun k _ ↦ hvg k
      _ ≤ ∑ _k ∈ Finset.Iic i, successiveMinimum L B (i : ℕ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hki : k ≤ i := Finset.mem_Iic.1 hk
          exact successiveMinimum_le_of_le (Fin.val_fin_le.2 hki) i.isLt hB₀ hB₁ hB₂
      _ = (((i : ℕ) : ℝ) + 1) * successiveMinimum L B i := by
          rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul]
          push_cast
          ring
  refine max_le ?_ ?_
  · rw [hvg i]
    nlinarith [hpos.le]
  · have hhalf : (((i : ℕ) : ℝ) + 1) / 2 ≤ max 1 ((((i : ℕ) : ℝ) + 1) / 2) := le_max_right _ _
    nlinarith [hpos.le]

end ZLattice

end

end SubspaceVendoredSource92

/- Upstream proof source: DiophantineApproximation.ReducedIntegralBasis; private names suffixed STV93. -/
section SubspaceVendoredSource93

@[expose] public section

open Module NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory

open scoped Pointwise

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

noncomputable def reducedBasisBound : ℝ :=
  finrank ℚ K * 2 ^ finrank ℚ K * √|(discr K : ℝ)|

variable {K}

open scoped Classical in

theorem norm_mixedEmbedding_eq_house (x : K) : ‖mixedEmbedding K x‖ = house x := by
  classical
  rw [norm_eq_sup'_normAtPlace]
  refine le_antisymm (Finset.sup'_le _ _ fun w _ ↦ ?_) ?_
  · rw [normAtPlace_apply, ← w.norm_embedding_eq]
    exact norm_embedding_le_house x _
  · rw [house, canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply, ← normAtPlace_apply]
    exact Finset.le_sup' (fun w ↦ normAtPlace w (mixedEmbedding K x)) (Finset.mem_univ _)

variable (K) in
open scoped Classical in

theorem exists_basis_house_le :
    ∃ b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K), ∀ r, house (b r : K) ≤ reducedBasisBound K := by
  classical
  set f : 𝓞 K →ₗ[ℤ] mixedSpace K :=
    ((mixedEmbedding K).comp (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap with hf
  set L := mixedEmbedding.integerLattice K with hL
  set B : Set (mixedSpace K) := Metric.closedBall 0 1 with hBdef
  set d := finrank ℚ K with hd
  have hE : finrank ℝ (mixedSpace K) = d := mixedEmbedding.finrank K
  have hd0 : 0 < d := finrank_pos
  have hB₀ : Convex ℝ B := convex_closedBall 0 1
  have hB₁ : ∀ x ∈ B, -x ∈ B := fun x hx ↦ by
    rw [hBdef, mem_closedBall_zero_iff, norm_neg] at *
    exact hx
  have hB₂ : (interior B).Nonempty :=
    ⟨0, by rw [hBdef, interior_closedBall _ one_ne_zero]; exact Metric.mem_ball_self one_pos⟩
  have hB₃ : Bornology.IsBounded B := Metric.isBounded_closedBall
  have hB₄ : IsClosed B := Metric.isClosed_closedBall
  have hmem : ∀ {t : ℝ}, 0 < t → ∀ x : K, mixedEmbedding K x ∈ t • B → house x ≤ t := by
    intro t ht x hx
    rw [hBdef, smul_closedBall _ _ zero_le_one, smul_zero, mem_closedBall_zero_iff,
      Real.norm_of_nonneg ht.le, mul_one, norm_mixedEmbedding_eq_house] at hx
    exact hx
  set lam : ℕ → ℝ := ZLattice.successiveMinimum L B with hlam

  have hlam0 : 1 ≤ lam 0 := by
    refine ZLattice.le_successiveMinimum (by rw [hE]; exact hd0) hB₀ hB₁ hB₂
      fun t ht v hv hind ↦ ?_
    obtain ⟨hvB, α, hα⟩ := hv 0
    have hα' : mixedEmbedding K (α : K) = v 0 := hα
    have hα0 : (α : K) ≠ 0 := by
      intro h
      rw [h, map_zero] at hα'
      exact hind.ne_zero 0 hα'.symm
    refine (one_le_house_of_isIntegral α.isIntegral_coe hα0).trans (hmem ht _ ?_)
    rw [hα']
    exact hvB
  have hlam1 : ∀ i < d, 1 ≤ lam i := fun i hi ↦ hlam0.trans
    (ZLattice.successiveMinimum_le_of_le (Nat.zero_le i) (by rw [hE]; exact hi) hB₀ hB₁ hB₂)

  have hmink := ZLattice.prod_successiveMinimum_mul_measure_le L volume hB₀ hB₁ hB₂ hB₃
  rw [hE] at hmink
  have hvol : 1 ≤ (volume B).toReal := by
    have hsub : convexBodyLT K (fun _ ↦ 1) ⊆ B := by
      rintro ⟨x₁, x₂⟩ ⟨h₁, h₂⟩
      simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_ball, dist_zero_right,
        NNReal.coe_one] at h₁ h₂
      rw [hBdef, mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun w ↦ (h₁ w).le,
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun w ↦ (h₂ w).le⟩
    have h1 : (1 : ENNReal) ≤ volume B := by
      refine le_trans ?_ (measure_mono hsub)
      rw [convexBodyLT_volume]
      simp only [one_pow, Finset.prod_const_one]
      rw [ENNReal.coe_one, mul_one]
      exact_mod_cast one_le_convexBodyLTFactor K
    have hfin : volume B ≠ ⊤ := hB₃.measure_lt_top.ne
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hfin h1
  have hcov : ZLattice.covolume L volume ≤ √|(discr K : ℝ)| := by
    rw [hL, covolume_integerLattice]
    refine mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
  have hprod1 : 0 ≤ ∏ i ∈ Finset.range d, lam i :=
    Finset.prod_nonneg fun i hi ↦ zero_le_one.trans (hlam1 i (Finset.mem_range.1 hi))
  have hlast : lam (d - 1) ≤ 2 ^ d * √|(discr K : ℝ)| := by
    have hle : lam (d - 1) ≤ ∏ i ∈ Finset.range d, lam i := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.2 (Nat.sub_lt hd0 one_pos))]
      refine le_mul_of_one_le_right (zero_le_one.trans (hlam1 _ (Nat.sub_lt hd0 one_pos))) ?_
      exact Finset.one_le_prod₀ fun i hi ↦
        hlam1 i (Finset.mem_range.1 (Finset.mem_of_mem_erase hi))
    calc lam (d - 1) ≤ ∏ i ∈ Finset.range d, lam i := hle
      _ ≤ (∏ i ∈ Finset.range d, lam i) * (volume B).toReal := le_mul_of_one_le_right hprod1 hvol
      _ ≤ 2 ^ d * ZLattice.covolume L volume := hmink
      _ ≤ 2 ^ d * √|(discr K : ℝ)| := mul_le_mul_of_nonneg_left hcov (by positivity)

  obtain ⟨b, hb⟩ := ZLattice.exists_basis_mem_smul_successiveMinimum L hB₀ hB₁ hB₂ hB₃ hB₄
  have hinj : Function.Injective f := fun x y hxy ↦
    RingOfIntegers.coe_injective (mixedEmbedding_injective K hxy)
  set e : 𝓞 K ≃ₗ[ℤ] L := LinearEquiv.ofInjective f hinj with he
  refine ⟨(b.map e.symm).reindex (finCongr hE), fun r ↦ ?_⟩
  set i : Fin (finrank ℝ (mixedSpace K)) := (finCongr hE).symm r with hi
  have hr : ((b.map e.symm).reindex (finCongr hE)) r = e.symm (b i) := by
    rw [Basis.reindex_apply, Basis.map_apply]
  have hfe : mixedEmbedding K (((b.map e.symm).reindex (finCongr hE)) r : K) = (b i : _) := by
    rw [hr]
    exact congrArg Subtype.val (e.apply_symm_apply (b i))
  have hpos : 0 < lam i :=
    ZLattice.successiveMinimum_pos L hB₀ hB₁ hB₂ hB₃ i.isLt
  have hiN : (i : ℕ) < d := by rw [← hE]; exact i.isLt
  have hfac : max 1 ((((i : ℕ) : ℝ) + 1) / 2) ≤ d := by
    have : ((i : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast hiN
    refine max_le (by exact_mod_cast hd0) (by linarith)
  have hlami : lam i ≤ lam (d - 1) :=
    ZLattice.successiveMinimum_le_of_le (by omega) (by rw [hE]; omega) hB₀ hB₁ hB₂
  refine (hmem (by positivity) _ (hfe ▸ hb i)).trans ?_
  calc max 1 ((((i : ℕ) : ℝ) + 1) / 2) * lam i ≤ d * lam (d - 1) :=
        mul_le_mul hfac hlami hpos.le (by positivity)
    _ ≤ d * (2 ^ d * √|(discr K : ℝ)|) := mul_le_mul_of_nonneg_left hlast (by positivity)
    _ = reducedBasisBound K := by rw [reducedBasisBound]; ring

end NumberField

end

end SubspaceVendoredSource93

/- Upstream proof source: DiophantineApproximation.FieldMinima; private names suffixed STV94. -/
section SubspaceVendoredSource94

@[expose] public section

open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace

open scoped Pointwise Topology

namespace NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

theorem linearIndependent_pi [Finite ι] {κ : Type*} {x : κ → ι → K}
    (hx : LinearIndependent ℚ x) : LinearIndependent ℝ (fun k j ↦ mixedEmbedding K (x k j)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set P := Pi.basis fun _ : ι ↦ latticeBasis K
  set Q := Pi.basis fun _ : ι ↦ integralBasis K
  have hc : LinearIndependent ℚ (fun k ↦ Q.equivFun (x k)) :=
    hx.map' Q.equivFun.toLinearMap Q.equivFun.ker
  have hR := (linearIndependent_algebraMap_comp_iff (S := ℝ)).2 hc
  refine LinearIndependent.of_comp P.equivFun.toLinearMap ?_
  convert hR using 1
  ext k ⟨j, r⟩
  simp [P, Q, latticeBasis_repr_apply]

theorem finrank_pi [Fintype ι] : finrank ℝ (ι → mixedSpace K) = finrank ℚ K * Fintype.card ι := by
  rw [Module.finrank_pi_fintype, mixedEmbedding.finrank, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]

end NumberField.mixedEmbedding

namespace NumberField

variable {K : Type*} [Field K] {ι : Type*}

noncomputable def successiveMinimum (Λ : Submodule (𝓞 K) (ι → K))
    (B : Set (ι → mixedSpace K)) (i : ℕ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ ∃ x : Fin (i + 1) → ι → K,
    (∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B) ∧ LinearIndependent K x}

variable {Λ : Submodule (𝓞 K) (ι → K)} {B : Set (ι → mixedSpace K)} {i : ℕ}

theorem successiveMinimum_le {t : ℝ} (ht : 0 < t) {x : Fin (i + 1) → ι → K}
    (hx : ∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B)
    (hind : LinearIndependent K x) : successiveMinimum Λ B i ≤ t :=
  csInf_le ⟨0, fun _ hs ↦ hs.1.le⟩ ⟨ht, x, hx, hind⟩

theorem successiveMinimum_nonneg (Λ : Submodule (𝓞 K) (ι → K)) (B : Set (ι → mixedSpace K))
    (i : ℕ) : 0 ≤ successiveMinimum Λ B i :=
  Real.sInf_nonneg fun _ ht ↦ ht.1.le

variable [NumberField K]

variable (K) in

noncomputable def reducedIntegralBasis : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K) :=
  (exists_basis_house_le K).choose

variable (K) in

noncomputable def integralBasisHouse : ℝ :=
  ⨆ r, house (reducedIntegralBasis K r : K)

theorem house_integralBasis_le (r : Fin (finrank ℚ K)) :
    house (reducedIntegralBasis K r : K) ≤ integralBasisHouse K :=
  le_ciSup (f := fun r ↦ house (reducedIntegralBasis K r : K)) (Set.finite_range _).bddAbove r

theorem apply_integralBasis_le (w : InfinitePlace K) (r : Fin (finrank ℚ K)) :
    w (reducedIntegralBasis K r : K) ≤ integralBasisHouse K := by
  rw [← w.norm_embedding_eq]
  exact (norm_embedding_le_house _ _).trans (house_integralBasis_le r)

variable (K) in

theorem one_le_integralBasisHouse : 1 ≤ integralBasisHouse K := by
  have r : Fin (finrank ℚ K) := ⟨0, finrank_pos⟩
  refine le_trans ?_ (house_integralBasis_le r)
  refine one_le_house_of_isIntegral (reducedIntegralBasis K r).isIntegral_coe ?_
  exact_mod_cast (reducedIntegralBasis K).ne_zero r

private noncomputable def embedQ_STV94 : (ι → K) →ₗ[ℚ] (ι → mixedSpace K) :=
  LinearMap.pi fun j ↦ (mixedEmbedding K).toRatAlgHom.toLinearMap ∘ₗ LinearMap.proj j

private theorem embedQ_apply_STV94 (x : ι → K) :
    (embedQ_STV94 x : ι → mixedSpace K) = fun j ↦ mixedEmbedding K (x j) := rfl

private theorem exists_linearIndependent_comp_STV94 {m : ℕ} {u : Fin (finrank ℚ K * m) → ι → K}
    (h : LinearIndependent ℝ (fun k j ↦ mixedEmbedding K (u k j))) :
    ∃ s : Fin m → Fin (finrank ℚ K * m), LinearIndependent K (u ∘ s) ∧
      ∀ j, (s j).val ≤ finrank ℚ K * j.val := by
  have h' : LinearIndependent ℝ (embedQ_STV94 ∘ u) := by
    have : (embedQ_STV94 ∘ u : Fin _ → ι → mixedSpace K) = fun k j ↦ mixedEmbedding K (u k j) :=
      _root_.funext fun k ↦ embedQ_apply_STV94 (u k)
    rw [this]
    exact h
  exact LinearIndependent.exists_linearIndependent_comp_finrank_mul (F := ℚ) (E := ℝ) (K := K)
    (V := ι → K) (W := ι → mixedSpace K) embedQ_STV94 h'

section Lattice

variable [Fintype ι]

open scoped Classical in

private theorem exists_extraction_STV94 (Λ : Submodule (𝓞 K) (ι → K)) [DiscreteTopology Λ.mixedImage]
    [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) :
    ∃ y : Fin (Fintype.card ι) → ι → K, LinearIndependent K y ∧ ∀ k, y k ∈ Λ ∧
      gauge B (fun j ↦ mixedEmbedding K (y k j)) ≤
        ZLattice.successiveMinimum Λ.mixedImage B (finrank ℚ K * k) := by
  obtain ⟨v, hvL, hvind, hvg⟩ :=
    ZLattice.exists_linearIndependent_gauge_eq_successiveMinimum Λ.mixedImage hB₀ hB₁ hB₂ hB₃
  have hdim : finrank ℝ (ι → mixedSpace K) = finrank ℚ K * Fintype.card ι :=
    mixedEmbedding.finrank_pi
  choose u huΛ hu using fun j ↦ Submodule.mem_mixedImage.1 (hvL j)
  set u' : Fin (finrank ℚ K * Fintype.card ι) → ι → K := fun j ↦ u (Fin.cast hdim.symm j)
  have hu' : LinearIndependent ℝ (fun k j ↦ mixedEmbedding K (u' k j)) := by
    have : (fun k j ↦ mixedEmbedding K (u' k j)) = v ∘ Fin.cast hdim.symm := by
      ext j : 1
      simp only [Function.comp_apply, u', hu]
    rw [this]
    exact hvind.comp _ (Fin.cast_injective _)
  obtain ⟨s, hsind, hsle⟩ := exists_linearIndependent_comp_STV94 hu'
  refine ⟨u' ∘ s, hsind, fun k ↦ ⟨huΛ _, ?_⟩⟩
  have hk : finrank ℚ K * k < finrank ℝ (ι → mixedSpace K) := by
    rw [hdim]
    exact Nat.mul_lt_mul_of_pos_left k.isLt Module.finrank_pos
  calc gauge B (fun j ↦ mixedEmbedding K ((u' ∘ s) k j))
      = ZLattice.successiveMinimum Λ.mixedImage B (Fin.cast hdim.symm (s k)) := by
        rw [← hvg, ← hu]; rfl
    _ ≤ ZLattice.successiveMinimum Λ.mixedImage B (finrank ℚ K * k) :=
        ZLattice.successiveMinimum_le_of_le (by simpa using hsle k) hk hB₀ hB₁ hB₂

open scoped Classical in

private theorem exists_mem_admissible_STV94 (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hi : i < Fintype.card ι) :
    ∃ t : ℝ, 0 < t ∧ ∃ x : Fin (i + 1) → ι → K,
      (∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B) ∧ LinearIndependent K x := by
  have h₀ : B ∈ 𝓝 (0 : ι → mixedSpace K) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  obtain ⟨y, hyind, hy⟩ := exists_extraction_STV94 Λ hB₀ hB₁ hB₂ hB₃
  set x : Fin (i + 1) → ι → K := fun k ↦ y (Fin.castLE hi k)
  set t : ℝ := 1 + ∑ k, gauge B (fun j ↦ mixedEmbedding K (x k j))
  have hlt : ∀ k, gauge B (fun j ↦ mixedEmbedding K (x k j)) < t := fun k ↦ by
    have : gauge B (fun j ↦ mixedEmbedding K (x k j)) ≤
        ∑ k, gauge B (fun j ↦ mixedEmbedding K (x k j)) :=
      Finset.single_le_sum (f := fun k ↦ gauge B (fun j ↦ mixedEmbedding K (x k j)))
        (fun k _ ↦ gauge_nonneg _) (Finset.mem_univ k)
    linarith
  refine ⟨t, ?_, x, fun k ↦ ⟨(hy _).1, mem_smul_of_gauge_lt hB₀ h₀ (hlt k)⟩, ?_⟩
  · have : (0 : ℝ) ≤ ∑ k, gauge B (fun j ↦ mixedEmbedding K (x k j)) :=
      Finset.sum_nonneg fun k _ ↦ gauge_nonneg _
    linarith
  · exact hyind.comp _ (Fin.castLE_injective hi)

open scoped Classical in

theorem le_successiveMinimum (Λ : Submodule (𝓞 K) (ι → K)) [DiscreteTopology Λ.mixedImage]
    [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) (hi : i < Fintype.card ι)
    {c : ℝ} (H : ∀ t : ℝ, 0 < t → ∀ x : Fin (i + 1) → ι → K,
      (∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B) → LinearIndependent K x →
        c ≤ t) :
    c ≤ successiveMinimum Λ B i :=
  le_csInf (exists_mem_admissible_STV94 Λ hB₀ hB₁ hB₂ hB₃ hi) fun _ ht ↦
    H _ ht.1 _ ht.2.choose_spec.1 ht.2.choose_spec.2

open scoped Classical in

theorem successiveMinimum_le_of_le (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    {j : ℕ} (hij : i ≤ j) (hj : j < Fintype.card ι) :
    successiveMinimum Λ B i ≤ successiveMinimum Λ B j := by
  refine le_successiveMinimum Λ hB₀ hB₁ hB₂ hB₃ hj fun t ht x hx hind ↦ ?_
  have hle : i + 1 ≤ j + 1 := by omega
  exact successiveMinimum_le ht (x := fun k ↦ x (k.castLE hle)) (fun k ↦ hx _)
    (hind.comp _ (Fin.castLE_injective hle))

open scoped Classical in

theorem successiveMinimum_mixedImage_le (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hi : i < Fintype.card ι) :
    ZLattice.successiveMinimum Λ.mixedImage B i ≤ successiveMinimum Λ B i := by
  refine le_successiveMinimum Λ hB₀ hB₁ hB₂ hB₃ hi fun t ht x hx hind ↦ ?_
  exact ZLattice.successiveMinimum_le ht (v := fun k j ↦ mixedEmbedding K (x k j))
    (fun k ↦ ⟨(hx k).2, Submodule.mem_mixedImage.2 ⟨x k, (hx k).1, rfl⟩⟩)
    (mixedEmbedding.linearIndependent_pi (hind.restrict_scalars' ℚ))

open scoped Classical in

theorem successiveMinimum_pos (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hi : i < Fintype.card ι) : 0 < successiveMinimum Λ B i := by
  have hi' : i < finrank ℝ (ι → mixedSpace K) := by
    rw [mixedEmbedding.finrank_pi]
    nlinarith [Module.finrank_pos (R := ℚ) (M := K)]
  exact (ZLattice.successiveMinimum_pos Λ.mixedImage hB₀ hB₁ hB₂ hB₃ hi').trans_le
    (successiveMinimum_mixedImage_le Λ hB₀ hB₁ hB₂ hB₃ hi)

open scoped Classical in

theorem successiveMinimum_le_successiveMinimum_mixedImage (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hi : i < Fintype.card ι) :
    successiveMinimum Λ B i ≤ ZLattice.successiveMinimum Λ.mixedImage B (finrank ℚ K * i) := by
  have h₀ : B ∈ 𝓝 (0 : ι → mixedSpace K) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  obtain ⟨y, hyind, hy⟩ := exists_extraction_STV94 Λ hB₀ hB₁ hB₂ hB₃
  have hdi : finrank ℚ K * i < finrank ℝ (ι → mixedSpace K) := by
    rw [mixedEmbedding.finrank_pi]
    exact Nat.mul_lt_mul_of_pos_left hi Module.finrank_pos
  refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
  have htpos : 0 < t := (ZLattice.successiveMinimum_pos Λ.mixedImage hB₀ hB₁ hB₂ hB₃ hdi).trans ht
  refine successiveMinimum_le htpos (x := fun k ↦ y (Fin.castLE hi k)) (fun k ↦ ⟨(hy _).1, ?_⟩)
    (hyind.comp _ (Fin.castLE_injective hi))
  refine mem_smul_of_gauge_lt hB₀ h₀ (lt_of_le_of_lt ((hy _).2.trans ?_) ht)
  refine ZLattice.successiveMinimum_le_of_le ?_ hdi hB₀ hB₁ hB₂
  have : (Fin.castLE hi k : ℕ) ≤ i := by simpa using Nat.lt_succ_iff.1 k.isLt
  exact Nat.mul_le_mul_left _ this

open scoped Classical in

theorem successiveMinimum_mixedImage_le_mul (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hBbal : ∀ z ∈ B, ∀ a : mixedSpace K, (∀ w, normAtPlace w a ≤ 1) →
      (fun j ↦ a * z j) ∈ B) (hi : i < Fintype.card ι) :
    ZLattice.successiveMinimum Λ.mixedImage B (finrank ℚ K * (i + 1) - 1) ≤
      integralBasisHouse K * successiveMinimum Λ B i := by
  set c := integralBasisHouse K with hc
  have hc0 : 0 < c := zero_lt_one.trans_le (one_le_integralBasisHouse K)
  rw [← div_le_iff₀' hc0]
  refine le_successiveMinimum Λ hB₀ hB₁ hB₂ hB₃ hi fun t ht x hx hind ↦ ?_
  rw [div_le_iff₀' hc0]
  set ω := (reducedIntegralBasis K).localizationLocalization ℚ (nonZeroDivisors ℤ) K
  set y : Fin (finrank ℚ K) × Fin (i + 1) → ι → K := fun p ↦ ω p.1 • x p.2
  have hyind : LinearIndependent ℚ y := linearIndependent_smul ω.linearIndependent hind
  have hcard : Fintype.card (Fin (finrank ℚ K * (i + 1) - 1 + 1)) =
      Fintype.card (Fin (finrank ℚ K) × Fin (i + 1)) := by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have : 1 ≤ finrank ℚ K * (i + 1) := Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero Module.finrank_pos.ne' (Nat.succ_ne_zero i))
    omega
  set e := Fintype.equivOfCardEq hcard
  refine ZLattice.successiveMinimum_le (mul_pos hc0 ht)
    (v := fun m j ↦ mixedEmbedding K (y (e m) j)) (fun m ↦ ⟨?_, ?_⟩)
    ((mixedEmbedding.linearIndependent_pi hyind).comp _ e.injective)
  · obtain ⟨z, hz, hzx⟩ := (hx (e m).2).2
    set a : mixedSpace K := c⁻¹ • mixedEmbedding K (ω (e m).1)
    have ha : ∀ w, normAtPlace w a ≤ 1 := fun w ↦ by
      rw [normAtPlace_smul, normAtPlace_apply, abs_of_pos (inv_pos.2 hc0), inv_mul_le_one₀ hc0]
      rw [Basis.localizationLocalization_apply]
      exact apply_integralBasis_le w _
    have heq : (fun j ↦ mixedEmbedding K (y (e m) j)) = (c * t) • fun j ↦ a * z j := by
      ext1 j
      have hzj := congrFun hzx j
      simp only [Pi.smul_apply] at hzj
      simp only [y, a, Pi.smul_apply, smul_eq_mul, map_mul, ← hzj, smul_mul_assoc, mul_smul_comm,
        smul_smul]
      rw [mul_comm c t, mul_assoc, mul_inv_cancel₀ hc0.ne', mul_one]
    rw [heq]
    exact Set.smul_mem_smul_set (hBbal z hz a ha)
  · refine Submodule.mem_mixedImage.2 ⟨y (e m), ?_, rfl⟩
    have : y (e m) = (reducedIntegralBasis K (e m).1) • x (e m).2 := by
      simp only [y, ω, Basis.localizationLocalization_apply, algebraMap_smul]
    rw [this]
    exact Λ.smul_mem _ (hx _).1

omit [Fintype ι] in
open scoped Classical in

theorem finite_setOf_mem_of_isBounded [Finite ι] (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] (hB₃ : Bornology.IsBounded B) :
    {x : ι → K | x ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ B}.Finite := by
  have : Fintype ι := Fintype.ofFinite ι
  have hfin : (B ∩ (Λ.mixedImage : Set (ι → mixedSpace K))).Finite := by
    refine Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hB₃ ?_
    have : DiscreteTopology Λ.mixedImage.toAddSubgroup :=
      inferInstanceAs (DiscreteTopology Λ.mixedImage)
    rw [← Submodule.coe_toAddSubgroup]
    exact AddSubgroup.isClosed_of_discreteTopology
  refine (hfin.preimage ?_).subset fun x hx ↦ ⟨hx.2, Submodule.mem_mixedImage.2 ⟨x, hx.1, rfl⟩⟩
  intro x _ y _ hxy
  funext j
  exact mixedEmbedding_injective K (congrFun hxy j)

open scoped Classical in

private theorem exists_mem_smul_successiveMinimum_STV94 (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hB₄ : IsClosed B) (hi : i < Fintype.card ι) :
    ∃ x : Fin (i + 1) → ι → K, LinearIndependent K x ∧ ∀ k, x k ∈ Λ ∧
      (fun j ↦ mixedEmbedding K (x k j)) ∈ successiveMinimum Λ B i • B := by
  set m := successiveMinimum Λ B i with hmdef
  have hm : 0 < m := successiveMinimum_pos Λ hB₀ hB₁ hB₂ hB₃ hi
  have h₀ : B ∈ 𝓝 (0 : ι → mixedSpace K) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  have hbal : Balanced ℝ B := (balanced_iff_neg_mem hB₀).2 fun x hx ↦ hB₁ x hx
  have hne : {t : ℝ | 0 < t ∧ ∃ x : Fin (i+1) → ι → K,
      (∀ k,x k∈Λ ∧ (fun j=>mixedEmbedding K (x k j))∈t • B) ∧ LinearIndependent K x}.Nonempty :=
    exists_mem_admissible_STV94 Λ hB₀ hB₁ hB₂ hB₃ hi
  set T := m + 1
  have hmono : ∀ {t : ℝ}, 0 < t → t ≤ T → t • B ⊆ T • B := fun ht htT ↦
    hbal.smul_mono (by rw [Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (by linarith)]; exact htT)
  set F := {x : ι → K | x ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ T • B}
  set S : Set (Fin (i + 1) → ι → K) := {x | (∀ k, x k ∈ F) ∧ LinearIndependent K x}
  have hSfin : S.Finite :=
    (Set.Finite.pi fun _ ↦ finite_setOf_mem_of_isBounded Λ (hB₃.smul₀ T)).subset fun x hx ↦
      Set.mem_univ_pi.2 hx.1
  set g : (Fin (i + 1) → ι → K) → ℝ := fun x ↦
    Finset.univ.sup' Finset.univ_nonempty fun k ↦ gauge B (fun j ↦ mixedEmbedding K (x k j))
  have hSne : S.Nonempty := by
    obtain ⟨t₀, ⟨ht₀, y, hy, hyind⟩, ht₀T⟩ := exists_lt_of_csInf_lt hne (lt_add_one m)
    exact ⟨y, fun k ↦ ⟨(hy k).1, hmono ht₀ ht₀T.le (hy k).2⟩, hyind⟩
  obtain ⟨x, hxS, hxmin⟩ := Set.exists_min_image S g hSfin hSne
  have hgx : g x ≤ m := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t, ⟨ht, y, hy, hyind⟩, htlt⟩ :=
      exists_lt_of_csInf_lt hne (lt_min hcon (lt_add_one m))
    have hyS : y ∈ S :=
      ⟨fun k ↦ ⟨(hy k).1, hmono ht (htlt.le.trans (min_le_right _ _)) (hy k).2⟩, hyind⟩
    have hgy : g y ≤ t := Finset.sup'_le _ _ fun k _ ↦ gauge_le_of_mem ht.le (hy k).2
    linarith [hxmin y hyS, min_le_left (g x) T]
  refine ⟨x, hxS.2, fun k ↦ ⟨(hxS.1 k).1, ?_⟩⟩
  rw [← gauge_le_iff_mem_smul hB₀ hB₄ h₀ hm]
  exact (Finset.le_sup' (fun k ↦ gauge B (fun j ↦ mixedEmbedding K (x k j)))
    (Finset.mem_univ k)).trans hgx

open scoped Classical in

theorem exists_linearIndependent_mem_smul_successiveMinimum (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hB₄ : IsClosed B) :
    ∃ x : Fin (Fintype.card ι) → ι → K, LinearIndependent K x ∧ ∀ k, x k ∈ Λ ∧
      (fun j ↦ mixedEmbedding K (x k j)) ∈ successiveMinimum Λ B k • B := by
  suffices H : ∀ m ≤ Fintype.card ι, ∃ x : Fin m → ι → K, LinearIndependent K x ∧
      ∀ k : Fin m, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ successiveMinimum Λ B k • B from
    H _ le_rfl
  intro m
  induction m with
  | zero => exact fun _ ↦ ⟨Fin.elim0, linearIndependent_empty_type, fun k ↦ k.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨x, hxind, hx⟩ := ih (by omega)
    obtain ⟨y, hyind, hy⟩ :=
      exists_mem_smul_successiveMinimum_STV94 (i := m) Λ hB₀ hB₁ hB₂ hB₃ hB₄ (by omega)
    have hex : ∃ j, y j ∉ Submodule.span K (Set.range x) := by
      by_contra hcon
      push Not at hcon
      have hle : Submodule.span K (Set.range y) ≤ Submodule.span K (Set.range x) :=
        Submodule.span_le.2 (Set.range_subset_iff.2 hcon)
      have h1 := Submodule.finrank_mono hle
      rw [finrank_span_eq_card hyind, Fintype.card_fin] at h1
      have h2 : finrank K (Submodule.span K (Set.range x)) ≤ Fintype.card (Fin m) :=
        finrank_range_le_card (R := K) x
      rw [Fintype.card_fin] at h2
      omega
    obtain ⟨j, hj⟩ := hex
    refine ⟨Fin.snoc x (y j), linearIndependent_finSnoc.2 ⟨hxind, hj⟩, Fin.lastCases ?_ fun k ↦ ?_⟩
    · simpa using hy j
    · simpa using hx k

end Lattice

end NumberField

end

end SubspaceVendoredSource94

/- Upstream proof source: DiophantineApproximation.FieldMinkowski; private names suffixed STV95. -/
section SubspaceVendoredSource95

@[expose] public section

open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace MeasureTheory

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
  {B : Set (ι → mixedSpace K)}

section Minkowski

private theorem prod_range_mul_le_prod_pow_STV95 {f g : ℕ → ℝ} (hf0 : ∀ i, 0 ≤ f i)
    (hg0 : ∀ j, 0 ≤ g j) (d : ℕ) :
    ∀ k, (∀ j r, j < k → r < d → f (d * j + r) ≤ g j) →
      ∏ i ∈ Finset.range (d * k), f i ≤ ∏ j ∈ Finset.range k, g j ^ d := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro h
    rw [Nat.mul_succ, Finset.prod_range_add, Finset.prod_range_succ]
    refine mul_le_mul (ih fun j r hj hr ↦ h j r (by omega) hr) ?_
      (Finset.prod_nonneg fun i _ ↦ hf0 _) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hg0 j) d)
    calc ∏ r ∈ Finset.range d, f (d * k + r) ≤ ∏ _r ∈ Finset.range d, g k :=
          Finset.prod_le_prod₀ (fun r _ ↦ hf0 _) fun r hr ↦
            h k r (by omega) (Finset.mem_range.1 hr)
      _ = g k ^ d := by rw [Finset.prod_const, Finset.card_range]

open scoped Classical in

private theorem zlattice_successiveMinimum_nonneg_STV95 (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (i : ℕ) : 0 ≤ ZLattice.successiveMinimum Λ.mixedImage B i := by
  rcases lt_or_ge i (finrank ℝ (ι → mixedSpace K)) with h | h
  · exact (ZLattice.successiveMinimum_pos Λ.mixedImage hB₀ hB₁ hB₂ hB₃ h).le
  · exact (ZLattice.successiveMinimum_eq_zero_of_le Λ.mixedImage B h).ge

open scoped Classical in

theorem prod_successiveMinimum_pow_mul_measure_le (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage]
    (μ : Measure (ι → mixedSpace K)) [μ.IsAddHaarMeasure] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) :
    (∏ i ∈ Finset.range (Fintype.card ι), successiveMinimum Λ B i) ^ finrank ℚ K *
        (μ B).toReal ≤
      2 ^ (finrank ℚ K * Fintype.card ι) * ZLattice.covolume Λ.mixedImage μ := by
  have hdim : finrank ℝ (ι → mixedSpace K) = finrank ℚ K * Fintype.card ι :=
    mixedEmbedding.finrank_pi
  have hAH := ZLattice.prod_successiveMinimum_mul_measure_le Λ.mixedImage μ hB₀ hB₁ hB₂ hB₃
  rw [hdim] at hAH
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg) hAH
  rw [← Finset.prod_pow]
  refine le_trans ?_ (Finset.prod_pow_le_prod_range
    (f := ZLattice.successiveMinimum Λ.mixedImage B) (N := finrank ℚ K * Fintype.card ι)
    (zlattice_successiveMinimum_nonneg_STV95 Λ hB₀ hB₁ hB₂ hB₃)
    (fun i j hij hj ↦ ZLattice.successiveMinimum_le_of_le hij (hdim ▸ hj) hB₀ hB₁ hB₂)
    (finrank ℚ K) (Fintype.card ι) le_rfl)
  exact Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (successiveMinimum_nonneg _ _ _) _)
    fun i hi ↦ pow_le_pow_left₀ (successiveMinimum_nonneg _ _ _)
      (successiveMinimum_le_successiveMinimum_mixedImage Λ hB₀ hB₁ hB₂ hB₃
        (Finset.mem_range.1 hi)) _

open scoped Classical in

theorem covolume_le_prod_successiveMinimum_pow_mul_measure (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage]
    (μ : Measure (ι → mixedSpace K)) [μ.IsAddHaarMeasure] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hBbal : ∀ z ∈ B, ∀ a : mixedSpace K, (∀ w, normAtPlace w a ≤ 1) →
      (fun j ↦ a * z j) ∈ B) :
    2 ^ (finrank ℚ K * Fintype.card ι) / (finrank ℚ K * Fintype.card ι).factorial *
        ZLattice.covolume Λ.mixedImage μ ≤
      integralBasisHouse K ^ (finrank ℚ K * Fintype.card ι) *
        (∏ i ∈ Finset.range (Fintype.card ι), successiveMinimum Λ B i) ^ finrank ℚ K *
          (μ B).toReal := by
  have hdim : finrank ℝ (ι → mixedSpace K) = finrank ℚ K * Fintype.card ι :=
    mixedEmbedding.finrank_pi
  set c := integralBasisHouse K
  have hc0 : 0 ≤ c := zero_le_one.trans (one_le_integralBasisHouse K)
  have hAH := ZLattice.covolume_le_prod_successiveMinimum_mul_measure Λ.mixedImage μ hB₀ hB₁ hB₂
    hB₃
  rw [hdim] at hAH
  refine hAH.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
  calc ∏ i ∈ Finset.range (finrank ℚ K * Fintype.card ι),
        ZLattice.successiveMinimum Λ.mixedImage B i
      ≤ ∏ j ∈ Finset.range (Fintype.card ι), (c * successiveMinimum Λ B j) ^ finrank ℚ K := by
        refine prod_range_mul_le_prod_pow_STV95 (zlattice_successiveMinimum_nonneg_STV95 Λ hB₀ hB₁ hB₂ hB₃)
          (fun j ↦ mul_nonneg hc0 (successiveMinimum_nonneg _ _ _)) _ _ fun j r hj hr ↦ ?_
        refine le_trans ?_ (successiveMinimum_mixedImage_le_mul Λ hB₀ hB₁ hB₂ hB₃ hBbal hj)
        refine ZLattice.successiveMinimum_le_of_le ?_ ?_ hB₀ hB₁ hB₂
        · rw [Nat.mul_succ]; omega
        · rw [hdim]
          exact lt_of_lt_of_le (Nat.sub_lt (Nat.mul_pos Module.finrank_pos j.succ_pos) one_pos)
            (Nat.mul_le_mul_left _ hj)
    _ = c ^ (finrank ℚ K * Fintype.card ι) *
          (∏ i ∈ Finset.range (Fintype.card ι), successiveMinimum Λ B i) ^ finrank ℚ K := by
        rw [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
          mul_pow, ← pow_mul, mul_comm (Fintype.card ι)]

end Minkowski

section Approximation

open scoped Classical in

theorem prod_successiveMinimum_approx_le {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    (∏ i ∈ Finset.range (Fintype.card ι),
        successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i) ^ finrank ℚ K ≤
      2 ^ (finrank ℚ K * Fintype.card ι) *
        (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι) /
          approxConst Sfin L * Q ^ (-approxWeight Sfin c) := by
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  have hup := prod_successiveMinimum_pow_mul_measure_le (approxModule Sfin L c Q) volume
    (convex_approxBody L c Q) (fun x hx ↦ neg_mem_approxBody hx)
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ)⟩
    (isBounded_approxBody hLInf c Q)
  have hratio := le_volume_div_covolume hLInf hLFin c hQ
  set V := (volume (approxBody L c Q)).toReal
  set C := ZLattice.covolume (approxLattice Sfin L c Q)
  set P := ∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι
  have hC : 0 < C := ZLattice.covolume_pos _ _
  have hP : 0 < P := Finset.prod_pos fun v _ ↦ pow_pos (zero_lt_one.trans v.one_lt_absNorm) _
  have hA := approxConst_pos hLInf hLFin
  have hQw : 0 < Q ^ approxWeight Sfin c := Real.rpow_pos_of_pos hQ _
  have hV : 0 < V := by
    have : 0 < approxConst Sfin L * P⁻¹ * Q ^ approxWeight Sfin c := by positivity
    exact (div_pos_iff_of_pos_right hC).1 (this.trans_le hratio)
  rw [Real.rpow_neg hQ.le]
  have h1 : (∏ i ∈ Finset.range (Fintype.card ι),
      successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i) ^ finrank ℚ K ≤
        2 ^ (finrank ℚ K * Fintype.card ι) * C / V := (le_div_iff₀ hV).2 hup
  refine h1.trans ?_
  have h2 : C / V ≤ (approxConst Sfin L * P⁻¹ * Q ^ approxWeight Sfin c)⁻¹ := by
    rw [← inv_div]
    exact inv_anti₀ (by positivity) hratio
  calc 2 ^ (finrank ℚ K * Fintype.card ι) * C / V
      = 2 ^ (finrank ℚ K * Fintype.card ι) * (C / V) := by ring
    _ ≤ 2 ^ (finrank ℚ K * Fintype.card ι) *
        (approxConst Sfin L * P⁻¹ * Q ^ approxWeight Sfin c)⁻¹ :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by field_simp

open scoped Classical in

theorem le_prod_successiveMinimum_approx {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    2 ^ (finrank ℚ K * Fintype.card ι) / ((finrank ℚ K * Fintype.card ι).factorial *
        integralBasisHouse K ^ (finrank ℚ K * Fintype.card ι) * approxConst Sfin L) *
        Q ^ (-approxWeight Sfin c) ≤
      (∏ i ∈ Finset.range (Fintype.card ι),
        successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i) ^ finrank ℚ K := by
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  have hlow := covolume_le_prod_successiveMinimum_pow_mul_measure (approxModule Sfin L c Q) volume
    (convex_approxBody L c Q) (fun x hx ↦ neg_mem_approxBody hx)
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ)⟩
    (isBounded_approxBody hLInf c Q) fun z hz a ha ↦ mul_mem_approxBody hz ha
  have hratio := volume_div_covolume_le hLInf hLFin c hQ
  set V := (volume (approxBody L c Q)).toReal
  set C := ZLattice.covolume (approxLattice Sfin L c Q)
  set D := finrank ℚ K * Fintype.card ι
  set h := integralBasisHouse K
  set M := (∏ i ∈ Finset.range (Fintype.card ι),
    successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i) ^ finrank ℚ K
  have hC : 0 < C := ZLattice.covolume_pos _ _
  have hA := approxConst_pos hLInf hLFin
  have hQw : 0 < Q ^ approxWeight Sfin c := Real.rpow_pos_of_pos hQ _
  have hh : 0 < h := zero_lt_one.trans_le (one_le_integralBasisHouse K)
  have hDf : (0 : ℝ) < D.factorial := by exact_mod_cast D.factorial_pos
  have hM : 0 ≤ M := pow_nonneg (Finset.prod_nonneg fun i _ ↦ successiveMinimum_nonneg _ _ _) _
  rw [Real.rpow_neg hQ.le]
  have hV' : V ≤ approxConst Sfin L * Q ^ approxWeight Sfin c * C := (div_le_iff₀ hC).1 hratio
  have key : 2 ^ D / D.factorial * C ≤
      h ^ D * M * (approxConst Sfin L * Q ^ approxWeight Sfin c * C) :=
    hlow.trans (mul_le_mul_of_nonneg_left hV' (by positivity))
  rw [div_mul_eq_mul_div, div_le_iff₀ hDf] at key
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hkey : 2 ^ D * C ≤
      (h ^ D * M * (approxConst Sfin L * Q ^ approxWeight Sfin c) * D.factorial) * C := by
    nlinarith
  have hkey' := le_of_mul_le_mul_right hkey hC
  calc 2 ^ D * (Q ^ approxWeight Sfin c)⁻¹
      ≤ (h ^ D * M * (approxConst Sfin L * Q ^ approxWeight Sfin c) * D.factorial) *
          (Q ^ approxWeight Sfin c)⁻¹ :=
        mul_le_mul_of_nonneg_right hkey' (by positivity)
    _ = M * (D.factorial * h ^ D * approxConst Sfin L) := by field_simp

end Approximation

section Tests

end Tests

end NumberField

end

end SubspaceVendoredSource95

/- Upstream proof source: DiophantineApproximation.ApproximationRank; private names suffixed STV96. -/
section SubspaceVendoredSource96

@[expose] public section

open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Filter

open scoped Pointwise

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

def approxSpan (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : Submodule K (ι → K) :=
  Submodule.span K (approxDomain Sfin L c Q)

variable [Fintype ι]

section Minima

variable {B : Set (ι → mixedSpace K)} {i : ℕ}

open scoped Classical in

theorem successiveMinimum_le_one_iff (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hB₄ : IsClosed B) (hi : i < Fintype.card ι) :
    successiveMinimum Λ B i ≤ 1 ↔
      i < finrank K (Submodule.span K {x | x ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ B}) := by
  set S := {x : ι → K | x ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ B}
  have hbal : Balanced ℝ B := (balanced_iff_neg_mem hB₀).2 fun x hx ↦ hB₁ x hx
  constructor
  · intro h
    obtain ⟨x, hxind, hx⟩ :=
      exists_linearIndependent_mem_smul_successiveMinimum Λ hB₀ hB₁ hB₂ hB₃ hB₄
    have hle : i + 1 ≤ Fintype.card ι := hi
    have hyS : ∀ k : Fin (i + 1), x (Fin.castLE hle k) ∈ S := by
      intro k
      refine ⟨(hx _).1, ?_⟩
      have hk : ((Fin.castLE hle k : Fin (Fintype.card ι)) : ℕ) ≤ i := by
        simp only [Fin.val_castLE]; omega
      have hmk := successiveMinimum_le_of_le Λ hB₀ hB₁ hB₂ hB₃ hk hi
      have hpos := successiveMinimum_pos Λ hB₀ hB₁ hB₂ hB₃ (Fin.castLE hle k).isLt
      obtain ⟨b, hb, hbz⟩ := Set.mem_smul_set.1 (hx (Fin.castLE hle k)).2
      rw [← hbz]
      exact hbal.smul_mem (by rw [Real.norm_of_nonneg hpos.le]; exact hmk.trans h) hb
    have h1 := Submodule.finrank_mono
      (Submodule.span_mono (Set.range_subset_iff.2 hyS) :
        Submodule.span K (Set.range (x ∘ Fin.castLE hle)) ≤
          Submodule.span K S)
    rw [finrank_span_eq_card (hxind.comp _ (Fin.castLE_injective hle)), Fintype.card_fin] at h1
    omega
  · intro h
    obtain ⟨f, hfS, -, hfind⟩ := Submodule.exists_fun_fin_finrank_span_eq K S
    have hle : i + 1 ≤ finrank K (Submodule.span K S) := h
    refine successiveMinimum_le one_pos (x := fun k ↦ f (Fin.castLE hle k)) (fun k ↦ ?_)
      (hfind.comp _ (Fin.castLE_injective hle))
    exact ⟨(hfS _).1, by rw [one_smul]; exact (hfS _).2⟩

open scoped Classical in

theorem span_setOf_mem_eq_span_image (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hB₄ : IsClosed B) {x : Fin (Fintype.card ι) → ι → K} (hxind : LinearIndependent K x)
    (hx : ∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ successiveMinimum Λ B k • B) :
    Submodule.span K {y | y ∈ Λ ∧ (fun j ↦ mixedEmbedding K (y j)) ∈ B} =
      Submodule.span K (x '' {k | successiveMinimum Λ B k ≤ 1}) := by
  set S := {y : ι → K | y ∈ Λ ∧ (fun j ↦ mixedEmbedding K (y j)) ∈ B}
  have hbal : Balanced ℝ B := (balanced_iff_neg_mem hB₀).2 fun x hx ↦ hB₁ x hx
  have hsub : x '' {k | successiveMinimum Λ B k ≤ 1} ⊆ S := by
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨(hx k).1, ?_⟩
    have hpos := successiveMinimum_pos Λ hB₀ hB₁ hB₂ hB₃ k.isLt
    obtain ⟨b, hb, hbz⟩ := Set.mem_smul_set.1 (hx k).2
    rw [← hbz]
    exact hbal.smul_mem (by rw [Real.norm_of_nonneg hpos.le]; exact hk) hb
  refine le_antisymm ?_ (Submodule.span_mono hsub)
  set r := finrank K (Submodule.span K S)
  have hr : r ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans (finrank_fintype_fun_eq_card K).le
  set y : Fin r → ι → K := x ∘ Fin.castLE hr
  have hy : ∀ k, y k ∈ x '' {k | successiveMinimum Λ B k ≤ 1} := fun k ↦
    ⟨Fin.castLE hr k, (successiveMinimum_le_one_iff Λ hB₀ hB₁ hB₂ hB₃ hB₄
      (Fin.castLE hr k).isLt).2 (by rw [Fin.val_castLE]; exact k.isLt), rfl⟩
  have hyS : Submodule.span K (Set.range y) ≤ Submodule.span K S :=
    Submodule.span_mono ((Set.range_subset_iff.2 hy).trans hsub)
  have heq : Submodule.span K (Set.range y) = Submodule.span K S :=
    Submodule.eq_of_le_of_finrank_eq hyS (by
      rw [finrank_span_eq_card (hxind.comp _ (Fin.castLE_injective hr)), Fintype.card_fin])
  rw [← heq]
  exact Submodule.span_mono (Set.range_subset_iff.2 hy)

end Minima

section Approximation

variable {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}

open scoped Classical in

theorem successiveMinimum_approx_le_one_iff
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) {i : ℕ} (hi : i < Fintype.card ι) :
    successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i ≤ 1 ↔
      i < finrank K (approxSpan Sfin L c Q) := by
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  rw [approxSpan, approxDomain_eq Sfin L c hQ.le]
  exact successiveMinimum_le_one_iff _ (convex_approxBody L c Q)
    (fun x hx ↦ neg_mem_approxBody hx)
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ)⟩
    (isBounded_approxBody hLInf c Q) (isClosed_approxBody L c Q) hi

open scoped Classical in

theorem approxSpan_eq_span_image (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) {x : Fin (Fintype.card ι) → ι → K} (hxind : LinearIndependent K x)
    (hx : ∀ k, x k ∈ approxModule Sfin L c Q ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈
      successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k • approxBody L c Q) :
    approxSpan Sfin L c Q = Submodule.span K
      (x '' {k | successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k ≤ 1}) := by
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  rw [approxSpan, approxDomain_eq Sfin L c hQ.le]
  exact span_setOf_mem_eq_span_image _ (convex_approxBody L c Q)
    (fun x hx ↦ neg_mem_approxBody hx)
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ)⟩
    (isBounded_approxBody hLInf c Q) (isClosed_approxBody L c Q) hxind hx

open scoped Classical in

theorem le_successiveMinimum_approx_pow [Nonempty ι]
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    2 ^ (finrank ℚ K * Fintype.card ι) / ((finrank ℚ K * Fintype.card ι).factorial *
        integralBasisHouse K ^ (finrank ℚ K * Fintype.card ι) * approxConst Sfin L) *
        Q ^ (-approxWeight Sfin c) ≤
      successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (Fintype.card ι - 1) ^
        (finrank ℚ K * Fintype.card ι) := by
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  refine (le_prod_successiveMinimum_approx hLInf hLFin c hQ).trans ?_
  rw [mul_comm, pow_mul]
  refine pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦ successiveMinimum_nonneg _ _ _) ?_ _
  have hn : Fintype.card ι - 1 < Fintype.card ι := Nat.sub_lt Fintype.card_pos one_pos
  calc ∏ i ∈ Finset.range (Fintype.card ι),
        successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i
      ≤ ∏ _i ∈ Finset.range (Fintype.card ι),
          successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (Fintype.card ι - 1) :=
        Finset.prod_le_prod₀ (fun i _ ↦ successiveMinimum_nonneg _ _ _) fun i hi ↦
          successiveMinimum_le_of_le _ (convex_approxBody L c Q)
            (fun x hx ↦ neg_mem_approxBody hx)
            ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ)⟩
            (isBounded_approxBody hLInf c Q) (by rw [Finset.mem_range] at hi; omega) hn
    _ = _ := by rw [Finset.prod_const, Finset.card_range]

variable (Sfin L) in
open scoped Classical in

noncomputable def rankThreshold (η : ℝ) : ℝ :=
  2 * max 1 (((finrank ℚ K * Fintype.card ι).factorial *
    integralBasisHouse K ^ (finrank ℚ K * Fintype.card ι) * approxConst Sfin L /
      2 ^ (finrank ℚ K * Fintype.card ι)) ^ η⁻¹)

open scoped Classical in

theorem finrank_approxSpan_lt_of_rankThreshold_le
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {c : AbsoluteValue K ℝ → ι → ℝ} {η : ℝ}
    (hη : 0 < η) (hc : approxWeight Sfin c ≤ -η) {Q : ℝ} (hQ : rankThreshold Sfin L η ≤ Q) :
    finrank K (approxSpan Sfin L c Q) < Fintype.card ι := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [approxWeight] at hc
    linarith
  set D := finrank ℚ K * Fintype.card ι
  set X : ℝ := D.factorial * integralBasisHouse K ^ D * approxConst Sfin L / 2 ^ D with hX
  have hX0 : 0 < X := by
    have := approxConst_pos hLInf hLFin
    have := zero_lt_one.trans_le (one_le_integralBasisHouse K)
    positivity
  have hmax : X ^ η⁻¹ < Q := by
    have h1 : X ^ η⁻¹ ≤ max 1 (X ^ η⁻¹) := le_max_right _ _
    have h2 : 0 < max 1 (X ^ η⁻¹) := lt_max_of_lt_left one_pos
    rw [rankThreshold] at hQ
    linarith
  have hQ1 : 1 < Q := by
    rw [rankThreshold] at hQ
    linarith [le_max_left 1 (X ^ η⁻¹)]
  have hQ0 : 0 < Q := one_pos.trans hQ1
  have hkey : 1 < 2 ^ D / (D.factorial * integralBasisHouse K ^ D * approxConst Sfin L) *
      Q ^ (-approxWeight Sfin c) := by
    have h1 : X < Q ^ η := by
      have := Real.rpow_lt_rpow (Real.rpow_nonneg hX0.le _) hmax hη
      rwa [← Real.rpow_mul hX0.le, inv_mul_cancel₀ hη.ne', Real.rpow_one] at this
    have h2 : Q ^ η ≤ Q ^ (-approxWeight Sfin c) :=
      Real.rpow_le_rpow_of_exponent_le hQ1.le (by linarith)
    have hA : 2 ^ D / (D.factorial * integralBasisHouse K ^ D * approxConst Sfin L) = X⁻¹ := by
      rw [hX, inv_div]
    rw [hA, ← div_eq_inv_mul, one_lt_div hX0]
    linarith
  have hn : Fintype.card ι - 1 < Fintype.card ι := Nat.sub_lt Fintype.card_pos one_pos
  by_contra hcon
  push Not at hcon
  have hle := (successiveMinimum_approx_le_one_iff hLInf hLFin c hQ0 hn).2 (by omega)
  have hpow := pow_le_one₀ (n := D) (successiveMinimum_nonneg _ _ _) hle
  linarith [le_successiveMinimum_approx_pow hLInf hLFin c hQ0]

end Approximation

section Tests

end Tests

end NumberField

end

end SubspaceVendoredSource96

/- Upstream proof source: DiophantineApproximation.WedgeForm; private names suffixed STV97. -/
section SubspaceVendoredSource97

@[expose] public section

open Module

namespace AbsoluteValue

variable {K : Type*} [Field K]

private theorem apply_sign_smul_STV97 (v : AbsoluteValue K ℝ) {p : ℕ} (σ : Equiv.Perm (Fin p)) (a : K) :
    v (Equiv.Perm.sign σ • a) = v a := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem apply_det_le (v : AbsoluteValue K ℝ) {p : ℕ} (M : Matrix (Fin p) (Fin p) K) {b : ℝ}
    (h : ∀ σ : Equiv.Perm (Fin p), ∏ i, v (M (σ i) i) ≤ b) : v M.det ≤ p.factorial * b := by
  rw [Matrix.det_apply]
  calc v (∑ σ : Equiv.Perm (Fin p), Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin p), v (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := v.sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin p), b := Finset.sum_le_sum fun σ _ ↦ by
        rw [apply_sign_smul_STV97, map_prod]; exact h σ
    _ = p.factorial * b := by simp [Fintype.card_perm]

theorem apply_det_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {p : ℕ} (M : Matrix (Fin p) (Fin p) K) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ σ : Equiv.Perm (Fin p), ∏ i, v (M (σ i) i) ≤ b) : v M.det ≤ b := by
  rw [Matrix.det_apply]
  refine Finset.sum_induction _ (fun y ↦ v y ≤ b) (fun a c ha hc ↦ (hv a c).trans (max_le ha hc))
    (by simpa using hb) fun σ _ ↦ ?_
  rw [apply_sign_smul_STV97, map_prod]
  exact h σ

end AbsoluteValue

namespace Set.powersetCard

@[to_additive  ]
theorem prod_comp_ofFinEmbEquiv_symm {ι : Type*} [LinearOrder ι] {M : Type*} [CommMonoid M]
    {p : ℕ} (T : Set.powersetCard ι p) (g : ι → M) :
    ∏ a, g (Set.powersetCard.ofFinEmbEquiv.symm T a) = ∏ t ∈ (T : Finset ι), g t := by
  refine (Fintype.prod_equiv ((T : Finset ι).orderIsoOfFin T.prop).toEquiv _
    (fun t : (T : Finset ι) ↦ g t) fun a ↦ ?_).trans (Finset.prod_coe_sort _ _)
  exact congrArg g (Finset.coe_orderIsoOfFin_apply _ _ a).symm

variable {ι : Type*} [Fintype ι]

@[to_additive  
]
theorem prod_prod_mem {M : Type*} [CommMonoid M] (g : ι → M) {p : ℕ} (hp : 0 < p) :
    ∏ T : Set.powersetCard ι p, ∏ t ∈ (T : Finset ι), g t =
      (∏ t, g t) ^ (Fintype.card ι - 1).choose (p - 1) := by
  classical
  rw [← Finset.prod_subtype (Finset.powersetCard p Finset.univ)
    (p := (· ∈ Set.powersetCard ι p)) (fun s ↦ by simp [Set.powersetCard.mem_iff])
    (f := fun s ↦ ∏ t ∈ s, g t)]
  rw [Finset.prod_comm' (t' := Finset.univ)
    (s' := fun t ↦ (Finset.powersetCard p Finset.univ).filter ({t} ⊆ ·))
    (fun s t ↦ by simp)]
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [Finset.prod_const, Finset.card_filter_powersetCard_subset _ _ _ (by simp)
    (by rw [Finset.card_singleton]; exact hp)]
  simp

end Set.powersetCard

namespace exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]

noncomputable def wedgeForm (p : ℕ) (l : Fin p → Dual K (ι → K)) :
    Dual K (Set.powersetCard ι p → K) :=
  ∑ s, plucker p (fun a j ↦ l a (Pi.basisFun K ι j)) s • LinearMap.proj s

theorem wedgeForm_apply (p : ℕ) (l : Fin p → Dual K (ι → K)) (z : Set.powersetCard ι p → K) :
    wedgeForm p l z = ∑ s, plucker p (fun a j ↦ l a (Pi.basisFun K ι j)) s * z s := by
  simp [wedgeForm]

theorem wedgeForm_plucker (p : ℕ) (l : Fin p → Dual K (ι → K)) (y : Fin p → ι → K) :
    wedgeForm p l (plucker p y) = (Matrix.of fun a b ↦ l a (y b)).det := by
  rw [wedgeForm_apply, sum_plucker_mul_plucker]
  congr 1
  ext a b
  simp only [Matrix.of_apply, dotProduct]
  conv_rhs => rw [← (Pi.basisFun K ι).sum_repr (y b)]
  simp [map_sum, mul_comm]

noncomputable def wedgeForms {κ : Type*} [LinearOrder κ] (l : κ → Dual K (ι → K)) (p : ℕ) :
    Set.powersetCard κ p → Dual K (Set.powersetCard ι p → K) :=
  fun T ↦ wedgeForm p (l ∘ Set.powersetCard.ofFinEmbEquiv.symm T)

theorem wedgeForms_plucker {κ : Type*} [LinearOrder κ] (l : κ → Dual K (ι → K)) (p : ℕ)
    (T : Set.powersetCard κ p) (y : Fin p → ι → K) :
    wedgeForms l p T (plucker p y) =
      (Matrix.of fun a b ↦ l (Set.powersetCard.ofFinEmbEquiv.symm T a) (y b)).det :=
  wedgeForm_plucker p _ y

theorem wedgeForms_plucker_eq_ite {κ : Type*} [LinearOrder κ] {l : κ → Dual K (ι → K)}
    {y : κ → ι → K} (h : ∀ i j, l i (y j) = if i = j then 1 else 0) (p : ℕ)
    (T T' : Set.powersetCard κ p) :
    wedgeForms l p T (plucker p (y ∘ Set.powersetCard.ofFinEmbEquiv.symm T')) =
      if T = T' then 1 else 0 := by
  rw [wedgeForms_plucker]
  split_ifs with hT
  · subst hT
    convert Matrix.det_one (R := K) (n := Fin p)
    ext a b
    simp only [Matrix.of_apply, Function.comp_apply, h, Matrix.one_apply,
      (Set.powersetCard.ofFinEmbEquiv.symm T).injective.eq_iff]
  · obtain ⟨t, htT, htT'⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne T T').1 hT
    obtain ⟨a, ha⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T t).2 htT
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b ↦ ?_
    simp only [Matrix.of_apply, Function.comp_apply, h, ha]
    rw [ite_eq_right_iff]
    rintro rfl
    exact (htT' ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T' _).1 ⟨b, rfl⟩)).elim

private theorem linearIndependent_of_apply_eq_ite_STV97 {V κ : Type*} [AddCommGroup V] [Module K V]
    [Finite κ] [DecidableEq κ] {l : κ → Dual K V} {y : κ → V}
    (h : ∀ i j, l i (y j) = if i = j then 1 else 0) : LinearIndependent K l := by
  have := Fintype.ofFinite κ
  refine Fintype.linearIndependent_iff.2 fun g hg i ↦ ?_
  have := congrArg (fun φ : Dual K V ↦ φ (y i)) hg
  simpa [Finset.sum_apply, h] using this

private theorem linearIndependent_of_apply_eq_ite'_STV97 {V κ : Type*} [AddCommGroup V] [Module K V]
    [Finite κ] [DecidableEq κ] {l : κ → Dual K V} {y : κ → V}
    (h : ∀ i j, l i (y j) = if i = j then 1 else 0) : LinearIndependent K y := by
  have := Fintype.ofFinite κ
  refine Fintype.linearIndependent_iff.2 fun g hg j ↦ ?_
  have := congrArg (l j) hg
  simpa [map_sum, h, eq_comm] using this

private theorem exists_apply_eq_ite_of_linearIndependent_STV97 {ι : Type*} [Finite ι] [DecidableEq ι]
    {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l) :
    ∃ y : ι → ι → K, ∀ i j, l i (y j) = if i = j then 1 else 0 := by
  have := Fintype.ofFinite ι
  let b : Basis ι K (Dual K (ι → K)) :=
    Basis.mk hl (hl.span_eq_top_of_card_eq_finrank' (by simp)).ge
  refine ⟨fun j ↦ (Module.evalEquiv K (ι → K)).symm (b.dualBasis j), fun i j ↦ ?_⟩
  have hb : l i = b i := by simp [b]
  rw [hb, Module.apply_evalEquiv_symm_apply, Basis.dualBasis_apply_self]

omit [LinearOrder ι] in

private theorem exists_apply_eq_ite_of_linearIndependent'_STV97 {x : Fin (Fintype.card ι) → ι → K}
    (hx : LinearIndependent K x) :
    ∃ f : Fin (Fintype.card ι) → Dual K (ι → K), ∀ i j, f i (x j) = if i = j then 1 else 0 := by
  let b : Basis (Fin (Fintype.card ι)) K (ι → K) :=
    Basis.mk hx (hx.span_eq_top_of_card_eq_finrank' (by simp)).ge
  refine ⟨b.coord, fun i j ↦ ?_⟩
  have hb : x j = b j := by simp [b]
  rw [hb, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

theorem linearIndependent_wedgeForms {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l)
    (p : ℕ) : LinearIndependent K (wedgeForms l p) := by
  classical
  obtain ⟨y, hy⟩ := exists_apply_eq_ite_of_linearIndependent_STV97 hl
  exact linearIndependent_of_apply_eq_ite_STV97 (wedgeForms_plucker_eq_ite hy p)

theorem linearIndependent_plucker_comp {x : Fin (Fintype.card ι) → ι → K}
    (hx : LinearIndependent K x) (p : ℕ) :
    LinearIndependent K fun J : Set.powersetCard (Fin (Fintype.card ι)) p ↦
      plucker p (x ∘ Set.powersetCard.ofFinEmbEquiv.symm J) := by
  classical
  obtain ⟨f, hf⟩ := exists_apply_eq_ite_of_linearIndependent'_STV97 hx
  exact linearIndependent_of_apply_eq_ite'_STV97 (wedgeForms_plucker_eq_ite hf p)

theorem apply_plucker_le_one {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {p : ℕ}
    {y : Fin p → ι → K} (hy : ∀ b i, v (y b i) ≤ 1) (s : Set.powersetCard ι p) :
    v (plucker p y s) ≤ 1 := by
  rw [plucker_apply]
  exact AbsoluteValue.apply_det_le_of_isNonarchimedean hv _ zero_le_one fun σ ↦
    Finset.prod_le_one₀ (fun _ _ ↦ v.nonneg _) fun _ _ ↦ hy _ _

section Subspace

variable {N : ℕ}

noncomputable def wedgeSpan (k p : ℕ) (x : Fin N → ι → K) :
    Submodule K (Set.powersetCard ι p → K) :=
  Submodule.span K ((fun J ↦ plucker p (x ∘ Set.powersetCard.ofFinEmbEquiv.symm J)) ''
    {J : Set.powersetCard (Fin N) p | ∃ j ∈ J, (j : ℕ) < k})

omit [Fintype ι] [LinearOrder ι] in

def topBlockEmb {k p : ℕ} (h : k + p = N) : Fin p ↪o Fin N :=
  OrderEmbedding.ofStrictMono (fun a ↦ ⟨k + a, by omega⟩) fun _ _ hab ↦
    Fin.mk_lt_mk.2 (Nat.add_lt_add_left (Fin.lt_def.1 hab) k)

omit [Fintype ι] [LinearOrder ι] in

theorem topBlockEmb_apply {k p : ℕ} (h : k + p = N) (a : Fin p) :
    (topBlockEmb h a : ℕ) = k + a := rfl

omit [Fintype ι] [LinearOrder ι] in

def topBlock {k p : ℕ} (h : k + p = N) : Set.powersetCard (Fin N) p :=
  Set.powersetCard.ofFinEmbEquiv (topBlockEmb h)

omit [Fintype ι] [LinearOrder ι] in
private theorem ofFinEmbEquiv_symm_top_STV97 {k p : ℕ} (h : k + p = N) :
    Set.powersetCard.ofFinEmbEquiv.symm (topBlock h) = topBlockEmb h :=
  Equiv.symm_apply_apply _ _

omit [Fintype ι] [LinearOrder ι] in

theorem mem_topBlock {k p : ℕ} (h : k + p = N) {j : Fin N} : j ∈ topBlock h ↔ k ≤ (j : ℕ) := by
  rw [topBlock, Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
  refine ⟨?_, fun hj ↦ ⟨⟨j - k, by omega⟩, Fin.ext (by simp [topBlockEmb_apply]; omega)⟩⟩
  rintro ⟨a, rfl⟩
  simp [topBlockEmb_apply]

omit [Fintype ι] [LinearOrder ι] in

theorem exists_lt_of_ne_topBlock {k p : ℕ} (h : k + p = N) {J : Set.powersetCard (Fin N) p}
    (hJ : J ≠ topBlock h) : ∃ j ∈ J, (j : ℕ) < k := by
  by_contra! hc
  exact hJ (Set.powersetCard.eq_iff_subset.2 fun j hj ↦ (mem_topBlock h).2 (hc j hj))

omit [LinearOrder ι] in
private theorem card_powersetCard_fin_STV97 (p : ℕ) :
    Fintype.card (Set.powersetCard (Fin (Fintype.card ι)) p) =
      Fintype.card (Set.powersetCard ι p) := by
  rw [Fintype.card_eq_nat_card (α := Set.powersetCard (Fin _) p),
    Fintype.card_eq_nat_card (α := Set.powersetCard ι p), Set.powersetCard.card,
    Set.powersetCard.card, Nat.card_fin, Nat.card_eq_fintype_card]

variable {x : Fin (Fintype.card ι) → ι → K} {f : Fin (Fintype.card ι) → Dual K (ι → K)}

private theorem mem_span_iff_forall_wedgeForms_eq_zero_STV97 (hx : LinearIndependent K x)
    (hf : ∀ i j, f i (x j) = if i = j then 1 else 0) {k p : ℕ} (h : k + p = Fintype.card ι)
    (u : ι → K) :
    u ∈ Submodule.span K (x '' {j | (j : ℕ) < k}) ↔
      ∀ (ω : Fin p → ι → K) (b : Fin p), ω b = u →
        wedgeForms f p (topBlock h) (plucker p ω) = 0 := by
  have hform : ∀ ω : Fin p → ι → K, wedgeForms f p (topBlock h) (plucker p ω) =
      (Matrix.of fun a b ↦ f (topBlockEmb h a) (ω b)).det := fun ω ↦ by
    rw [wedgeForms_plucker, ofFinEmbEquiv_symm_top_STV97]

  have hvan : ∀ a : Fin p, Submodule.span K (x '' {j | (j : ℕ) < k}) ≤ LinearMap.ker
      (f (topBlockEmb h a)) := fun a ↦ by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, hf, ite_eq_right_iff]
    intro hja
    have := topBlockEmb_apply h a
    rw [hja] at this
    simp only [Set.mem_ofPred_eq] at hj
    omega
  refine ⟨fun hu ω b hb ↦ ?_, fun H ↦ ?_⟩
  · rw [hform]
    refine Matrix.det_eq_zero_of_column_eq_zero b fun a ↦ ?_
    rw [Matrix.of_apply, hb]
    exact hvan a hu
  · by_contra hu

    have hsum : u = ∑ j, f j u • x j := by
      have hsp := hx.span_eq_top_of_card_eq_finrank' (by simp)
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1
        (hsp ▸ Submodule.mem_top : u ∈ Submodule.span K (Set.range x))
      have hcf : ∀ i, f i u = c i := fun i ↦ by
        rw [← hc, map_sum]
        simp [hf]
      simp_rw [hcf]
      exact hc.symm
    obtain ⟨j₀, hj₀k, hj₀⟩ : ∃ j₀ : Fin (Fintype.card ι), k ≤ (j₀ : ℕ) ∧ f j₀ u ≠ 0 := by
      by_contra! hc
      refine hu ?_
      rw [hsum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hj : (j : ℕ) < k
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      · rw [hc j (by omega), zero_smul]
        exact Submodule.zero_mem _
    set a₀ : Fin p := ⟨j₀ - k, by omega⟩ with ha₀
    have htop : topBlockEmb h a₀ = j₀ := Fin.ext (by simp [topBlockEmb_apply, ha₀]; omega)
    have H₀ := H (Function.update (x ∘ topBlockEmb h) a₀ u) a₀ (Function.update_self _ _ _)
    rw [hform] at H₀
    have hmat : (Matrix.of fun a b ↦
          f (topBlockEmb h a) (Function.update (x ∘ topBlockEmb h) a₀ u b)) =
        (1 : Matrix (Fin p) (Fin p) K).updateCol a₀ fun a ↦ f (topBlockEmb h a) u := by
      ext a b
      by_cases hb : b = a₀
      · subst hb
        simp
      · simp [Function.update_of_ne hb, Matrix.updateCol_ne hb, hf, Matrix.one_apply,
          (topBlockEmb h).injective.eq_iff]
    rw [hmat, ← Matrix.cramer_apply, Matrix.cramer_one] at H₀
    exact hj₀ (htop ▸ H₀)

theorem wedgeSpan_eq_ker (hx : LinearIndependent K x)
    (hf : ∀ i j, f i (x j) = if i = j then 1 else 0) {k p : ℕ} (h : k + p = Fintype.card ι) :
    wedgeSpan k p x = LinearMap.ker (wedgeForms f p (topBlock h)) := by
  classical
  refine le_antisymm (Submodule.span_le.2 ?_) fun z hz ↦ ?_
  · rintro _ ⟨J, ⟨j, hjJ, hjk⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, wedgeForms_plucker_eq_ite hf, ite_eq_right_iff]
    rintro rfl
    exact absurd ((mem_topBlock h).1 hjJ) (by omega)
  · have hind := linearIndependent_plucker_comp hx p
    have hsp := hind.span_eq_top_of_card_eq_finrank'
      (by rw [card_powersetCard_fin_STV97, Module.finrank_fintype_fun_eq_card])
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1
      (hsp ▸ Submodule.mem_top : z ∈ Submodule.span K (Set.range _))
    have hc₀ : c (topBlock h) = 0 := by
      rw [LinearMap.mem_ker, ← hc, map_sum] at hz
      simpa [wedgeForms_plucker_eq_ite hf] using hz
    rw [← hc]
    refine Submodule.sum_mem _ fun J _ ↦ ?_
    by_cases hJ : J = topBlock h
    · rw [hJ, hc₀, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨J, exists_lt_of_ne_topBlock h hJ, rfl⟩)

theorem mem_span_iff_forall_plucker_mem_wedgeSpan (hx : LinearIndependent K x) {k p : ℕ}
    (h : k + p = Fintype.card ι) (u : ι → K) :
    u ∈ Submodule.span K (x '' {j | (j : ℕ) < k}) ↔
      ∀ (ω : Fin p → ι → K) (b : Fin p), ω b = u → plucker p ω ∈ wedgeSpan k p x := by
  obtain ⟨f, hf⟩ := exists_apply_eq_ite_of_linearIndependent'_STV97 hx
  rw [wedgeSpan_eq_ker hx hf h]
  exact mem_span_iff_forall_wedgeForms_eq_zero_STV97 hx hf h u

theorem finrank_wedgeSpan_add_one (hx : LinearIndependent K x) {k p : ℕ}
    (h : k + p = Fintype.card ι) :
    Module.finrank K (wedgeSpan k p x) + 1 = Fintype.card (Set.powersetCard ι p) := by
  classical
  obtain ⟨f, hf⟩ := exists_apply_eq_ite_of_linearIndependent'_STV97 hx
  rw [wedgeSpan_eq_ker hx hf h]
  have hrange : LinearMap.range (wedgeForms f p (topBlock h)) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun a ↦ ⟨a • plucker p (x ∘ Set.powersetCard.ofFinEmbEquiv.symm
      (topBlock h)), ?_⟩
    simp [wedgeForms_plucker_eq_ite hf]
  have := LinearMap.finrank_range_add_finrank_ker (wedgeForms f p (topBlock h))
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at this
  omega

end Subspace

end exteriorPower

open exteriorPower

section Tests

private noncomputable def basis3_STV97 (j : Fin (Fintype.card (Fin 3))) : Fin 3 → ℚ :=
  Pi.basisFun ℚ (Fin 3) (Fin.cast (Fintype.card_fin 3) j)

end Tests

end

end SubspaceVendoredSource97

/- Upstream proof source: DiophantineApproximation.SIntegerApproximation; private names suffixed STV98. -/
section SubspaceVendoredSource98

@[expose] public section

open NumberField.mixedEmbedding

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

namespace FinitePlace

theorem exists_apply_add_le_one (v₀ : FinitePlace K) (γ : K) :
    ∃ ξ : K, v₀ (ξ + γ) ≤ 1 ∧ ∀ w : FinitePlace K, w ≠ v₀ → w ξ ≤ 1 := by
  classical
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact ⟨0, by simp, fun w _ ↦ by simp⟩
  set T : Finset (FinitePlace K) := (FinitePlace.hasFiniteMulSupport hγ).toFinset.erase v₀
    with hT
  obtain ⟨s, hs₀, hsT⟩ := exists_apply_eq_one_forall_apply_le v₀ T (Finset.notMem_erase v₀ _)
    (ε := fun w ↦ (w γ)⁻¹) fun w _ ↦ inv_pos.2 ((pos_iff).2 hγ)
  have hsnot : s ∉ v₀.maximalIdeal.asIdeal := by
    rw [← FinitePlace.mk_eq_one_iff_notMem, ← apply_eq_mk_maximalIdeal]
    exact hs₀
  obtain ⟨a, p, hp, hap⟩ := v₀.maximalIdeal.isMaximal.exists_inv hsnot
  have hpv : v₀ (p : K) < 1 := by
    rw [apply_eq_mk_maximalIdeal]
    exact (FinitePlace.mk_lt_one_iff_mem _ _).2 hp
  have hγpos : 0 < v₀ γ := (pos_iff).2 hγ
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hγpos) hpv
  set e : 𝓞 K := s * (a * ∑ i ∈ Finset.range N, p ^ i) with he
  have he1 : 1 - e = p ^ N := by
    rw [he, ← mul_assoc, mul_comm s a, show a * s = 1 - p by linear_combination hap,
      mul_neg_geom_sum]
    ring
  refine ⟨-(γ * e), ?_, fun w hw ↦ ?_⟩
  · have : -(γ * (e : K)) + γ = γ * ((p : K) ^ N) := by
      have := congrArg (fun z : 𝓞 K ↦ (z : K)) he1
      push_cast at this
      rw [← this]; ring
    rw [this, map_mul, map_pow]
    calc v₀ γ * v₀ (p : K) ^ N ≤ v₀ γ * (v₀ γ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hγpos.ne'
  · rw [FinitePlace.coe_apply, AbsoluteValue.map_neg, ← FinitePlace.coe_apply, map_mul, he]
    push_cast
    rw [map_mul]
    have hint : w ((a : K) * ∑ i ∈ Finset.range N, (p : K) ^ i) ≤ 1 := by
      have := apply_le_one w (a * ∑ i ∈ Finset.range N, p ^ i)
      push_cast at this
      exact this
    by_cases hwT : w ∈ T
    · have := hsT w hwT
      calc w γ * (w (s : K) * w ((a : K) * ∑ i ∈ Finset.range N, (p : K) ^ i))
          ≤ w γ * ((w γ)⁻¹ * 1) := by gcongr
        _ = 1 := by rw [mul_one, mul_inv_cancel₀ ((pos_iff).2 hγ).ne']
    · have hw1 : w γ = 1 := by
        by_contra h
        exact hwT (Finset.mem_erase.2 ⟨hw, (Set.Finite.mem_toFinset _).2 h⟩)
      rw [hw1, one_mul]
      calc w (s : K) * w ((a : K) * ∑ i ∈ Finset.range N, (p : K) ^ i) ≤ 1 * 1 := by
            gcongr
            exact apply_le_one w s
        _ = 1 := one_mul 1

theorem exists_forall_apply_add_le_one (Sfin : Finset (FinitePlace K)) (γ : FinitePlace K → K) :
    ∃ ξ : K, (∀ v : FinitePlace K, v ∉ Sfin → v ξ ≤ 1) ∧ ∀ v ∈ Sfin, v (ξ + γ v) ≤ 1 := by
  classical
  choose ξ hξ using fun v : FinitePlace K ↦ exists_apply_add_le_one v (γ v)
  refine ⟨∑ u ∈ Sfin, ξ u, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · exact apply_sum_le_of_forall_le v zero_le_one fun u hu ↦
      (hξ u).2 v fun h ↦ hv (h ▸ hu)
  · rw [← Finset.add_sum_erase Sfin ξ hv, add_right_comm]
    refine (v.add_le _ _).trans (max_le (hξ v).1 ?_)
    exact apply_sum_le_of_forall_le v zero_le_one fun u hu ↦
      (hξ u).2 v (Finset.ne_of_mem_erase hu).symm

end FinitePlace

namespace mixedEmbedding

open scoped Classical in

theorem normAtPlace_le_norm (w : InfinitePlace K) (z : mixedSpace K) :
    normAtPlace w z ≤ ‖z‖ := by
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun w ↦ normAtPlace w z) (Finset.mem_univ w)

end mixedEmbedding

theorem exists_integer_forall_infinitePlace_add_le (t : InfinitePlace K → K) :
    ∃ a : 𝓞 K, ∀ w : InfinitePlace K,
      w ((a : K) + t w) ≤ Module.finrank ℚ K * reducedBasisBound K := by
  classical
  obtain ⟨b, hb⟩ := exists_basis_house_le K
  set f : 𝓞 K →ₗ[ℤ] mixedSpace K :=
    ((mixedEmbedding K).comp (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap with hf
  have hinj : Function.Injective f := fun x y hxy ↦
    RingOfIntegers.coe_injective (mixedEmbedding_injective K hxy)
  set e : 𝓞 K ≃ₗ[ℤ] mixedEmbedding.integerLattice K := LinearEquiv.ofInjective f hinj
  set P := (b.map e).ofZLatticeBasis ℝ (mixedEmbedding.integerLattice K) with hP
  have hPi : ∀ i, P i = mixedEmbedding K (b i : K) := fun i ↦ by
    rw [hP, Module.Basis.ofZLatticeBasis_apply, Module.Basis.map_apply]
    rfl
  let z : mixedSpace K := (fun w ↦ (mixedEmbedding K (t w.1)).1 w,
    fun w ↦ (mixedEmbedding K (t w.1)).2 w)
  have hfl : (ZSpan.floor P z : mixedSpace K) ∈ mixedEmbedding.integerLattice K := by
    rw [← Module.Basis.ofZLatticeBasis_span ℝ (mixedEmbedding.integerLattice K) (b.map e)]
    exact (ZSpan.floor P z).2
  obtain ⟨a, ha⟩ := hfl
  refine ⟨-a, fun w ↦ ?_⟩
  have hz : normAtPlace w (z - mixedEmbedding K (a : K)) = w ((-a : 𝓞 K) + t w) := by
    have h' : ((-a : 𝓞 K) : K) + t w = t w - a := by push_cast; ring
    rw [h', ← normAtPlace_apply, map_sub (mixedEmbedding K)]
    rcases w.isReal_or_isComplex with hw | hw
    · rw [normAtPlace_apply_of_isReal hw, normAtPlace_apply_of_isReal hw]
      rfl
    · rw [normAtPlace_apply_of_isComplex hw, normAtPlace_apply_of_isComplex hw]
      rfl
  have hfr : z - mixedEmbedding K (a : K) = ZSpan.fract P z := by
    rw [ZSpan.fract_apply, ← ha]
    rfl
  rw [← hz, hfr]
  refine (normAtPlace_le_norm w _).trans ((ZSpan.norm_fract_le _ _).trans ?_)
  calc ∑ i, ‖P i‖ ≤ ∑ _i : Fin (Module.finrank ℚ K), reducedBasisBound K :=
        Finset.sum_le_sum fun i _ ↦ by rw [hPi, norm_mixedEmbedding_eq_house]; exact hb i
    _ = Module.finrank ℚ K * reducedBasisBound K := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem exists_forall_apply_add_le (Sfin : Finset (FinitePlace K)) (γ : AbsoluteValue K ℝ → K) :
    ∃ ξ : K, (∀ v : FinitePlace K, v ∉ Sfin → v ξ ≤ 1) ∧ (∀ v ∈ Sfin, v (ξ + γ v.1) ≤ 1) ∧
      ∀ w : InfinitePlace K, w (ξ + γ w.1) ≤ Module.finrank ℚ K * reducedBasisBound K := by
  obtain ⟨ξ₀, hξ₀, hξ₀S⟩ := FinitePlace.exists_forall_apply_add_le_one Sfin fun v ↦ γ v.1
  obtain ⟨a, ha⟩ := exists_integer_forall_infinitePlace_add_le fun w ↦ ξ₀ + γ w.1
  refine ⟨ξ₀ + a, fun v hv ↦ ?_, fun v hv ↦ ?_, fun w ↦ ?_⟩
  · exact (v.add_le _ _).trans (max_le (hξ₀ v hv) (FinitePlace.apply_le_one v a))
  · rw [add_right_comm]
    exact (v.add_le _ _).trans (max_le (hξ₀S v hv) (FinitePlace.apply_le_one v a))
  · convert ha w using 2
    ring

end NumberField

end

end SubspaceVendoredSource98
