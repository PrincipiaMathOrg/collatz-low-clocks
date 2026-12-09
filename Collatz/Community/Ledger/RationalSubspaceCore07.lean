/-
Copyright (c) 2026 Ralf Stephan. All rights reserved. Original author: Ralf Stephan.
Apache 2.0; full license retained in RationalSubspaceLibrary01.
https://github.com/rwst/Subspace-Theorems, commit 2fc7bea12d398fbc8ea758ecb8516efe8e3ef33d.
Ported proof dependency for the exact Principia rational Subspace Theorem input.
Unused declarations are omitted based on the final theorem's kernel dependencies.
All retained statements and mathematical proof bodies remain the upstream ones.
-/
module
public import Collatz.Community.Ledger.RationalSubspaceCore06

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

/- Upstream proof source: DiophantineApproximation.MinimaBounds; private names suffixed STV104. -/
section SubspaceVendoredSource104

@[expose] public section

open Finset Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace

open scoped Pointwise

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Nonempty ι]
  {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}

variable (Sfin L) in

noncomputable def pointHeightConst [Fintype ι] : ℝ :=
  ((1 + ∑ w : InfinitePlace K, invFormBound w.1 (L w.1)) *
    (1 + ∑ v : {v : FinitePlace K // v ∈ Sfin}, invFormBound v.1.1 (L v.1.1))) ^
      (finrank ℚ K + #Sfin)

theorem exists_pos_forall_one_le_mul_pow_rpow [Fintype ι]
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) :
    ∃ A : ℝ, 0 < A ∧ A = pointHeightConst Sfin L ∧
      ∀ Q t : ℝ, 1 ≤ Q → 0 < t → ∀ x : ι → K, x ≠ 0 →
      (∀ (w : InfinitePlace K) (i : ι), w (L w.1 i x) ≤ t * Q ^ c w.1 i) →
      (∀ v ∈ Sfin, ∀ i : ι, v (L v.1 i x) ≤ Q ^ c v.1 i) →
      (∀ v : FinitePlace K, v ∉ Sfin → ∀ j : ι, v (x j) ≤ 1) →
      1 ≤ A * t ^ finrank ℚ K *
        Q ^ (∑ w : InfinitePlace K, (w.mult : ℝ) * (⨆ i, c w.1 i)
          + ∑ v ∈ Sfin, (⨆ i, c v.1 i)) := by
  classical
  choose AI hAI1 hAIeq hAI using fun w : InfinitePlace K ↦
    NumberField.exists_one_le_forall_apply_le w.1 (hLInf w)
  choose AF hAF1 hAFeq hAF using fun v : {v : FinitePlace K // v ∈ Sfin} ↦
    NumberField.exists_one_le_forall_apply_le v.1.1 (hLFin v.1 v.2)
  set A₁ : ℝ := 1 + ∑ w, AI w with hA₁def
  set A₂ : ℝ := 1 + ∑ v, AF v with hA₂def
  have hA₁ : 1 ≤ A₁ := by
    have : 0 ≤ ∑ w, AI w := Finset.sum_nonneg fun w _ ↦ zero_le_one.trans (hAI1 w)
    linarith
  have hA₂ : 1 ≤ A₂ := by
    have : 0 ≤ ∑ v, AF v := Finset.sum_nonneg fun v _ ↦ zero_le_one.trans (hAF1 v)
    linarith
  have hA₁le : ∀ w ∈ (univ : Finset (InfinitePlace K)), AI w ≤ A₁ := fun w hw ↦ by
    have := Finset.single_le_sum (fun w _ ↦ zero_le_one.trans (hAI1 w)) hw
    linarith
  have hA₂le : ∀ v ∈ (univ : Finset {v : FinitePlace K // v ∈ Sfin}), AF v ≤ A₂ := fun v hv ↦ by
    have := Finset.single_le_sum (fun v _ ↦ zero_le_one.trans (hAF1 v)) hv
    linarith
  set A' : ℝ := A₁ * A₂ with hA'
  have hA'1 : 1 ≤ A' := by nlinarith
  refine ⟨A' ^ (finrank ℚ K + #Sfin), by positivity, ?_, ?_⟩
  · rw [pointHeightConst, hA', hA₁def, hA₂def]
    congr 3
    · exact Finset.sum_congr rfl fun w _ ↦ hAIeq w _
    · exact Finset.sum_congr rfl fun v _ ↦ hAFeq v _
  intro Q t hQ ht x hx hinf hfin hout
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le one_pos hQ
  have hnn : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ⨆ i, v (x i) :=
    fun v ↦ Real.iSup_nonneg fun i ↦ v.nonneg _
  have hcle : ∀ (v : AbsoluteValue K ℝ) (i : ι), Q ^ c v i ≤ Q ^ (⨆ i, c v i) := fun v i ↦
    Real.rpow_le_rpow_of_exponent_le hQ (Finite.le_ciSup_of_le i le_rfl)
  have hI : ∀ w : InfinitePlace K, (⨆ i, w (x i)) ≤ A' * (t * Q ^ (⨆ i, c w.1 i)) := by
    intro w
    have hb : ∀ k, w.1 (L w.1 k x) ≤ t * Q ^ (⨆ i, c w.1 i) := fun k ↦
      (hinf w k).trans (by nlinarith [hcle w.1 k, Real.rpow_nonneg hQ0.le (c w.1 k)])
    have hb0 : (0 : ℝ) ≤ t * Q ^ (⨆ i, c w.1 i) := by positivity
    refine Real.iSup_le (fun i ↦ le_trans (hAI w x _ hb0 hb i) ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right
      (le_trans (hA₁le w (mem_univ w)) (le_mul_of_one_le_right (by linarith) hA₂)) hb0
  have hF : ∀ v ∈ Sfin, (⨆ i, v (x i)) ≤ A' * Q ^ (⨆ i, c v.1 i) := by
    intro v hv
    have hb : ∀ k, v.1 (L v.1 k x) ≤ Q ^ (⨆ i, c v.1 i) := fun k ↦ (hfin v hv k).trans (hcle v.1 k)
    have hb0 : (0 : ℝ) ≤ Q ^ (⨆ i, c v.1 i) := Real.rpow_nonneg hQ0.le _
    refine Real.iSup_le (fun i ↦ le_trans (hAF ⟨v, hv⟩ x _ hb0 hb i) ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right
      (le_trans (hA₂le ⟨v, hv⟩ (mem_univ _)) (le_mul_of_one_le_left (by linarith) hA₁)) hb0
  have hO : ∀ v : FinitePlace K, v ∉ Sfin → (⨆ i, v (x i)) ≤ 1 := fun v hv ↦
    Real.iSup_le (fun i ↦ hout v hv i) zero_le_one
  have hkey : Height.mulHeight x ≤ A' ^ (finrank ℚ K + #Sfin) * t ^ finrank ℚ K *
      Q ^ (∑ w : InfinitePlace K, (w.mult : ℝ) * (⨆ i, c w.1 i) + ∑ v ∈ Sfin, (⨆ i, c v.1 i)) := by
    rw [NumberField.mulHeight_eq hx]
    have h1 : (∏ w : InfinitePlace K, (⨆ i, w (x i)) ^ w.mult)
        ≤ ∏ w : InfinitePlace K, (A' * t * Q ^ (⨆ i, c w.1 i)) ^ w.mult :=
      Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (hnn w.1) _)
        fun w _ ↦ pow_le_pow_left₀ (hnn w.1) (by rw [mul_assoc]; exact hI w) _
    have h2 : (∏ᶠ v : FinitePlace K, ⨆ i, v (x i)) ≤ ∏ v ∈ Sfin, A' * Q ^ (⨆ i, c v.1 i) := by
      refine le_trans (finprod_le_prod_of_le_one_outside Sfin (fun v ↦ hnn v.1) hO
        (FinitePlace.hasFiniteMulSupport_iSup hx)) ?_
      exact Finset.prod_le_prod₀ (fun v _ ↦ hnn v.1) fun v hv ↦ hF v hv
    have h3 : (0 : ℝ) ≤ ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) := finprod_nonneg fun v ↦ hnn v.1
    have h4 : (0 : ℝ) ≤ ∏ w : InfinitePlace K, (A' * t * Q ^ (⨆ i, c w.1 i)) ^ w.mult :=
      Finset.prod_nonneg fun w _ ↦ pow_nonneg (by positivity) _
    refine le_trans (mul_le_mul h1 h2 h3 h4) ?_
    rw [prod_mul_rpow_pow hQ0 univ (fun w : InfinitePlace K ↦ ⨆ i, c w.1 i) (fun w ↦ w.mult),
      show (∏ v ∈ Sfin, A' * Q ^ (⨆ i, c v.1 i))
          = ∏ v ∈ Sfin, (A' * Q ^ (⨆ i, c v.1 i)) ^ (fun _ : FinitePlace K ↦ 1) v from by simp,
      prod_mul_rpow_pow hQ0 Sfin (fun v : FinitePlace K ↦ ⨆ i, c v.1 i) (fun _ ↦ 1)]
    rw [mul_mul_mul_comm, ← Real.rpow_add hQ0]
    have hmult : ∑ w : InfinitePlace K, w.mult = finrank ℚ K := by
      rw [← NumberField.totalWeight_eq_sum_mult K, NumberField.totalWeight_eq_finrank]
    have hcard : ∑ _v ∈ Sfin, 1 = #Sfin := by simp
    have he1 : (∑ a : InfinitePlace K, (⨆ i, c a.1 i) * (a.mult : ℝ))
        = ∑ w : InfinitePlace K, (w.mult : ℝ) * ⨆ i, c w.1 i :=
      Finset.sum_congr rfl fun w _ ↦ mul_comm _ _
    have he2 : (∑ a ∈ Sfin, (⨆ i, c a.1 i) * (((1 : ℕ) : ℝ))) = ∑ v ∈ Sfin, ⨆ i, c v.1 i :=
      Finset.sum_congr rfl fun v _ ↦ by push_cast; ring
    rw [hmult, hcard, he1, he2, mul_pow, pow_add]
    exact le_of_eq (by ring)
  linarith [Height.one_le_mulHeight x, hkey]

variable [Fintype ι]

open scoped Classical in

theorem exists_pos_forall_rpow_le_successiveMinimum
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) :
    ∃ B : ℝ, 0 < B ∧
      B ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, |c w.1 i| + ∑ v ∈ Sfin, ∑ i, |c v.1 i| + 1)
        / finrank ℚ K ∧
      ∃ Q₁ : ℝ, 1 ≤ Q₁ ∧ Q₁ = max 1 (pointHeightConst Sfin L) ∧ ∀ Q : ℝ, Q₁ ≤ Q →
        Q ^ (-B) ≤ successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) 0 := by
  obtain ⟨A, hA, hAeq, hW⟩ := exists_pos_forall_one_le_mul_pow_rpow hLInf hLFin c
  set W : ℝ := ∑ w : InfinitePlace K, (w.mult : ℝ) * (⨆ i, c w.1 i) + ∑ v ∈ Sfin, (⨆ i, c v.1 i)
    with hWdef
  have hd : 0 < finrank ℚ K := finrank_pos
  have hd0 : ((finrank ℚ K : ℝ)) ≠ 0 := by positivity
  have hsup : ∀ v : AbsoluteValue K ℝ, (⨆ i, c v i) ≤ ∑ i, |c v i| := fun v ↦
    ciSup_le fun i ↦ (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i ↦ |c v i|) (fun i _ ↦ abs_nonneg _) (mem_univ i))
  have hWabs : max W 0
      ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, |c w.1 i| + ∑ v ∈ Sfin, ∑ i, |c v.1 i| := by
    refine max_le (add_le_add (Finset.sum_le_sum fun w _ ↦ ?_)
      (Finset.sum_le_sum fun v _ ↦ hsup v.1)) (add_nonneg (Finset.sum_nonneg fun w _ ↦ ?_)
      (Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _))
    · exact mul_le_mul_of_nonneg_left (hsup w.1) (Nat.cast_nonneg _)
    · exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  refine ⟨(max W 0 + 1) / finrank ℚ K, by positivity,
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _), max 1 A, le_max_left _ _,
    by rw [hAeq], fun Q hQ ↦ ?_⟩
  set B : ℝ := (max W 0 + 1) / finrank ℚ K with hB
  have hQ1 : (1 : ℝ) ≤ Q := le_trans (le_max_left _ _) hQ
  have hQA : A ≤ Q := le_trans (le_max_right _ _) hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le one_pos hQ1
  have hBd : B * finrank ℚ K = max W 0 + 1 := div_mul_cancel₀ _ hd0
  have hprod : A * Q ^ (W - B * finrank ℚ K) ≤ 1 := by
    have h1 : Q ^ (W - B * finrank ℚ K) ≤ Q ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by rw [hBd]; linarith [le_max_left W 0])
    rw [Real.rpow_neg hQ0.le, Real.rpow_one] at h1
    have h2 : A * Q⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hQ0, one_mul]
      exact hQA
    nlinarith [Real.rpow_nonneg hQ0.le (W - B * finrank ℚ K)]
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  refine le_successiveMinimum _ (convex_approxBody L c Q) (fun z hz ↦ neg_mem_approxBody hz)
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
    (isBounded_approxBody hLInf c Q) Fintype.card_pos ?_
  intro t ht x hx hind
  by_contra hcon
  push Not at hcon
  have hne : x 0 ≠ 0 := hind.ne_zero 0
  have hinf : ∀ (w : InfinitePlace K) (i : ι), w (L w.1 i (x 0)) ≤ t * Q ^ c w.1 i := by
    intro w i
    have h := (mem_smul_approxBody_iff ht).1 (hx 0).2 w i
    rwa [normAtPlace_sum_mixedEmbedding] at h
  have hfin : ∀ v ∈ Sfin, ∀ i : ι, v (L v.1 i (x 0)) ≤ Q ^ c v.1 i := by
    intro v hv i
    have h := (hx 0).1.1 v hv i
    rwa [abs_of_pos hQ0] at h
  have hkey := hW Q t hQ1 ht (x 0) hne hinf hfin (hx 0).1.2
  have hpow : t ^ finrank ℚ K < Q ^ (-(B * finrank ℚ K)) := by
    have h1 : t ^ finrank ℚ K < (Q ^ (-B)) ^ finrank ℚ K :=
      pow_lt_pow_left₀ hcon ht.le hd.ne'
    rwa [← Real.rpow_natCast (Q ^ (-B)) (finrank ℚ K), ← Real.rpow_mul hQ0.le,
      show -B * (finrank ℚ K : ℝ) = -(B * finrank ℚ K) by ring] at h1
  have hQW : (0 : ℝ) < Q ^ W := Real.rpow_pos_of_pos hQ0 _
  have hchain : A * t ^ finrank ℚ K * Q ^ W < A * Q ^ (W - B * finrank ℚ K) := by
    have heq : A * Q ^ (-(B * (finrank ℚ K : ℝ))) * Q ^ W = A * Q ^ (W - B * finrank ℚ K) := by
      rw [mul_assoc, ← Real.rpow_add hQ0]
      ring_nf
    have h1 : A * t ^ finrank ℚ K < A * Q ^ (-(B * (finrank ℚ K : ℝ))) :=
      mul_lt_mul_of_pos_left hpow hA
    have h2 := mul_lt_mul_of_pos_right h1 hQW
    rwa [heq] at h2
  linarith

theorem _root_.Real.rpow_le_of_pow_le_rpow {x Q a b : ℝ} {d : ℕ} (hQ : 1 ≤ Q) (hx : 0 ≤ x)
    (hd : d ≠ 0) (h : x ^ d ≤ Q ^ a) (hab : a ≤ b * d) : x ≤ Q ^ b := by
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le one_pos hQ
  have h1 : Q ^ a ≤ (Q ^ b) ^ d := by
    rw [← Real.rpow_natCast (Q ^ b) d, ← Real.rpow_mul hQ0.le]
    exact Real.rpow_le_rpow_of_exponent_le hQ hab
  exact (pow_le_pow_iff_left₀ hx (Real.rpow_nonneg hQ0.le b) hd).1 (h.trans h1)

variable (Sfin L) in
open scoped Classical in

noncomputable def minimaThreshold : ℝ :=
  max (max 1 (pointHeightConst Sfin L))
    (max (2 ^ (finrank ℚ K * Fintype.card ι) *
      (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι) /
        approxConst Sfin L) 1)

open scoped Classical in

theorem exists_pos_forall_rpow_le_successiveMinimum_le
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) :
    ∃ B : ℝ, 0 < B ∧
      B ≤ Fintype.card ι * (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, |c w.1 i|
        + ∑ v ∈ Sfin, ∑ i, |c v.1 i| + 1) / finrank ℚ K ∧
      ∃ Q₁ : ℝ, 1 ≤ Q₁ ∧ Q₁ = minimaThreshold Sfin L ∧ ∀ Q : ℝ, Q₁ ≤ Q → ∀ j < Fintype.card ι,
        Q ^ (-B) ≤ successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) j ∧
          successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) j ≤ Q ^ B := by
  obtain ⟨B₀, hB₀, hB₀le, Q₁, hQ₁, hQ₁eq, hlow⟩ :=
    exists_pos_forall_rpow_le_successiveMinimum hLInf hLFin c
  set N := Fintype.card ι with hN
  set d := finrank ℚ K with hd
  have hd0 : 0 < d := finrank_pos
  have hN0 : 0 < N := Fintype.card_pos
  set Wa : ℝ := ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, |c w.1 i|
    + ∑ v ∈ Sfin, ∑ i, |c v.1 i| with hWa
  have hWa0 : 0 ≤ Wa := add_nonneg
    (Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ abs_nonneg _))
    (Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  have hWle : |approxWeight Sfin c| ≤ Wa := by
    rw [approxWeight]
    refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun w _ ↦ ?_)) ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun v _ ↦ Finset.abs_sum_le_sum_abs _ _)))
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  set A₂ : ℝ := 2 ^ (d * N) *
    (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ N) / approxConst Sfin L with hA₂
  set m : ℕ := N - 1 with hm
  have hmN : m + 1 = N := by omega
  set W : ℝ := approxWeight Sfin c with hW
  set B : ℝ := max B₀ ((|W| + B₀ * m * d + 1) / d) with hBdef
  have hB : 0 < B := lt_of_lt_of_le hB₀ (le_max_left _ _)
  have hBle : B ≤ N * (Wa + 1) / d := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
    have hmR : (m : ℝ) + 1 = N := by exact_mod_cast hmN
    have hB₀d : B₀ * d ≤ Wa + 1 := by rwa [le_div_iff₀ hd'] at hB₀le
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    refine max_le ?_ ?_
    · rw [le_div_iff₀ hd']
      nlinarith
    · rw [div_le_div_iff_of_pos_right hd']
      nlinarith [mul_le_mul_of_nonneg_left hB₀d hm0]
  refine ⟨B, hB, hBle, max Q₁ (max A₂ 1), le_trans hQ₁ (le_max_left _ _),
    by rw [hQ₁eq, minimaThreshold], fun Q hQ j hj ↦ ?_⟩
  have hQ1 : (1 : ℝ) ≤ Q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hQ
  have hQA₂ : A₂ ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hQ
  have hQQ₁ : Q₁ ≤ Q := le_trans (le_max_left _ _) hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le one_pos hQ1
  have hDt : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hDt
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  set μ : ℕ → ℝ := successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) with hμ
  have hmono : ∀ i j : ℕ, i ≤ j → j < N → μ i ≤ μ j := fun i j hij hjN ↦
    successiveMinimum_le_of_le _ (convex_approxBody L c Q) (fun z hz ↦ neg_mem_approxBody hz)
      ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
      (isBounded_approxBody hLInf c Q) hij hjN
  have hlow0 : Q ^ (-B₀) ≤ μ 0 := hlow Q hQQ₁
  have hlowj : ∀ i, i < N → Q ^ (-B₀) ≤ μ i := fun i hi ↦ le_trans hlow0 (hmono 0 i (by omega) hi)
  have hnneg : ∀ i, 0 ≤ μ i := fun i ↦ successiveMinimum_nonneg _ _ _
  have hupper : μ m ≤ Q ^ B := by
    have hprod := prod_successiveMinimum_approx_le hLInf hLFin c hQ0
    have hsplit : ∏ i ∈ Finset.range N, μ i = (∏ i ∈ Finset.range m, μ i) * μ m := by
      conv_lhs => rw [← hmN]
      rw [Finset.prod_range_succ]
    have hge : (Q ^ (-B₀)) ^ m ≤ ∏ i ∈ Finset.range m, μ i := by
      have := Finset.prod_le_prod₀ (s := Finset.range m) (f := fun _ ↦ Q ^ (-B₀)) (g := μ)
        (fun i _ ↦ Real.rpow_nonneg hQ0.le _)
        (fun i hi ↦ hlowj i (by rw [Finset.mem_range] at hi; omega))
      rwa [Finset.prod_const, Finset.card_range] at this
    have hmid : (Q ^ (-B₀)) ^ m * μ m ≤ ∏ i ∈ Finset.range N, μ i := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hge (hnneg _)
    have hpowle : ((Q ^ (-B₀)) ^ m * μ m) ^ d ≤ A₂ * Q ^ (-W) :=
      le_trans (pow_le_pow_left₀
        (mul_nonneg (pow_nonneg (Real.rpow_nonneg hQ0.le _) _) (hnneg _)) hmid d) hprod
    have hQpow : ((Q ^ (-B₀)) ^ m) ^ d = Q ^ (-(B₀ * m * d)) := by
      rw [← Real.rpow_natCast (Q ^ (-B₀)) m, ← Real.rpow_mul hQ0.le,
        ← Real.rpow_natCast (Q ^ (-B₀ * (m : ℝ))) d, ← Real.rpow_mul hQ0.le]
      ring_nf
    have h1 : Q ^ (-(B₀ * (m : ℝ) * d)) * μ m ^ d ≤ A₂ * Q ^ (-W) := by
      rw [← hQpow, ← mul_pow]
      exact hpowle
    have h2 : A₂ * Q ^ (-W) ≤ Q ^ (1 + |W|) := by
      have hle : Q ^ (-W) ≤ Q ^ |W| := Real.rpow_le_rpow_of_exponent_le hQ1 (neg_le_abs _)
      have h := mul_le_mul hQA₂ hle (Real.rpow_nonneg hQ0.le _) hQ0.le
      rwa [show Q * Q ^ |W| = Q ^ (1 + |W|) by rw [Real.rpow_add hQ0, Real.rpow_one]] at h
    have hkey : μ m ^ d ≤ Q ^ (|W| + B₀ * m * d + 1) := by
      have h4 : μ m ^ d = Q ^ (B₀ * (m : ℝ) * d) * (Q ^ (-(B₀ * (m : ℝ) * d)) * μ m ^ d) := by
        rw [← mul_assoc, ← Real.rpow_add hQ0, add_neg_cancel, Real.rpow_zero, one_mul]
      rw [h4]
      have h5 : Q ^ (B₀ * (m : ℝ) * d) * (Q ^ (-(B₀ * (m : ℝ) * d)) * μ m ^ d)
          ≤ Q ^ (B₀ * (m : ℝ) * d) * Q ^ (1 + |W|) :=
        mul_le_mul_of_nonneg_left (le_trans h1 h2) (Real.rpow_nonneg hQ0.le _)
      refine le_trans h5 (le_of_eq ?_)
      rw [← Real.rpow_add hQ0]
      ring_nf
    refine Real.rpow_le_of_pow_le_rpow hQ1 (hnneg _) hd0.ne' hkey ?_
    have hle : (|W| + B₀ * m * d + 1) / d ≤ B := le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at hle
    linarith
  refine ⟨le_trans (Real.rpow_le_rpow_of_exponent_le hQ1 ?_) (hlowj j hj),
    le_trans (hmono j m (by omega) (by omega)) hupper⟩
  have : B₀ ≤ B := le_max_left _ _
  linarith

end NumberField

end

end SubspaceVendoredSource104

/- Upstream proof source: DiophantineApproximation.WedgeExponentBound; private names suffixed STV105. -/
section SubspaceVendoredSource105

@[expose] public section

open Finset Module NumberField NumberField.mixedEmbedding exteriorPower

namespace Real

theorem abs_logb_le {Q X G : ℝ} (hQ : 1 < Q) (hX : 0 < X) (h1 : Q ^ (-G) ≤ X) (h2 : X ≤ Q ^ G) :
    |Real.logb Q X| ≤ G := by
  have hQ0 : (0 : ℝ) < Q := lt_trans one_pos hQ
  have hlogQ : 0 < Real.log Q := Real.log_pos hQ
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · rw [Real.logb, le_div_iff₀ hlogQ]
    have h := Real.log_le_log (Real.rpow_pos_of_pos hQ0 (-G)) h1
    rwa [Real.log_rpow hQ0] at h
  · rw [Real.logb, div_le_iff₀ hlogQ]
    have h := Real.log_le_log hX h2
    rwa [Real.log_rpow hQ0] at h

theorem le_div_of_rpow_pow_le {a W Q C : ℝ} {s N : ℕ} (hQ : 1 < Q) (hs : 0 < s)
    (hsN : s ≤ N ^ 2) (hW : W < 0) (hC : 1 ≤ C)
    (hlogQ : 2 * Real.log C ≤ (-W) * Real.log Q) (h : (Q ^ a) ^ s ≤ C * Q ^ W) :
    a ≤ W / (2 * (N : ℝ) ^ 2) := by
  have hQ0 : (0 : ℝ) < Q := lt_trans one_pos hQ
  have hlog : 0 < Real.log Q := Real.log_pos hQ
  have hpow : (Q ^ a) ^ s = Q ^ (a * s) := by
    rw [← Real.rpow_natCast (Q ^ a) s, ← Real.rpow_mul hQ0.le]
  rw [hpow] at h
  have hlogle : a * s * Real.log Q ≤ Real.log C + W * Real.log Q := by
    have hle := Real.log_le_log (Real.rpow_pos_of_pos hQ0 _) h
    rwa [Real.log_rpow hQ0, Real.log_mul (by linarith) (Real.rpow_pos_of_pos hQ0 W).ne',
      Real.log_rpow hQ0] at hle
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hsN' : (s : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hsN
  have hN0 : (0 : ℝ) < (N : ℝ) ^ 2 := lt_of_lt_of_le hs0 hsN'
  have hhalf : a * s ≤ W / 2 := by
    have : a * s * Real.log Q ≤ (W / 2) * Real.log Q := by nlinarith
    exact le_of_mul_le_mul_right (by linarith) hlog
  have hwc : a < 0 := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  have hstep : a * (2 * (N : ℝ) ^ 2) ≤ a * (2 * s) :=
    mul_le_mul_of_nonpos_left (by linarith) hwc.le
  nlinarith

end Real

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]

open scoped Classical in

noncomputable def wedgeWeightConst (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (C : ℝ) (p : ℕ) : ℝ :=
  max (max (C ^ (Fintype.card (Set.powersetCard ι p) * finrank ℚ K) *
      (2 ^ (finrank ℚ K * Fintype.card ι) *
        (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι) /
          approxConst Sfin L) ^ ((Fintype.card ι - 1).choose (p - 1))) 1 ^
      (Fintype.card ι ^ 2) *
    (2 ^ (finrank ℚ K * Fintype.card ι) / ((finrank ℚ K * Fintype.card ι).factorial *
      integralBasisHouse K ^ (finrank ℚ K * Fintype.card ι) * approxConst Sfin L))⁻¹) 1

omit [LinearOrder ι] in
open scoped Classical in

theorem exists_forall_approxWeight_wedgeExponent_le [Nonempty ι]
    {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {c : AbsoluteValue K ℝ → ι → ℝ}
    (hc : approxWeight Sfin c < 0) {C : ℝ} (hC : 0 < C) {k p : ℕ}
    (hkp : k + p = Fintype.card ι) (hp : 0 < p) :
    ∃ Q₂ : ℝ, 1 < Q₂ ∧ Q₂ = max 2 (Real.exp (2 * Real.log (wedgeWeightConst Sfin L C p) /
        (-approxWeight Sfin c))) ∧ ∀ Q : ℝ, Q₂ ≤ Q → ∀ R : ℕ, 1 ≤ R → R ≤ k →
      (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (k - 1) /
          successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k) ^ (Fintype.card ι - R)
        ≤ (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)
            (Fintype.card ι - 1))⁻¹ →
      ∀ c' : AbsoluteValue K ℝ → Set.powersetCard ι p → ℝ,
      Q ^ approxWeight Sfin c' =
        Q ^ ((Fintype.card ι - 1).choose (p - 1) * approxWeight Sfin c) *
          (C ^ Fintype.card (Set.powersetCard ι p) *
            (∏ j ∈ Finset.range (Fintype.card ι),
              successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) j) ^
                (Fintype.card ι - 1).choose (p - 1) *
              (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (k - 1) /
                successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k)) ^
            finrank ℚ K →
        approxWeight Sfin c' ≤ approxWeight Sfin c / (2 * (Fintype.card ι : ℝ) ^ 2) := by
  set N := Fintype.card ι with hN
  set d := finrank ℚ K with hd
  set W := approxWeight Sfin c with hW
  set M := Fintype.card (Set.powersetCard ι p) with hM
  set a₂ : ℝ := 2 ^ (d * N) *
    (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ N) / approxConst Sfin L with ha₂
  set C₁ : ℝ := C ^ (M * d) * a₂ ^ ((N - 1).choose (p - 1)) with hC₁
  set A₃ : ℝ := 2 ^ (d * N) / ((d * N).factorial * integralBasisHouse K ^ (d * N) *
    approxConst Sfin L) with hA₃
  have hconst : 0 < approxConst Sfin L := approxConst_pos hLInf hLFin
  have hA₃0 : 0 < A₃ := by
    have := zero_lt_one.trans_le (one_le_integralBasisHouse K)
    rw [hA₃]
    positivity
  have ha₂0 : 0 ≤ a₂ := by
    rw [ha₂]
    positivity
  have hC₁0 : 0 ≤ C₁ := by
    rw [hC₁]
    positivity
  set C₂ : ℝ := max (max C₁ 1 ^ (N ^ 2) * A₃⁻¹) 1 with hC₂
  have hC₂1 : 1 ≤ C₂ := le_max_right _ _
  have hC₂0 : 0 < C₂ := lt_of_lt_of_le one_pos hC₂1
  refine ⟨max 2 (Real.exp (2 * Real.log C₂ / (-W))), lt_of_lt_of_le one_lt_two (le_max_left _ _),
    by rw [hC₂, hC₁, ha₂, hA₃, wedgeWeightConst], fun Q hQ R hR1 hRk hjump c' hc' ↦ ?_⟩
  have hQ2 : (2 : ℝ) ≤ Q := le_trans (le_max_left _ _) hQ
  have hQ1 : (1 : ℝ) < Q := by linarith
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hlogQ : 2 * Real.log C₂ ≤ (-W) * Real.log Q := by
    have hexp : Real.exp (2 * Real.log C₂ / (-W)) ≤ Q := le_trans (le_max_right _ _) hQ
    have hle : 2 * Real.log C₂ / (-W) ≤ Real.log Q := by
      have := Real.log_le_log (Real.exp_pos _) hexp
      rwa [Real.log_exp] at this
    rw [div_le_iff₀ (by linarith)] at hle
    linarith
  set μ := successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) with hμ
  have hDt : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hDt
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  have hNpos : 0 < N := Fintype.card_pos
  have hkN : k < N := by omega
  have hμpos : ∀ j, j < N → 0 < μ j := fun j hj ↦
    successiveMinimum_pos _ (convex_approxBody L c Q) (fun z hz ↦ neg_mem_approxBody hz)
      ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
      (isBounded_approxBody hLInf c Q) hj
  set r : ℝ := μ (k - 1) / μ k with hr
  have hr0 : 0 ≤ r := le_of_lt (div_pos (hμpos _ (by omega)) (hμpos k hkN))
  set s : ℕ := N * (N - R) with hs
  have hs0 : 0 < s := Nat.mul_pos hNpos (by omega)
  have hsN : s ≤ N ^ 2 := by
    rw [hs, sq]
    exact Nat.mul_le_mul_left N (by omega)
  have hmink := le_successiveMinimum_approx_pow (Sfin := Sfin) (L := L) hLInf hLFin c hQ0
  have hchain : r ^ (d * s) ≤ A₃⁻¹ * Q ^ W := by
    have h1 : r ^ (d * s) = (r ^ (N - R)) ^ (d * N) := by
      rw [← pow_mul]
      congr 1
      rw [hs]
      ring
    have h2 : (r ^ (N - R)) ^ (d * N) ≤ ((μ (N - 1))⁻¹) ^ (d * N) :=
      pow_le_pow_left₀ (pow_nonneg hr0 _) hjump _
    have h4 : (μ (N - 1) ^ (d * N))⁻¹ ≤ (A₃ * Q ^ (-W))⁻¹ := inv_anti₀ (by positivity) hmink
    calc r ^ (d * s) = (r ^ (N - R)) ^ (d * N) := h1
      _ ≤ ((μ (N - 1))⁻¹) ^ (d * N) := h2
      _ = (μ (N - 1) ^ (d * N))⁻¹ := by rw [inv_pow]
      _ ≤ (A₃ * Q ^ (-W))⁻¹ := h4
      _ = A₃⁻¹ * Q ^ W := by rw [mul_inv, Real.rpow_neg hQ0.le, inv_inv]
  have hwedge := rpow_approxWeight_le_of_eq hLInf hLFin c hQ1 hC hkp hp hc'
  have hQw0 : (0 : ℝ) ≤ Q ^ approxWeight Sfin (c') :=
    (Real.rpow_pos_of_pos hQ0 _).le
  have hfinal : (Q ^ approxWeight Sfin (c')) ^ s ≤ C₂ * Q ^ W := by
    have h1 : (Q ^ approxWeight Sfin (c')) ^ s ≤ (C₁ * r ^ d) ^ s :=
      pow_le_pow_left₀ hQw0 hwedge s
    have h2 : (C₁ * r ^ d) ^ s = C₁ ^ s * r ^ (d * s) := by
      rw [mul_pow, ← pow_mul]
    have h3 : C₁ ^ s ≤ max C₁ 1 ^ (N ^ 2) :=
      le_trans (pow_le_pow_left₀ hC₁0 (le_max_left _ _) s)
        (pow_le_pow_right₀ (le_max_right _ _) hsN)
    have h4 : C₁ ^ s * r ^ (d * s) ≤ max C₁ 1 ^ (N ^ 2) * (A₃⁻¹ * Q ^ W) :=
      mul_le_mul h3 hchain (pow_nonneg hr0 _) (by positivity)
    have h5 : max C₁ 1 ^ (N ^ 2) * (A₃⁻¹ * Q ^ W) ≤ C₂ * Q ^ W := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQ0.le _)
    rw [h2] at h1
    linarith
  exact Real.le_div_of_rpow_pow_le hQ1 hs0 hsN hc hC₂1 hlogQ hfinal

end NumberField

end

end SubspaceVendoredSource105

/- Upstream proof source: DiophantineApproximation.WedgeRecovery; private names suffixed STV106. -/
section SubspaceVendoredSource106

@[expose] public section

open Finset Module

namespace Submodule

variable {K : Type*} [Field K] {ι : Type*} {N : ℕ}

theorem image_setOf_lt_eq_range {α : Type*} (x : Fin N → α) {k : ℕ} (hk : k ≤ N) :
    x '' {j : Fin N | (j : ℕ) < k} = Set.range fun i : Fin k ↦ x (Fin.castLE hk i) := by
  ext u
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Fin.castLE hk i, by simp, rfl⟩

theorem finrank_span_image_setOf_lt_le (x : Fin N → ι → K) {k : ℕ} (hk : k ≤ N) :
    finrank K (span K (x '' {j : Fin N | (j : ℕ) < k})) ≤ k := by
  rw [image_setOf_lt_eq_range x hk]
  simpa [Set.finrank] using finrank_range_le_card (R := K) fun i : Fin k ↦ x (Fin.castLE hk i)

theorem span_image_setOf_lt_ne_top [Fintype ι] (x : Fin (Fintype.card ι) → ι → K) {k : ℕ}
    (hk : k < Fintype.card ι) : span K (x '' {j | (j : ℕ) < k}) ≠ ⊤ := by
  intro htop
  have h := finrank_span_image_setOf_lt_le x hk.le
  rw [htop, finrank_top, finrank_fintype_fun_eq_card] at h
  omega

theorem span_image_add_sum_smul_eq (x : Fin N → ι → K) (ξ : Fin N → Fin N → K) (k : ℕ) :
    span K ((fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l) '' {j | (j : ℕ) < k})
      = span K (x '' {j | (j : ℕ) < k}) := by
  set y := fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l with hy
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
  · rintro _ ⟨j, hj, rfl⟩
    refine add_mem (subset_span ⟨j, hj, rfl⟩) (sum_mem fun l hl ↦ ?_)
    rw [Finset.mem_Iio] at hl
    have hlk : (l : ℕ) < k := lt_trans (Fin.lt_def.1 hl) hj
    exact smul_mem _ _ (subset_span ⟨l, hlk, rfl⟩)
  · have key : ∀ m : ℕ, ∀ j : Fin N, (j : ℕ) < m → (j : ℕ) < k →
        x j ∈ span K (y '' {j | (j : ℕ) < k}) := by
      intro m
      induction m with
      | zero => intro j hj; omega
      | succ m ih =>
        intro j hjm hjk
        have hxj : x j = y j - ∑ l ∈ Finset.Iio j, ξ j l • x l := by simp [hy]
        rw [hxj]
        refine sub_mem (subset_span ⟨j, hjk, rfl⟩) (sum_mem fun l hl ↦ ?_)
        rw [Finset.mem_Iio] at hl
        have hlj : (l : ℕ) < (j : ℕ) := Fin.lt_def.1 hl
        exact smul_mem _ _ (ih l (by omega) (by omega))
    rintro _ ⟨j, hj, rfl⟩
    exact key (j + 1) j (by omega) hj

end Submodule

namespace exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]

noncomputable def recoverSpan (p : ℕ) (U : Submodule K (Set.powersetCard ι p → K)) :
    Submodule K (ι → K) :=
  Submodule.span K {u : ι → K | ∀ (ω : Fin p → ι → K) (b : Fin p), ω b = u → plucker p ω ∈ U}

theorem recoverSpan_wedgeSpan {x : Fin (Fintype.card ι) → ι → K} (hx : LinearIndependent K x)
    {k p : ℕ} (h : k + p = Fintype.card ι) :
    recoverSpan p (wedgeSpan k p x) = Submodule.span K (x '' {j | (j : ℕ) < k}) := by
  have hset : {u : ι → K | ∀ (ω : Fin p → ι → K) (b : Fin p), ω b = u →
        plucker p ω ∈ wedgeSpan k p x}
      = (Submodule.span K (x '' {j | (j : ℕ) < k}) : Set (ι → K)) :=
    Set.ext fun u ↦ (mem_span_iff_forall_plucker_mem_wedgeSpan hx h u).symm
  rw [recoverSpan, hset, Submodule.span_eq]

end exteriorPower

end

end SubspaceVendoredSource106

/- Upstream proof source: DiophantineApproximation.WedgeDomainAt; private names suffixed STV107. -/
section SubspaceVendoredSource107

@[expose] public section

open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace exteriorPower

open scoped Pointwise

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

variable (K) in

noncomputable def unitConst : ℝ :=
  2 ^ finrank ℚ K * √|(discr K : ℝ)|

theorem one_le_unitConst : 1 ≤ unitConst K := by
  have hD : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (Real.one_le_sqrt.2 hD)

open scoped Classical in

theorem approxConst_proj (Sfin : Finset (FinitePlace K)) :
    approxConst Sfin (fun _ _ ↦ (LinearMap.proj () : Dual K (Unit → K))) =
      2 ^ InfinitePlace.nrRealPlaces K * Real.pi ^ InfinitePlace.nrComplexPlaces K /
        ZLattice.covolume (mixedEmbedding.integerLattice K) := by
  have hid : LinearMap.pi (fun _ : Unit ↦ (LinearMap.proj () : Dual K (Unit → K))) =
      LinearMap.id := rfl
  simp [approxConst, hid]

theorem exists_ne_zero_le_of_unitConst_le {B : InfinitePlace K → ℝ} (hB : ∀ w, 0 < B w)
    (h : unitConst K ≤ ∏ w, B w) :
    ∃ β : K, β ≠ 0 ∧ (∀ v : FinitePlace K, v β ≤ 1) ∧
      ∀ w : InfinitePlace K, w β ^ w.mult ≤ B w := by
  classical
  set L₀ : AbsoluteValue K ℝ → Unit → Dual K (Unit → K) := fun _ _ ↦ LinearMap.proj ()
    with hL₀
  set c : AbsoluteValue K ℝ → Unit → ℝ := fun a _ ↦
    Function.extend (fun w : InfinitePlace K ↦ w.1) (fun w ↦ Real.log (B w) / w.mult) 0 a
    with hc
  have hc' : ∀ (w : InfinitePlace K) i, c w.1 i = Real.log (B w) / w.mult := fun w i ↦
    Subtype.val_injective.extend_apply _ _ _
  set Q := Real.exp 1 with hQ
  have hQ0 : 0 < Q := Real.exp_pos 1
  have hLI : ∀ a, LinearIndependent K (L₀ a) := fun a ↦ linearIndependent_unique_iff.2 fun h0 ↦ by
    have := LinearMap.congr_fun h0 fun _ ↦ 1
    simp [hL₀] at this
  have hw : approxWeight ∅ c = ∑ w, Real.log (B w) := by
    rw [approxWeight, Finset.sum_empty, add_zero]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, hc' w ()]
    field_simp [w.mult_pos.ne']
  have hpow : ∀ (w : InfinitePlace K) (a : ℝ), 0 ≤ a → a ≤ Q ^ c w.1 () →
      a ^ w.mult ≤ B w := fun w a ha hle ↦ by
    have hm : (0 : ℝ) < w.mult := by exact_mod_cast w.mult_pos
    rw [hc' w (), hQ, Real.exp_one_rpow] at hle
    calc a ^ w.mult ≤ Real.exp (Real.log (B w) / w.mult) ^ w.mult := pow_le_pow_left₀ ha hle _
      _ = B w := by
          rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm.ne', Real.exp_log (hB w)]
  have hprod := prod_successiveMinimum_approx_le (Sfin := ∅) (L := L₀) (fun w ↦ hLI w.1)
    (fun v hv ↦ absurd hv (Finset.notMem_empty v)) c hQ0
  simp only [Fintype.card_unit, Finset.range_one, Finset.prod_singleton, mul_one, pow_one,
    Finset.prod_empty] at hprod
  rw [approxConst_proj, hw] at hprod
  have hQB : Q ^ (-∑ w, Real.log (B w)) = (∏ w, B w)⁻¹ := by
    rw [hQ, Real.exp_one_rpow, Real.exp_neg, Real.exp_sum]
    simp only [Real.exp_log (hB _)]
  rw [hQB] at hprod
  have hBpos : 0 < ∏ w, B w := Finset.prod_pos fun w _ ↦ hB w
  have hcov : ZLattice.covolume (mixedEmbedding.integerLattice K) ≤ √|(discr K : ℝ)| := by
    rw [mixedEmbedding.covolume_integerLattice]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
  have hcov0 := ZLattice.covolume_pos (mixedEmbedding.integerLattice K)
  have hpi : (1 : ℝ) ≤
      2 ^ InfinitePlace.nrRealPlaces K * Real.pi ^ InfinitePlace.nrComplexPlaces K :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
      (one_le_pow₀ (by linarith [Real.pi_gt_three]))
  have hRHS : 2 ^ finrank ℚ K /
      (2 ^ InfinitePlace.nrRealPlaces K * Real.pi ^ InfinitePlace.nrComplexPlaces K /
        ZLattice.covolume (mixedEmbedding.integerLattice K)) * (∏ w, B w)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hBpos, div_div_eq_mul_div]
    refine (div_le_of_le_mul₀ (by positivity) (zero_le_one.trans one_le_unitConst) ?_).trans h
    rw [unitConst]
    calc 2 ^ finrank ℚ K * ZLattice.covolume (mixedEmbedding.integerLattice K)
        ≤ 2 ^ finrank ℚ K * √|(discr K : ℝ)| := mul_le_mul_of_nonneg_left hcov (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hpi
  have hμ0 := successiveMinimum_nonneg (approxModule ∅ L₀ c Q) (approxBody L₀ c Q) 0
  have hμ : successiveMinimum (approxModule ∅ L₀ c Q) (approxBody L₀ c Q) 0 ≤ 1 :=
    (pow_le_one_iff_of_nonneg hμ0 (finrank_pos (R := ℚ) (M := K)).ne').1 (hprod.trans hRHS)
  rw [successiveMinimum_approx_le_one_iff (fun w ↦ hLI w.1)
    (fun v hv ↦ absurd hv (Finset.notMem_empty v)) c hQ0 (by simp)] at hμ
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ approxDomain ∅ L₀ c Q, y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : approxSpan ∅ L₀ c Q = ⊥ := Submodule.span_eq_bot.2 hcon
    rw [h0, finrank_bot] at hμ
    exact lt_irrefl _ hμ
  exact ⟨y (), fun h0 ↦ hy0 (_root_.funext fun _ ↦ h0), fun v ↦ hy.2.2 v (Finset.notMem_empty v) (),
    fun w ↦ hpow w _ (apply_nonneg _ _) (hy.1 w ())⟩

theorem exists_mult_dvd_finrank : ∃ w₀ : InfinitePlace K, w₀.mult ∣ finrank ℚ K := by
  by_cases h : ∃ w : InfinitePlace K, w.IsReal
  · obtain ⟨w, hw⟩ := h
    exact ⟨w, by simp [InfinitePlace.mult, hw]⟩
  · push Not at h
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    have hm : ∀ w : InfinitePlace K, w.mult = 2 := fun w ↦ by
      simp [InfinitePlace.mult, h w]
    refine ⟨w, ?_⟩
    rw [hm, ← InfinitePlace.sum_mult_eq]
    exact Finset.dvd_sum fun w _ ↦ by rw [hm]

theorem exists_balance (w₀ : InfinitePlace K) {a : ℕ} (ha : a * w₀.mult = finrank ℚ K) {μ : ℝ}
    (hμ : 0 < μ) :
    ∃ β : K, β ≠ 0 ∧ (∀ v : FinitePlace K, v β ≤ 1) ∧
      (∀ w : InfinitePlace K, w ≠ w₀ → w β * μ ≤ 1) ∧ w₀ β ≤ unitConst K * μ ^ (a - 1) := by
  classical
  set U := unitConst K with hU
  have hU1 : 1 ≤ U := one_le_unitConst
  have hm₀ : 0 < w₀.mult := w₀.mult_pos
  set B : InfinitePlace K → ℝ := fun w ↦
    if w = w₀ then (U * μ ^ (a - 1)) ^ w₀.mult else μ⁻¹ ^ w.mult with hB
  have hBpos : ∀ w, 0 < B w := fun w ↦ by
    simp only [hB]
    split_ifs <;> positivity
  have hsum : ∑ w ∈ Finset.univ.erase w₀, w.mult = (a - 1) * w₀.mult := by
    have h1 := Finset.add_sum_erase Finset.univ (fun w : InfinitePlace K ↦ w.mult)
      (Finset.mem_univ w₀)
    rw [InfinitePlace.sum_mult_eq, ← ha] at h1
    rw [Nat.sub_mul, one_mul]
    omega
  have hprod : ∏ w, B w = U ^ w₀.mult := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w₀)]
    have h2 : ∏ w ∈ Finset.univ.erase w₀, B w = μ⁻¹ ^ ((a - 1) * w₀.mult) := by
      rw [← hsum, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun w hw ↦ by
        simp only [hB, Finset.ne_of_mem_erase hw, ↓reduceIte]
    rw [h2]
    simp only [hB, ↓reduceIte]
    rw [pow_mul, ← mul_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ hμ.ne', one_pow, mul_one]
  obtain ⟨β, hβ0, hβint, hβ⟩ := exists_ne_zero_le_of_unitConst_le hBpos
    (hprod ▸ le_self_pow₀ hU1 hm₀.ne')
  refine ⟨β, hβ0, hβint, fun w hw ↦ ?_, ?_⟩
  · have h := hβ w
    simp only [hB, hw, ↓reduceIte] at h
    have := (pow_le_pow_iff_left₀ (apply_nonneg _ _) (by positivity) w.mult_pos.ne').1 h
    calc w β * μ ≤ μ⁻¹ * μ := mul_le_mul_of_nonneg_right this hμ.le
      _ = 1 := inv_mul_cancel₀ hμ.ne'
  · have h := hβ w₀
    simp only [hB, ↓reduceIte] at h
    exact (pow_le_pow_iff_left₀ (apply_nonneg _ _) (by positivity) hm₀.ne').1 h

omit [NumberField K] in

theorem linearIndependent_smul_of_ne_zero {κ V : Type*} [AddCommGroup V] [Module K V]
    {x : κ → V} (hx : LinearIndependent K x) {β : κ → K} (hβ : ∀ j, β j ≠ 0) :
    LinearIndependent K fun j ↦ β j • x j := by
  have := hx.units_smul fun j ↦ Units.mk0 (β j) (hβ j)
  convert this using 1
  funext j
  simp [Units.smul_def]

omit [NumberField K] in

theorem span_image_smul_of_ne_zero {κ V : Type*} [AddCommGroup V] [Module K V] (x : κ → V)
    {β : κ → K} (hβ : ∀ j, β j ≠ 0) (S : Set κ) :
    Submodule.span K ((fun j ↦ β j • x j) '' S) = Submodule.span K (x '' S) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨j, hj, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  · rintro _ ⟨j, hj, rfl⟩
    have h : x j = (β j)⁻¹ • (β j • x j) := by rw [smul_smul, inv_mul_cancel₀ (hβ j), one_smul]
    rw [SetLike.mem_coe, h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

open scoped Classical in

noncomputable def wedgeExponentAt (c : AbsoluteValue K ℝ → ι → ℝ) (w₀ : InfinitePlace K) (a : ℕ)
    (π : Fin (Fintype.card ι) ≃ ι) (μ : ℕ → ℝ) (C Q : ℝ) (k p : ℕ) (v : AbsoluteValue K ℝ)
    (T : Set.powersetCard ι p) : ℝ :=
  ∑ t ∈ (T : Finset ι), c v t + if IsNonarchimedean v then 0 else
    Real.logb Q C + if v = w₀.1 then Real.logb Q ((∏ t ∈ (T : Finset ι), μ (π.symm t)) *
      if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then μ (k - 1) / μ k else 1) * a else 0

section Exponent

variable {c : AbsoluteValue K ℝ → ι → ℝ} {w₀ : InfinitePlace K} {a : ℕ}
  {π : Fin (Fintype.card ι) ≃ ι} {μ : ℕ → ℝ} {C Q : ℝ} {k p : ℕ}

omit [NumberField K] in
open scoped Classical in
private theorem rpow_wedgeExponentAt_of_isNonarchimedean_STV107 (hQ : 0 < Q) {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (T : Set.powersetCard ι p) :
    Q ^ wedgeExponentAt c w₀ a π μ C Q k p v T = ∏ t ∈ (T : Finset ι), Q ^ c v t := by
  simp only [wedgeExponentAt, hv, ↓reduceIte, add_zero]
  exact Real.rpow_sum_of_pos hQ _ _

omit [NumberField K] in
open scoped Classical in
private theorem rpow_wedgeExponentAt_of_not_isNonarchimedean_STV107 (hQ : 0 < Q) (hQ1 : Q ≠ 1)
    (hC : 0 < C) {v : AbsoluteValue K ℝ} (hv : ¬ IsNonarchimedean v) (T : Set.powersetCard ι p)
    (hpos : v = w₀.1 → 0 < (∏ t ∈ (T : Finset ι), μ (π.symm t)) *
      if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then μ (k - 1) / μ k else 1) :
    Q ^ wedgeExponentAt c w₀ a π μ C Q k p v T = (∏ t ∈ (T : Finset ι), Q ^ c v t) *
      (C * if v = w₀.1 then ((∏ t ∈ (T : Finset ι), μ (π.symm t)) *
        if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then μ (k - 1) / μ k else 1) ^ a
      else 1) := by
  by_cases hw : v = w₀.1
  · have h := hpos hw
    subst hw
    simp only [wedgeExponentAt, hv, ↓reduceIte]
    rw [Real.rpow_add hQ, Real.rpow_sum_of_pos hQ, Real.rpow_add hQ, Real.rpow_logb hQ hQ1 hC,
      Real.rpow_mul_natCast hQ.le, Real.rpow_logb hQ hQ1 h]
  · simp only [wedgeExponentAt, hv, hw, ↓reduceIte, add_zero]
    rw [Real.rpow_add hQ, Real.rpow_sum_of_pos hQ, Real.rpow_logb hQ hQ1 hC, mul_one]

end Exponent

variable (K) in

noncomputable def pluckerConstAt (N : ℕ) : ℝ :=
  pluckerConst K N * unitConst K ^ N

variable (K ι) in
open scoped Classical in

theorem exists_plucker_mem_approxDomain_wedgeForms_at : ∃ C : ℝ, 0 < C ∧
    C = pluckerConstAt K (Fintype.card ι) ∧
    ∀ (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)),
    (∀ w : InfinitePlace K, LinearIndependent K (L w.1)) →
    (∀ v ∈ Sfin, LinearIndependent K (L v.1)) →
    ∀ (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ), 1 < Q →
    ∀ (w₀ : InfinitePlace K) (a : ℕ), a * w₀.mult = finrank ℚ K →
    ∀ (x : Fin (Fintype.card ι) → ι → K), LinearIndependent K x →
    ∀ μ : ℕ → ℝ, MonotoneOn μ (Set.Iio (Fintype.card ι)) →
    (∀ j < Fintype.card ι, 0 < μ j) →
    (∀ j, x j ∈ approxModule Sfin L c Q ∧
      (fun i ↦ mixedEmbedding K (x j i)) ∈ μ j • approxBody L c Q) →
    ∃ β : Fin (Fintype.card ι) → K, (∀ j, β j ≠ 0) ∧
      ∃ ξ : Fin (Fintype.card ι) → Fin (Fintype.card ι) → K,
      (∀ i j, ∀ v : FinitePlace K, v ∉ Sfin → v (ξ i j) ≤ 1) ∧
      ∃ π : Fin (Fintype.card ι) ≃ ι, ∀ k p : ℕ,
        ∀ J : Set.powersetCard (Fin (Fintype.card ι)) p, (∃ j ∈ J, (j : ℕ) < k) →
          plucker p ((fun j ↦ β j • x j + ∑ l ∈ Finset.Iio j, ξ j l • (β l • x l)) ∘
              Set.powersetCard.ofFinEmbEquiv.symm J) ∈
            approxDomain Sfin (fun v ↦ wedgeForms (L v) p)
              (wedgeExponentAt c w₀ a π μ C Q k p) Q := by
  obtain ⟨CE, hCE, hCEeq, hev⟩ := exists_evertse K ι
  set N := Fintype.card ι with hN
  set U := unitConst K with hU
  have hU1 : 1 ≤ U := one_le_unitConst
  refine ⟨N.factorial * max 1 CE ^ N * U ^ N, by positivity,
    by rw [hCEeq, pluckerConstAt, pluckerConst], ?_⟩
  intro Sfin L hLInf hLFin c Q hQ w₀ a ha x hx μ hμm hμp hxm
  classical
  have hQ0 : 0 < Q := by linarith
  have hna : ∀ v : FinitePlace K, IsNonarchimedean v.1 := fun v a b ↦ v.add_le a b
  have hw₀na : ¬ IsNonarchimedean w₀.1 := InfinitePlace.not_isNonarchimedean w₀
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0, zero_mul] at ha
      exact absurd ha.symm (finrank_pos (R := ℚ) (M := K)).ne'
    · exact h0

  choose β hβ0 hβint hβw hβw₀ using fun j : Fin N ↦ exists_balance w₀ ha (hμp j j.2)
  set g : Fin N → ι → K := fun j ↦ β j • x j with hg
  have hgind : LinearIndependent K g := linearIndependent_smul_of_ne_zero hx hβ0

  set μ₀ : ℕ → ℝ := fun j ↦ U * μ j ^ a with hμ₀
  have hμ₀m : MonotoneOn μ₀ (Set.Iio N) := fun i hi j hj hij ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hμp i hi).le (hμm hi hj hij) a) (by positivity)
  have hμ₀p : ∀ j < N, 0 < μ₀ j := fun j hj ↦ by have := hμp j hj; positivity
  set μ' : AbsoluteValue K ℝ → Fin N → ℝ := fun v j ↦ if v = w₀.1 then μ₀ j else 1 with hμ'
  set ν : AbsoluteValue K ℝ → ι → ℝ := fun v i ↦ Q ^ c v i with hν
  have hmono : ∀ v, Monotone (μ' v) := fun v i j hij ↦ by
    by_cases hv : v = w₀.1
    · simp only [hμ', hv, ↓reduceIte]
      exact hμ₀m i.2 j.2 hij
    · simp [hμ', hv]
  have hLg : ∀ (l : Dual K (ι → K)) j, l (g j) = β j * l (x j) := fun l j ↦ by
    simp only [hg, map_smul, smul_eq_mul]
  have hinf : ∀ (w : InfinitePlace K) i j, w (L w.1 i (g j)) ≤ ν w.1 i * μ' w.1 j := by
    intro w i j
    have h := ((mem_smul_approxBody_iff (hμp j j.2)).1 (hxm j).2) w i
    rw [normAtPlace_sum_mixedEmbedding] at h
    rw [hLg, map_mul]
    by_cases hw : w = w₀
    · subst hw
      simp only [hμ', hν, hμ₀, ↓reduceIte]
      calc w (β j) * w (L w.1 i (x j)) ≤ (U * μ j ^ (a - 1)) * (μ j * Q ^ c w.1 i) :=
            mul_le_mul (hβw₀ j) h (apply_nonneg _ _) (by have := hμp j j.2; positivity)
        _ = Q ^ c w.1 i * (U * μ j ^ a) := by
            rw [← Nat.sub_add_cancel ha1, pow_succ, Nat.add_sub_cancel]; ring
    · have hw' : w.1 ≠ w₀.1 := fun h ↦ hw (Subtype.ext h)
      simp only [hμ', hν, hw', ↓reduceIte, mul_one]
      calc w (β j) * w (L w.1 i (x j)) ≤ w (β j) * (μ j * Q ^ c w.1 i) :=
            mul_le_mul_of_nonneg_left h (apply_nonneg _ _)
        _ = (w (β j) * μ j) * Q ^ c w.1 i := by ring
        _ ≤ 1 * Q ^ c w.1 i :=
            mul_le_mul_of_nonneg_right (hβw j w hw) (Real.rpow_pos_of_pos hQ0 _).le
        _ = Q ^ c w.1 i := one_mul _
  have hvw₀ : ∀ v : FinitePlace K, v.1 ≠ w₀.1 := fun v h ↦ hw₀na (h ▸ hna v)
  have hfin : ∀ v ∈ Sfin, ∀ i j, v (L v.1 i (g j)) ≤ ν v.1 i * μ' v.1 j := by
    intro v hv i j
    have h := (hxm j).1.1 v hv i
    rw [abs_of_pos hQ0] at h
    simp only [hμ', hν, hvw₀ v, ↓reduceIte, mul_one]
    rw [hLg, FinitePlace.coe_apply, map_mul, ← FinitePlace.coe_apply, ← FinitePlace.coe_apply]
    calc v (β j) * v (L v.1 i (x j)) ≤ 1 * Q ^ c v.1 i :=
          mul_le_mul (hβint j v) h (apply_nonneg _ _) zero_le_one
      _ = Q ^ c v.1 i := one_mul _
  obtain ⟨ξ, hξ, π, hπinf, hπfin⟩ := hev Sfin L hLInf hLFin g hgind μ' ν hmono
    (fun v i ↦ Real.rpow_pos_of_pos hQ0 _) hinf hfin
  refine ⟨β, hβ0, ξ, hξ, π w₀.1, fun k p J hJ ↦ ?_⟩
  set y := fun j ↦ g j + ∑ l ∈ Finset.Iio j, ξ j l • g l with hy
  change plucker p (y ∘ Set.powersetCard.ofFinEmbEquiv.symm J) ∈ _
  have hpN : p ≤ N := by
    have := Finset.card_le_univ (J : Finset (Fin N))
    rwa [Set.powersetCard.card_eq, Fintype.card_fin] at this
  obtain ⟨j₀, hj₀J, hj₀k⟩ := hJ
  obtain ⟨b₀, -⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J j₀).2 hj₀J
  have hν0 : ∀ v i, 0 ≤ ν v i := fun v i ↦ (Real.rpow_pos_of_pos hQ0 _).le
  have hC0 : 0 < N.factorial * max 1 CE ^ N * U ^ N := by positivity
  have hEC : (N.factorial : ℝ) * max 1 CE ^ N ≤ N.factorial * max 1 CE ^ N * U ^ N :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hU1)

  have hperm : ∀ (T : Set.powersetCard ι p) (σ : Equiv.Perm (Fin p)) (f : ι → ℝ),
      ∏ b, f (Set.powersetCard.ofFinEmbEquiv.symm T (σ b)) = ∏ t ∈ (T : Finset ι), f t :=
    fun T σ f ↦ (Equiv.prod_comp σ fun a ↦ f (Set.powersetCard.ofFinEmbEquiv.symm T a)).trans
      (Set.powersetCard.prod_comp_ofFinEmbEquiv_symm T f)
  refine ⟨fun w T ↦ ?_, fun v hv T ↦ ?_, fun v hv s ↦ ?_⟩
  · 
    set P : Prop := ∀ t ∈ (T : Finset ι), k ≤ ((π w₀.1).symm t : ℕ) with hPdef
    have hμT : 0 < ∏ t ∈ (T : Finset ι), μ ((π w₀.1).symm t) :=
      Finset.prod_pos fun t _ ↦ hμp _ ((π w₀.1).symm t).2
    have hρ : 0 < if P then μ (k - 1) / μ k else 1 := by
      split_ifs with hP
      · obtain ⟨a', -⟩ : ∃ a' : Fin p, True := ⟨⟨0, by have := b₀.2; omega⟩, trivial⟩
        have hk := hP (Set.powersetCard.ofFinEmbEquiv.symm T a')
          ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T _).1 ⟨a', rfl⟩)
        have hkN := ((π w₀.1).symm (Set.powersetCard.ofFinEmbEquiv.symm T a')).2
        exact div_pos (hμp _ (by omega)) (hμp _ (by omega))
      · exact one_pos
    rw [rpow_wedgeExponentAt_of_not_isNonarchimedean_STV107 hQ0 hQ.ne' hC0
      (InfinitePlace.not_isNonarchimedean w) T fun _ ↦ mul_pos hμT hρ]
    have hQT : 0 ≤ ∏ t ∈ (T : Finset ι), Q ^ c w.1 t :=
      Finset.prod_nonneg fun t _ ↦ (Real.rpow_pos_of_pos hQ0 _).le
    by_cases hw : w = w₀
    · subst hw
      have hy : ∀ i j, w.1 (L w.1 (π w.1 i) (y j)) ≤ CE * ν w.1 (π w.1 i) * min (μ₀ i) (μ₀ j) := by
        intro i j
        have h := hπinf w i j
        simp only [hμ', ↓reduceIte] at h
        exact h
      refine (apply_wedgeForms_plucker_le w.1 (L w.1) (π w.1) hμ₀m hμ₀p (hν0 w.1) hCE hy J
        ⟨j₀, hj₀J, hj₀k⟩ T).trans ?_
      simp only [↓reduceIte]

      have hjump : (if P then μ₀ (k - 1) / μ₀ k else 1) =
          (if P then μ (k - 1) / μ k else 1) ^ a := by
        split_ifs
        · simp only [hμ₀]
          rw [div_pow, mul_div_mul_left _ _ (by positivity : U ≠ 0)]
        · rw [one_pow]
      have hprodT : ∏ t ∈ (T : Finset ι), μ₀ ((π w.1).symm t) =
          U ^ p * (∏ t ∈ (T : Finset ι), μ ((π w.1).symm t)) ^ a := by
        simp only [hμ₀]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Set.powersetCard.card_eq,
          Finset.prod_pow]
      rw [hjump, hprodT]
      have hUp : U ^ p ≤ U ^ N := pow_le_pow_right₀ hU1 hpN
      have hX : 0 ≤ ((∏ t ∈ (T : Finset ι), μ ((π w.1).symm t)) *
          if P then μ (k - 1) / μ k else 1) ^ a := by positivity
      calc (N.factorial : ℝ) * max 1 CE ^ N * ((∏ t ∈ (T : Finset ι), ν w.1 t) *
            ((if P then μ (k - 1) / μ k else 1) ^ a *
              (U ^ p * (∏ t ∈ (T : Finset ι), μ ((π w.1).symm t)) ^ a)))
          = (∏ t ∈ (T : Finset ι), Q ^ c w.1 t) * ((N.factorial * max 1 CE ^ N * U ^ p) *
              ((∏ t ∈ (T : Finset ι), μ ((π w.1).symm t)) *
                if P then μ (k - 1) / μ k else 1) ^ a) := by
            rw [mul_pow]; ring
        _ ≤ _ := by gcongr
    · have hw' : w.1 ≠ w₀.1 := fun h ↦ hw (Subtype.ext h)
      have hy : ∀ i j, w.1 (L w.1 (π w.1 i) (y j)) ≤
          CE * ν w.1 (π w.1 i) * min ((fun _ ↦ (1 : ℝ)) i) ((fun _ ↦ (1 : ℝ)) j) := by
        intro i j
        have h := hπinf w i j
        simp only [hμ', hw', ↓reduceIte] at h
        exact h
      refine (apply_wedgeForms_plucker_le w.1 (L w.1) (π w.1) (μ := fun _ ↦ 1)
        (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ ↦ one_pos) (hν0 w.1) hCE hy J
        ⟨j₀, hj₀J, hj₀k⟩ T).trans ?_
      simp only [hw', ↓reduceIte, div_one, ite_self, Finset.prod_const_one, mul_one]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hEC hQT
  · 
    rw [wedgeForms_plucker, rpow_wedgeExponentAt_of_isNonarchimedean_STV107 hQ0 (hna v) T]
    refine AbsoluteValue.apply_det_le_of_isNonarchimedean (hna v) _
      (Finset.prod_nonneg fun t _ ↦ (Real.rpow_pos_of_pos hQ0 _).le) fun σ ↦ ?_
    rw [← hperm T σ fun t ↦ Q ^ c v.1 t]
    refine Finset.prod_le_prod₀ (fun b _ ↦ v.1.nonneg _) fun b _ ↦ ?_
    have h := hπfin v hv ((π v.1).symm (Set.powersetCard.ofFinEmbEquiv.symm T (σ b)))
      (Set.powersetCard.ofFinEmbEquiv.symm J b)
    simp only [Equiv.apply_symm_apply, hμ', hν, hvw₀ v, ↓reduceIte, min_self, mul_one] at h
    exact h
  · 
    have hgint : ∀ j i, v (g j i) ≤ 1 := fun j i ↦ by
      simp only [hg, Pi.smul_apply, smul_eq_mul]
      rw [FinitePlace.coe_apply, map_mul, ← FinitePlace.coe_apply, ← FinitePlace.coe_apply]
      calc v (β j) * v (x j i) ≤ 1 * 1 :=
            mul_le_mul (hβint j v) ((hxm j).1.2 v hv i) (apply_nonneg _ _) zero_le_one
        _ = 1 := one_mul 1
    have hyint : ∀ j i, v (y j i) ≤ 1 := fun j i ↦ by
      simp only [hy, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine (hna v _ _).trans (max_le (hgint j i) ?_)
      refine Finset.sum_induction _ (fun z ↦ v z ≤ 1)
        (fun a b ha hb ↦ (hna v a b).trans (max_le ha hb)) (by simp) fun l _ ↦ ?_
      rw [FinitePlace.coe_apply, map_mul, ← FinitePlace.coe_apply, ← FinitePlace.coe_apply]
      calc v (ξ j l) * v (g l i) ≤ 1 * 1 :=
            mul_le_mul (hξ j l v hv) (hgint l i) (apply_nonneg _ _) zero_le_one
        _ = 1 := one_mul 1
    exact apply_plucker_le_one (hna v) (fun b i ↦ hyint _ i) s

open scoped Classical in

theorem rpow_approxWeight_wedgeExponentAt (Sfin : Finset (FinitePlace K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (w₀ : InfinitePlace K) {a : ℕ}
    (ha : a * w₀.mult = finrank ℚ K) (π : Fin (Fintype.card ι) ≃ ι) {μ : ℕ → ℝ} {C Q : ℝ}
    {k p : ℕ} (hQ : 1 < Q) (hC : 0 < C) (hμ : ∀ j < Fintype.card ι, 0 < μ j)
    (h : k + p = Fintype.card ι) (hp : 0 < p) :
    Q ^ approxWeight Sfin (wedgeExponentAt c w₀ a π μ C Q k p) =
      Q ^ ((Fintype.card ι - 1).choose (p - 1) * approxWeight Sfin c) *
        (C ^ Fintype.card (Set.powersetCard ι p) *
          (∏ j ∈ Finset.range (Fintype.card ι), μ j) ^ (Fintype.card ι - 1).choose (p - 1) *
            (μ (k - 1) / μ k)) ^ finrank ℚ K := by
  have hQ0 : 0 < Q := by linarith
  set e := (Fintype.card ι - 1).choose (p - 1) with he
  set M := Fintype.card (Set.powersetCard ι p) with hM
  set r := μ (k - 1) / μ k with hr
  have hr0 : 0 < r := div_pos (hμ _ (by omega)) (hμ _ (by omega))
  set Y : ℝ := (∏ j ∈ Finset.range (Fintype.card ι), μ j) ^ e * r with hY
  have hprod : 0 < ∏ j ∈ Finset.range (Fintype.card ι), μ j :=
    Finset.prod_pos fun j hj ↦ hμ j (Finset.mem_range.1 hj)
  have hY0 : 0 < Y := by positivity
  set X : Set.powersetCard ι p → ℝ := fun T ↦ (∏ t ∈ (T : Finset ι), μ (π.symm t)) *
    if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then r else 1 with hX
  have hX0 : ∀ T, 0 < X T := fun T ↦ by
    have : 0 < ∏ t ∈ (T : Finset ι), μ (π.symm t) :=
      Finset.prod_pos fun t _ ↦ hμ _ (π.symm t).2
    simp only [hX]
    split_ifs <;> positivity
  have hprodX : ∏ T, X T = Y := by
    rw [Finset.prod_mul_distrib, Set.powersetCard.prod_prod_mem _ hp, prod_symm_eq_prod_range,
      prod_ite_topBlock _ h]
  have hfin : ∀ v : FinitePlace K, ∑ T : Set.powersetCard ι p,
      wedgeExponentAt c w₀ a π μ C Q k p v.1 T = e * ∑ i, c v.1 i := fun v ↦ by
    have hna : IsNonarchimedean v.1 := fun a b ↦ v.add_le a b
    simp only [wedgeExponentAt, hna, ↓reduceIte, add_zero]
    rw [Set.powersetCard.sum_sum_mem _ hp, nsmul_eq_mul]
  have hinf : ∀ w : InfinitePlace K, ∑ T : Set.powersetCard ι p,
      wedgeExponentAt c w₀ a π μ C Q k p w.1 T =
        e * ∑ i, c w.1 i + (M * Real.logb Q C + if w = w₀ then Real.logb Q Y * a else 0) := by
    intro w
    simp only [wedgeExponentAt, InfinitePlace.not_isNonarchimedean w, ↓reduceIte]
    rw [Finset.sum_add_distrib, Set.powersetCard.sum_sum_mem _ hp, nsmul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 2
    by_cases hw : w = w₀
    · have hw' : w.1 = w₀.1 := congrArg Subtype.val hw
      simp only [hw, ↓reduceIte]
      rw [← Finset.sum_mul, ← hprodX, Real.logb_prod _ _ fun T _ ↦ (hX0 T).ne']
    · have hw' : w.1 ≠ w₀.1 := fun h ↦ hw (Subtype.ext h)
      simp only [hw', hw, ↓reduceIte, Finset.sum_const_zero]
  have hw : approxWeight Sfin (wedgeExponentAt c w₀ a π μ C Q k p) =
      e * approxWeight Sfin c + Real.logb Q (C ^ M * Y) * finrank ℚ K := by
    have h1 : ∀ w : InfinitePlace K, (w.mult : ℝ) *
        (e * ∑ i, c w.1 i + (M * Real.logb Q C + if w = w₀ then Real.logb Q Y * a else 0)) =
        e * (w.mult * ∑ i, c w.1 i) + M * Real.logb Q C * w.mult +
          if w = w₀ then Real.logb Q Y * (a * w₀.mult) else 0 := fun w ↦ by
      split_ifs with hw
      · subst hw; ring
      · ring
    simp only [approxWeight, hinf, hfin, h1, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Nat.cast_mul, ha, ← InfinitePlace.sum_mult_eq, Nat.cast_sum,
      Real.logb_mul (by positivity) hY0.ne', Real.logb_pow]
    ring
  rw [hw, Real.rpow_add hQ0, Real.rpow_mul_natCast hQ0.le, Real.rpow_logb hQ0 hQ.ne'
    (by positivity), mul_assoc (C ^ M)]

end NumberField

end

end SubspaceVendoredSource107

/- Upstream proof source: DiophantineApproximation.ExponentGrid; private names suffixed STV108. -/
section SubspaceVendoredSource108

@[expose] public section

open Finset Module NumberField NumberField.mixedEmbedding

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

variable {ρ : Type*}

section Grid

variable [Fintype ρ] {Sfin : Finset (FinitePlace K)}
  {L : AbsoluteValue K ℝ → ρ → Dual K (ρ → K)} {f g : AbsoluteValue K ℝ → ρ → ℝ} {Q : ℝ}

omit [Fintype ρ] in

theorem approxDomain_subset_of_le (hQ : 1 ≤ Q)
    (hinf : ∀ (w : InfinitePlace K) (i : ρ), f w.1 i ≤ g w.1 i)
    (hfin : ∀ v ∈ Sfin, ∀ i : ρ, f v.1 i ≤ g v.1 i) :
    approxDomain Sfin L f Q ⊆ approxDomain Sfin L g Q := by
  rintro x ⟨h1, h2, h3⟩
  exact ⟨fun w i ↦ (h1 w i).trans (Real.rpow_le_rpow_of_exponent_le hQ (hinf w i)),
    fun v hv i ↦ (h2 v hv i).trans (Real.rpow_le_rpow_of_exponent_le hQ (hfin v hv i)),
    h3⟩

end Grid

section GridExponent

variable {γ : ℝ} {cT e : AbsoluteValue K ℝ → ρ → ℝ}

open scoped Classical in

noncomputable def gridExponent (cT : AbsoluteValue K ℝ → ρ → ℝ) (γ : ℝ)
    (g : InfinitePlace K → ρ → ℤ) : AbsoluteValue K ℝ → ρ → ℝ :=
  fun v T ↦ cT v T + γ * ∑ w : InfinitePlace K, if w.1 = v then (g w T : ℝ) else 0

open scoped Classical in

theorem gridExponent_infinitePlace (cT : AbsoluteValue K ℝ → ρ → ℝ)
    (g : InfinitePlace K → ρ → ℤ) (w₀ : InfinitePlace K) (T : ρ) :
    gridExponent cT γ g w₀.1 T = cT w₀.1 T + γ * (g w₀ T : ℝ) := by
  have hsum : (∑ w : InfinitePlace K, if w.1 = w₀.1 then (g w T : ℝ) else 0) = (g w₀ T : ℝ) := by
    rw [Finset.sum_eq_single w₀ (fun w _ hw ↦ ?_) (fun h ↦ absurd (Finset.mem_univ w₀) h)]
    · simp
    · simp only [ite_eq_right_iff]
      exact fun hc ↦ absurd (Subtype.ext hc) hw
  rw [gridExponent, hsum]

open scoped Classical in

theorem gridExponent_of_forall_ne (cT : AbsoluteValue K ℝ → ρ → ℝ)
    (g : InfinitePlace K → ρ → ℤ) {v : AbsoluteValue K ℝ} (hv : ∀ w : InfinitePlace K, w.1 ≠ v)
    (T : ρ) : gridExponent cT γ g v T = cT v T := by
  have hsum : (∑ w : InfinitePlace K, if w.1 = v then (g w T : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    simp only [ite_eq_right_iff]
    exact fun hc ↦ absurd hc (hv w)
  rw [gridExponent, hsum, mul_zero, add_zero]

open scoped Classical in

noncomputable def roundExponent (cT e : AbsoluteValue K ℝ → ρ → ℝ) (γ : ℝ) :
    InfinitePlace K → ρ → ℤ :=
  fun w T ↦ ⌈(e w.1 T - cT w.1 T) / γ⌉

end GridExponent

end NumberField

end

end SubspaceVendoredSource108

/- Upstream proof source: DiophantineApproximation.MinimaGrid; private names suffixed STV109. -/
section SubspaceVendoredSource109

@[expose] public section

open Finset Module NumberField

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]

open scoped Classical in

noncomputable def minimaGrid (w₀ : InfinitePlace K) (a k p : ℕ) (π : Fin (Fintype.card ι) ≃ ι)
    (z j : ℤ) (b : Fin (Fintype.card ι) → ℤ) : InfinitePlace K → Set.powersetCard ι p → ℤ :=
  fun w T ↦ z + if w = w₀ then a * (∑ t ∈ (T : Finset ι), b (π.symm t) +
    if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then j else 0) else 0

def minimaJump {n : ℕ} (k : ℕ) (b : Fin n → ℤ) : ℤ :=
  if h : 0 < k ∧ k < n then b ⟨k - 1, by omega⟩ - b ⟨k, h.2⟩ else 0

variable (K ι) in

def minimaGridSet (w₀ : InfinitePlace K) (a k p : ℕ) (m : ℤ) :
    Set (InfinitePlace K → Set.powersetCard ι p → ℤ) :=
  {g | ∃ (π : Fin (Fintype.card ι) ≃ ι) (b : Fin (Fintype.card ι) → ℤ),
      (∀ i, |b i| ≤ m) ∧ g = minimaGrid w₀ a k p π 1 (minimaJump k b) b}

omit [NumberField K] [LinearOrder ι] in

theorem mem_of_forall_le {k p : ℕ} (hkN : k < Fintype.card ι) (hkp : k + p = Fintype.card ι)
    (π : Fin (Fintype.card ι) ≃ ι) {T : Finset ι} (hT : T.card = p)
    (htop : ∀ t ∈ T, k ≤ (π.symm t : ℕ)) : π ⟨k, hkN⟩ ∈ T := by
  classical
  by_contra h
  have hsub : T.image (fun t ↦ (π.symm t : ℕ)) ⊆ Finset.Ico (k + 1) (Fintype.card ι) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_Ico.2 ⟨?_, (π.symm t).2⟩
    rcases (htop t ht).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      refine h ?_
      have : π.symm t = ⟨k, hkN⟩ := Fin.ext heq.symm
      rw [← this, Equiv.apply_symm_apply]
      exact ht
  have hinj : Set.InjOn (fun t ↦ (π.symm t : ℕ)) T := fun x _ y _ hxy ↦
    π.symm.injective (Fin.ext hxy)
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Ico] at this
  omega

omit [NumberField K] in
open scoped Classical in

theorem sum_add_minimaJump_eq {k p : ℕ} (hk : 0 < k) (hkN : k < Fintype.card ι)
    (hkp : k + p = Fintype.card ι) (π : Fin (Fintype.card ι) ≃ ι) {T : Finset ι} (hT : T.card = p)
    (htop : ∀ t ∈ T, k ≤ (π.symm t : ℕ)) {M : Type*} [AddCommGroup M]
    (b : Fin (Fintype.card ι) → M) :
    ∑ t ∈ T, b (π.symm t) + (b ⟨k - 1, by omega⟩ - b ⟨k, hkN⟩)
      = ∑ t ∈ T.erase (π ⟨k, hkN⟩), b (π.symm t) + b ⟨k - 1, by omega⟩ := by
  rw [← Finset.add_sum_erase T _ (mem_of_forall_le hkN hkp π hT htop), Equiv.symm_apply_apply]
  abel

private theorem le_mul_ceil_div_STV109 {γ : ℝ} (hγ : 0 < γ) (x : ℝ) : x ≤ γ * ⌈x / γ⌉ := by
  have h := Int.le_ceil (x / γ)
  rw [div_le_iff₀ hγ] at h
  linarith

private theorem mul_ceil_div_le_STV109 {γ : ℝ} (hγ : 0 < γ) (x : ℝ) : γ * ⌈x / γ⌉ ≤ x + γ := by
  have h := (Int.ceil_lt_add_one (x / γ)).le
  have h2 := mul_le_mul_of_nonneg_left h hγ.le
  rw [mul_add, mul_div_cancel₀ _ hγ.ne', mul_one] at h2
  exact h2

theorem abs_ceil_div_le {γ G x : ℝ} (hγ : 0 < γ) (hx : |x| ≤ G) : |⌈x / γ⌉| ≤ ⌈G / γ⌉ := by
  rw [abs_le]
  have habs := abs_le.1 hx
  constructor
  · have h1 : (-G) / γ ≤ x / γ := by gcongr; exact habs.1
    have h2 : ⌈(-G) / γ⌉ ≤ ⌈x / γ⌉ := Int.ceil_mono h1
    have h3 : -⌈G / γ⌉ ≤ ⌈(-G) / γ⌉ := by
      rw [neg_div, Int.ceil_neg, neg_le_neg_iff]
      exact Int.floor_le_ceil _
    omega
  · exact Int.ceil_mono (by gcongr; exact habs.2)

section Round

variable {c : AbsoluteValue K ℝ → ι → ℝ} {w₀ : InfinitePlace K} {a : ℕ}
  {π : Fin (Fintype.card ι) ≃ ι} {μ : ℕ → ℝ} {C Q γ : ℝ} {k p : ℕ}

omit [NumberField K] in
open scoped Classical in

private theorem wedgeExponentAt_eq_STV109 (hμ : ∀ j < Fintype.card ι, 0 < μ j)
    (hk : 0 < k) (hkN : k < Fintype.card ι) (w : InfinitePlace K) (T : Set.powersetCard ι p) :
    wedgeExponentAt c w₀ a π μ C Q k p w.1 T = ∑ t ∈ (T : Finset ι), c w.1 t + (Real.logb Q C
      + if w = w₀ then (∑ t ∈ (T : Finset ι), Real.logb Q (μ (π.symm t))
        + if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ)
          then Real.logb Q (μ (k - 1) / μ k) else 0) * a else 0) := by
  have hprod : ∀ t ∈ (T : Finset ι), μ (π.symm t) ≠ 0 := fun t _ ↦ (hμ _ (π.symm t).2).ne'
  have hprod0 : (∏ t ∈ (T : Finset ι), μ (π.symm t)) ≠ 0 := Finset.prod_ne_zero_iff.2 hprod
  have hratio : μ (k - 1) / μ k ≠ 0 := div_ne_zero (hμ _ (by omega)).ne' (hμ _ hkN).ne'
  have hww : w.1 = w₀.1 ↔ w = w₀ := Subtype.ext_iff.symm
  simp only [wedgeExponentAt, InfinitePlace.not_isNonarchimedean w, ↓reduceIte, hww]
  by_cases hw : w = w₀
  · simp only [hw, ↓reduceIte]
    congr 3
    split_ifs with hT
    · rw [Real.logb_mul hprod0 hratio, Real.logb_prod _ _ hprod]
    · rw [mul_one, Real.logb_prod _ _ hprod, add_zero]
  · simp only [hw, ↓reduceIte]

open scoped Classical in

private theorem gridExponent_minimaGrid_eq_STV109 (w : InfinitePlace K) (T : Set.powersetCard ι p)
    (z j : ℤ) (b : Fin (Fintype.card ι) → ℤ) :
    gridExponent (fun v (T : Set.powersetCard ι p) ↦ ∑ t ∈ (T : Finset ι), c v t) γ
        (minimaGrid w₀ a k p π z j b) w.1 T
      = ∑ t ∈ (T : Finset ι), c w.1 t + (γ * z + if w = w₀ then
        (∑ t ∈ (T : Finset ι), γ * b (π.symm t)
          + if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then γ * j else 0) * a else 0) := by
  rw [gridExponent_infinitePlace, minimaGrid]
  by_cases hw : w = w₀
  · simp only [hw, ↓reduceIte]
    split_ifs <;> push_cast <;> rw [← Finset.mul_sum] <;> ring
  · simp only [hw, ↓reduceIte]
    push_cast
    ring

omit [NumberField K] in
open scoped Classical in

private theorem minima_bracket_STV109 (Q : ℝ) (hγ : 0 < γ) (hμ : ∀ j < Fintype.card ι, 0 < μ j)
    (hk : 0 < k) (hkN : k < Fintype.card ι) (hkp : k + p = Fintype.card ι)
    (T : Set.powersetCard ι p) :
    (∑ t ∈ (T : Finset ι), Real.logb Q (μ (π.symm t)) +
        if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then Real.logb Q (μ (k - 1) / μ k) else 0)
      ≤ ∑ t ∈ (T : Finset ι), γ * ⌈Real.logb Q (μ (π.symm t)) / γ⌉ +
        (if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ)
          then γ * (minimaJump k fun i : Fin (Fintype.card ι) ↦ ⌈Real.logb Q (μ i) / γ⌉) else 0) ∧
    (∑ t ∈ (T : Finset ι), γ * ⌈Real.logb Q (μ (π.symm t)) / γ⌉ +
        if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ)
          then γ * (minimaJump k fun i : Fin (Fintype.card ι) ↦ ⌈Real.logb Q (μ i) / γ⌉) else 0)
      ≤ (∑ t ∈ (T : Finset ι), Real.logb Q (μ (π.symm t)) +
        if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then Real.logb Q (μ (k - 1) / μ k) else 0)
        + p * γ := by
  set x : Fin (Fintype.card ι) → ℝ := fun i ↦ Real.logb Q (μ i) with hx
  set b : Fin (Fintype.card ι) → ℤ := fun i ↦ ⌈Real.logb Q (μ i) / γ⌉ with hb
  have hT := Set.powersetCard.card_eq T
  have hlo : ∀ i, x i ≤ γ * b i := fun i ↦ le_mul_ceil_div_STV109 hγ _
  have hhi : ∀ i, γ * b i ≤ x i + γ := fun i ↦ mul_ceil_div_le_STV109 hγ _
  change (∑ t ∈ (T : Finset ι), x (π.symm t) + _) ≤ ∑ t ∈ (T : Finset ι), γ * (b (π.symm t) : ℝ)
      + _ ∧ (∑ t ∈ (T : Finset ι), γ * (b (π.symm t) : ℝ) + _) ≤ _
  by_cases htop : ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ)
  · have hmem := mem_of_forall_le hkN hkp π hT htop
    have hX : (∑ t ∈ (T : Finset ι), x (π.symm t) + Real.logb Q (μ (k - 1) / μ k))
        = ∑ t ∈ (T : Finset ι).erase (π ⟨k, hkN⟩), x (π.symm t) + x ⟨k - 1, by omega⟩ := by
      rw [Real.logb_div (hμ _ (by omega)).ne' (hμ _ hkN).ne', ← sum_add_minimaJump_eq hk hkN hkp π
        hT htop x]
    have hY : (∑ t ∈ (T : Finset ι), γ * (b (π.symm t) : ℝ) + γ * (minimaJump k b : ℝ))
        = ∑ t ∈ (T : Finset ι).erase (π ⟨k, hkN⟩), γ * (b (π.symm t) : ℝ)
          + γ * b ⟨k - 1, by omega⟩ := by
      rw [minimaJump, dite_eq_left ⟨hk, hkN⟩, ← sum_add_minimaJump_eq hk hkN hkp π hT htop
        (fun i ↦ γ * (b i : ℝ))]
      push_cast
      ring
    rw [ite_eq_left htop, ite_eq_left htop, hX, hY]
    have hcard := Finset.card_erase_add_one hmem
    rw [hT] at hcard
    have hs1 := Finset.sum_le_sum fun t (_ : t ∈ (T : Finset ι).erase (π ⟨k, hkN⟩)) ↦
      hlo (π.symm t)
    have hs2 := Finset.sum_le_sum fun t (_ : t ∈ (T : Finset ι).erase (π ⟨k, hkN⟩)) ↦
      hhi (π.symm t)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs2
    have hc : (((T : Finset ι).erase (π ⟨k, hkN⟩)).card : ℝ) + 1 = p := by exact_mod_cast hcard
    have h1 := hlo ⟨k - 1, by omega⟩
    have h2 := hhi ⟨k - 1, by omega⟩
    constructor
    · linarith
    · nlinarith
  · simp only [htop, ↓reduceIte, add_zero]
    have hs1 := Finset.sum_le_sum fun t (_ : t ∈ (T : Finset ι)) ↦ hlo (π.symm t)
    have hs2 := Finset.sum_le_sum fun t (_ : t ∈ (T : Finset ι)) ↦ hhi (π.symm t)
    rw [Finset.sum_add_distrib, Finset.sum_const, hT, nsmul_eq_mul] at hs2
    exact ⟨hs1, by linarith⟩

open scoped Classical in

theorem le_gridExponent_minimaGrid (hγ : 0 < γ)
    (hμ : ∀ j < Fintype.card ι, 0 < μ j) (hk : 0 < k) (hkN : k < Fintype.card ι)
    (hkp : k + p = Fintype.card ι) (hC : Real.logb Q C ≤ γ)
    (w : InfinitePlace K) (T : Set.powersetCard ι p) :
    wedgeExponentAt c w₀ a π μ C Q k p w.1 T
      ≤ gridExponent (fun v (T : Set.powersetCard ι p) ↦ ∑ t ∈ (T : Finset ι), c v t) γ
        (minimaGrid w₀ a k p π 1
          (minimaJump k fun i : Fin (Fintype.card ι) ↦ ⌈Real.logb Q (μ i) / γ⌉)
          fun i ↦ ⌈Real.logb Q (μ i) / γ⌉) w.1 T := by
  rw [wedgeExponentAt_eq_STV109 hμ hk hkN, gridExponent_minimaGrid_eq_STV109]
  have hz : Real.logb Q C ≤ γ * ((1 : ℤ) : ℝ) := by rw [Int.cast_one, mul_one]; exact hC
  by_cases hw : w = w₀
  · simp only [hw, ↓reduceIte]
    refine add_le_add le_rfl (add_le_add hz ?_)
    exact mul_le_mul_of_nonneg_right (minima_bracket_STV109 Q hγ hμ hk hkN hkp T).1 (Nat.cast_nonneg a)
  · simp only [hw, ↓reduceIte, add_zero]
    exact add_le_add le_rfl hz

open scoped Classical in

theorem gridExponent_minimaGrid_le (hγ : 0 < γ)
    (hμ : ∀ j < Fintype.card ι, 0 < μ j) (hk : 0 < k) (hkN : k < Fintype.card ι)
    (hkp : k + p = Fintype.card ι) (hC : 0 ≤ Real.logb Q C)
    (w : InfinitePlace K) (T : Set.powersetCard ι p) :
    gridExponent (fun v (T : Set.powersetCard ι p) ↦ ∑ t ∈ (T : Finset ι), c v t) γ
        (minimaGrid w₀ a k p π 1
          (minimaJump k fun i : Fin (Fintype.card ι) ↦ ⌈Real.logb Q (μ i) / γ⌉)
          fun i ↦ ⌈Real.logb Q (μ i) / γ⌉) w.1 T
      ≤ wedgeExponentAt c w₀ a π μ C Q k p w.1 T +
        (γ + if w = w₀ then γ * ((p : ℝ) * a) else 0) := by
  rw [wedgeExponentAt_eq_STV109 hμ hk hkN, gridExponent_minimaGrid_eq_STV109]
  have hz : γ * ((1 : ℤ) : ℝ) ≤ Real.logb Q C + γ := by rw [Int.cast_one, mul_one]; linarith
  by_cases hw : w = w₀
  · simp only [hw, ↓reduceIte]
    have h := mul_le_mul_of_nonneg_right (minima_bracket_STV109 (π := π) Q hγ hμ hk hkN hkp T).2
      (Nat.cast_nonneg a)
    nlinarith
  · simp only [hw, ↓reduceIte, add_zero]
    linarith

end Round

theorem approxWeight_le_add_of_le {ρ : Type*} [Fintype ρ] {Sfin : Finset (FinitePlace K)}
    {f g : AbsoluteValue K ℝ → ρ → ℝ} {ε : InfinitePlace K → ℝ}
    (hinf : ∀ (w : InfinitePlace K) (i : ρ), f w.1 i ≤ g w.1 i + ε w)
    (hfin : ∀ v ∈ Sfin, ∀ i : ρ, f v.1 i ≤ g v.1 i) :
    approxWeight Sfin f ≤
      approxWeight Sfin g + Fintype.card ρ * ∑ w : InfinitePlace K, (w.mult : ℝ) * ε w := by
  have h1 : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, f w.1 i
      ≤ (w.mult : ℝ) * ∑ i, g w.1 i + Fintype.card ρ * ((w.mult : ℝ) * ε w) := by
    intro w
    have hsum : ∑ i, f w.1 i ≤ ∑ i, g w.1 i + Fintype.card ρ * ε w := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hinf w i)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      exact this
    have hm : (0 : ℝ) ≤ (w.mult : ℝ) := Nat.cast_nonneg _
    nlinarith [hsum]
  have hA := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) ↦ h1 w)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hA
  have hB : ∑ v ∈ Sfin, ∑ i, f v.1 i ≤ ∑ v ∈ Sfin, ∑ i, g v.1 i :=
    Finset.sum_le_sum fun v hv ↦ Finset.sum_le_sum fun i _ ↦ hfin v hv i
  rw [approxWeight, approxWeight]
  linarith

open scoped Classical in

theorem approxWeight_gridExponent_minimaGrid_le {Sfin : Finset (FinitePlace K)}
    {c : AbsoluteValue K ℝ → ι → ℝ} {w₀ : InfinitePlace K} {a : ℕ}
    (ha : a * w₀.mult = finrank ℚ K) {π : Fin (Fintype.card ι) ≃ ι} {μ : ℕ → ℝ} {C Q γ : ℝ}
    {k p : ℕ} (hγ : 0 < γ) (hμ : ∀ j < Fintype.card ι, 0 < μ j) (hk : 0 < k)
    (hkN : k < Fintype.card ι) (hkp : k + p = Fintype.card ι) (hC : 0 ≤ Real.logb Q C) :
    approxWeight Sfin (gridExponent (fun v (T : Set.powersetCard ι p) ↦ ∑ t ∈ (T : Finset ι),
        c v t) γ (minimaGrid w₀ a k p π 1
          (minimaJump k fun i : Fin (Fintype.card ι) ↦ ⌈Real.logb Q (μ i) / γ⌉)
          fun i ↦ ⌈Real.logb Q (μ i) / γ⌉))
      ≤ approxWeight Sfin (wedgeExponentAt c w₀ a π μ C Q k p) +
        γ * (finrank ℚ K * Fintype.card (Set.powersetCard ι p) * (p + 1)) := by
  have hna : ∀ v : FinitePlace K, IsNonarchimedean v.1 := fun v a b ↦ v.add_le a b
  refine (approxWeight_le_add_of_le
    (fun w T ↦ gridExponent_minimaGrid_le hγ hμ hk hkN hkp hC w T)
    fun v _ T ↦ le_of_eq ?_).trans (le_of_eq ?_)
  · rw [gridExponent_of_forall_ne _ _ (fun w hcc ↦ InfinitePlace.not_isNonarchimedean w
      (by rw [hcc]; exact hna v)) T]
    simp only [wedgeExponentAt, hna v, ↓reduceIte, add_zero]
  · have hsum : ∑ w : InfinitePlace K, (w.mult : ℝ) * (γ + if w = w₀ then
        γ * ((p : ℝ) * a) else 0) = γ * (finrank ℚ K * (p + 1)) := by
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hd : ∑ w : InfinitePlace K, (w.mult : ℝ) = finrank ℚ K := by
        exact_mod_cast InfinitePlace.sum_mult_eq
      have ha' : (a : ℝ) * w₀.mult = finrank ℚ K := by exact_mod_cast ha
      rw [← Finset.sum_mul, hd]
      linear_combination γ * p * ha'
    rw [hsum]
    ring

open scoped Classical in

theorem sum_mult_abs_minimaGrid_le {w₀ : InfinitePlace K} {a k p : ℕ}
    (ha : a * w₀.mult = finrank ℚ K) {π : Fin (Fintype.card ι) ≃ ι} {z j : ℤ}
    {b : Fin (Fintype.card ι) → ℤ} {m' : ℝ}
    (hm : ∀ T : Set.powersetCard ι p, |(z : ℝ)| + |(((∑ t ∈ (T : Finset ι), b (π.symm t) +
      if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then j else 0 : ℤ)) : ℝ)| ≤ m') :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ T, |(minimaGrid w₀ a k p π z j b w T : ℝ)|
      ≤ finrank ℚ K * Fintype.card (Set.powersetCard ι p) * m' := by
  set S : Set.powersetCard ι p → ℝ := fun T ↦ |(((∑ t ∈ (T : Finset ι), b (π.symm t) +
      if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then j else 0 : ℤ)) : ℝ)| with hS
  have hle : ∀ w T, |(minimaGrid w₀ a k p π z j b w T : ℝ)| ≤
      |(z : ℝ)| + if w = w₀ then a * S T else 0 := by
    intro w T
    rw [minimaGrid]
    by_cases hw : w = w₀
    · simp only [hw, ↓reduceIte]
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, Nat.abs_cast]
    · simp [hw]
  have hd : ∑ w : InfinitePlace K, (w.mult : ℝ) = finrank ℚ K := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have ha' : (a : ℝ) * w₀.mult = finrank ℚ K := by exact_mod_cast ha
  calc ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ T, |(minimaGrid w₀ a k p π z j b w T : ℝ)|
      ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ T, (|(z : ℝ)| + if w = w₀ then a * S T else 0) :=
        Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun T _ ↦ hle w T) (Nat.cast_nonneg _)
    _ = finrank ℚ K * ∑ T, (|(z : ℝ)| + S T) := by
        have h1 : ∀ w : InfinitePlace K, (w.mult : ℝ) *
            ∑ T, (|(z : ℝ)| + if w = w₀ then a * S T else 0) =
            w.mult * (Fintype.card (Set.powersetCard ι p) * |(z : ℝ)|) +
              if w = w₀ then (w₀.mult : ℝ) * (a * ∑ T, S T) else 0 := by
          intro w
          rw [Finset.sum_add_distrib]
          by_cases hw : w = w₀
          · subst hw
            simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.mul_sum]
            ring
          · simp only [hw, ↓reduceIte, Finset.sum_const_zero, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul]
            ring
        rw [Finset.sum_congr rfl fun w _ ↦ h1 w]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← Finset.sum_mul, hd]
        linear_combination (∑ T, S T) * ha'
    _ ≤ finrank ℚ K * ∑ _T : Set.powersetCard ι p, m' :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T _ ↦ hm T) (Nat.cast_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

omit [NumberField K] in
open scoped Classical in

theorem abs_sum_add_minimaJump_le {k p : ℕ} (hk : 0 < k) (hkN : k < Fintype.card ι)
    (hkp : k + p = Fintype.card ι) (π : Fin (Fintype.card ι) ≃ ι) {m : ℤ}
    {b : Fin (Fintype.card ι) → ℤ} (hb : ∀ i, |b i| ≤ m) (T : Finset ι) (hT : T.card = p) :
    |∑ t ∈ T, b (π.symm t) + if ∀ t ∈ T, k ≤ (π.symm t : ℕ) then minimaJump k b else 0|
      ≤ p * m := by
  by_cases htop : ∀ t ∈ T, k ≤ (π.symm t : ℕ)
  · have hmem := mem_of_forall_le hkN hkp π hT htop
    rw [ite_eq_left htop, minimaJump, dite_eq_left ⟨hk, hkN⟩,
      sum_add_minimaJump_eq hk hkN hkp π hT htop b]
    have hcard := Finset.card_erase_add_one hmem
    have h1 : |∑ t ∈ T.erase (π ⟨k, hkN⟩), b (π.symm t)| ≤ (T.erase (π ⟨k, hkN⟩)).card * m :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun t _ ↦ hb _).trans (by rw [nsmul_eq_mul]))
    refine (abs_add_le _ _).trans ?_
    have h2 := hb ⟨k - 1, by omega⟩
    have : ((T.erase (π ⟨k, hkN⟩)).card : ℤ) + 1 = p := by rw [← hT]; exact_mod_cast hcard
    rw [← this, add_mul, one_mul]
    linarith
  · simp only [htop, ↓reduceIte, add_zero]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun t _ ↦ hb _).trans ?_)
    rw [nsmul_eq_mul, hT]

theorem ncard_minimaGridSet_le (w₀ : InfinitePlace K) (a k p : ℕ) (m : ℤ) :
    (minimaGridSet K ι w₀ a k p m).ncard
      ≤ (Fintype.card ι).factorial * (2 * m + 1).toNat ^ Fintype.card ι := by
  classical
  set P := (Finset.univ : Finset (Fin (Fintype.card ι) ≃ ι)) ×ˢ
      Fintype.piFinset (fun _ : Fin (Fintype.card ι) ↦ Finset.Icc (-m) m) with hP
  have hsub : minimaGridSet K ι w₀ a k p m
      ⊆ ↑(P.image fun q ↦ minimaGrid w₀ a k p q.1 1 (minimaJump k q.2) q.2) := by
    rintro g ⟨π, b, hb, rfl⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(π, b), ?_, rfl⟩)
    simp only [hP, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, Fintype.mem_piFinset,
      true_and]
    exact fun i ↦ abs_le.1 (hb i)
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [hP, Finset.card_product, Finset.card_univ,
    Fintype.card_equiv (Fintype.equivFin ι).symm, Fintype.card_fin,
    Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc,
    show m + 1 - -m = 2 * m + 1 by ring]

theorem finite_minimaGridSet (w₀ : InfinitePlace K) (a k p : ℕ) (m : ℤ) :
    (minimaGridSet K ι w₀ a k p m).Finite := by
  classical
  refine Set.Finite.subset (Finset.finite_toSet (((Finset.univ : Finset
      (Fin (Fintype.card ι) ≃ ι)) ×ˢ
      Fintype.piFinset fun _ : Fin (Fintype.card ι) ↦ Finset.Icc (-m) m).image
      fun q ↦ minimaGrid w₀ a k p q.1 1 (minimaJump k q.2) q.2)) ?_
  rintro g ⟨π, b, hb, rfl⟩
  refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(π, b), ?_, rfl⟩)
  simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, Fintype.mem_piFinset, true_and]
  exact fun i ↦ abs_le.1 (hb i)

end NumberField

end

end SubspaceVendoredSource109

/- Upstream proof source: ArithmeticHeights.Northcott; private names suffixed STV110. -/
section SubspaceVendoredSource110

public section

namespace Height

private lemma pair_eq_comp_STV110 {α ι : Type*} (x : ι → α) (i j : ι) : ![x i, x j] = x ∘ ![i, j] := by
  funext k
  fin_cases k <;> rfl

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]

lemma mulHeight₁_div_le_mulHeight (x : ι → K) (i j : ι) :
    mulHeight₁ (x i / x j) ≤ mulHeight x := by
  rw [mulHeight₁_div_eq_mulHeight, pair_eq_comp_STV110]
  exact mulHeight_comp_le _ x

end Height

namespace Projectivization

open Height

section Rep

variable {K : Type*} [Field K] {ι : Type*}

lemma exists_rep_apply_eq_one_of_ne_zero (x : Projectivization K (ι → K)) {i : ι}
    (hi : x.rep i ≠ 0) :
    ∃ (v : ι → K) (hv : v ≠ 0), v i = 1 ∧ (∀ j, v j = x.rep j / x.rep i) ∧ mk K v hv = x := by
  refine ⟨(x.rep i)⁻¹ • x.rep, smul_ne_zero (inv_ne_zero hi) x.rep_nonzero,
    inv_mul_cancel₀ hi, fun j ↦ (div_eq_inv_mul _ _).symm, ?_⟩
  conv_rhs => rw [← x.mk_rep]
  exact (mk_eq_mk_iff' K _ _ _ x.rep_nonzero).mpr ⟨_, rfl⟩

lemma exists_rep_apply_eq_one (x : Projectivization K (ι → K)) :
    ∃ (v : ι → K) (hv : v ≠ 0) (i : ι), v i = 1 ∧ (∀ j, v j = x.rep j / x.rep i) ∧
      mk K v hv = x :=
  let ⟨i, hi⟩ := Function.ne_iff.mp x.rep_nonzero
  let ⟨v, hv, h1, hratio, hmk⟩ := exists_rep_apply_eq_one_of_ne_zero x hi
  ⟨v, hv, i, h1, hratio, hmk⟩

end Rep

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]
variable [Northcott (mulHeight₁ (K := K))]

theorem finite_setOfPred_mulHeight_le (B : ℝ) :
    {x : Projectivization K (ι → K) | mulHeight x ≤ B}.Finite := by
  have hpi : {v : ι → K | ∀ i, mulHeight₁ (v i) ≤ B}.Finite :=
    (Set.Finite.pi fun _ : ι ↦ Northcott.finite_le (h := mulHeight₁ (K := K)) B).subset
      fun v hv i _ ↦ hv i
  have hsub : (Subtype.val ⁻¹' {v : ι → K | ∀ i, mulHeight₁ (v i) ≤ B} :
      Set {w : ι → K // w ≠ 0}).Finite :=
    hpi.preimage Subtype.val_injective.injOn
  refine (hsub.image (mk' K)).subset ?_
  rintro x hx
  obtain ⟨v, hv, i₀, hi₀, -, rfl⟩ := exists_rep_apply_eq_one x
  refine ⟨⟨v, hv⟩, fun i ↦ ?_, rfl⟩
  have h := mulHeight₁_div_le_mulHeight v i i₀
  rw [hi₀, div_one] at h
  exact h.trans (by rwa [← mulHeight_mk hv])

instance instNorthcottMulHeight : Northcott (mulHeight (K := K) (ι := ι)) where
  finite_le := finite_setOfPred_mulHeight_le

instance instNorthcottLogHeight : Northcott (logHeight (K := K) (ι := ι)) := by
  rw [show logHeight (K := K) (ι := ι) = Real.log ∘ mulHeight from _root_.funext logHeight_eq_log_mulHeight]
  exact Northcott.comp_of_bddAbove _ _ fun B ↦
    bddAbove_def.mpr ⟨Real.exp B, fun _ ↦ Real.le_exp_of_log_le⟩

end Projectivization

end

end SubspaceVendoredSource110

/- Upstream proof source: ArithmeticHeights.NorthcottSubspace; private names suffixed STV111. -/
section SubspaceVendoredSource111

public section

open Module

namespace Submodule

private lemma bddAbove_log_preimage_STV111 (c : ℝ) : BddAbove (Real.log ⁻¹' {x : ℝ | x ≤ c}) :=
  bddAbove_def.mpr ⟨Real.exp c, fun _ ↦ Real.le_exp_of_log_le⟩

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]

section Relative

variable [Height.AdmissibleAbsValues K] [Northcott (Height.mulHeight₁ (K := K))]

theorem finite_setOf_finrank_eq_and_mulHeight_le (k : ℕ) (B : ℝ) :
    {V : Submodule K (ι → K) | finrank K V = k ∧ V.mulHeight ≤ B}.Finite := by
  have hfin : ((fun V : {V : Submodule K (ι → K) // finrank K V = k} ↦ V.1.pluckerPoint V.2) ⁻¹'
      {x : Projectivization K (Set.powersetCard ι k → K) |
        Projectivization.mulHeight x ≤ B}).Finite :=
    (Projectivization.finite_setOfPred_mulHeight_le B).preimage (pluckerPoint_injective k).injOn
  refine (hfin.image Subtype.val).subset ?_
  rintro V ⟨hV, hB⟩
  refine ⟨⟨V, hV⟩, ?_, rfl⟩
  have : Projectivization.mulHeight (V.pluckerPoint hV) ≤ B := by
    rwa [← mulHeight_eq_mulHeight_pluckerPoint hV]
  exact this

theorem finite_setOf_mulHeight_le (B : ℝ) :
    {V : Submodule K (ι → K) | V.mulHeight ≤ B}.Finite := by
  refine ((Set.finite_Iic (Fintype.card ι)).biUnion
    fun k _ ↦ finite_setOf_finrank_eq_and_mulHeight_le k B).subset fun V hV ↦ ?_
  have hle : finrank K V ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le V
  exact Set.mem_biUnion (Set.mem_Iic.2 hle) ⟨rfl, hV⟩

instance instNorthcottMulHeight : Northcott (mulHeight (K := K) (ι := ι)) where
  finite_le := finite_setOf_mulHeight_le

instance instNorthcottLogHeight : Northcott (logHeight (K := K) (ι := ι)) := by
  rw [show logHeight (K := K) (ι := ι) = Real.log ∘ mulHeight from _root_.funext logHeight_eq_log_mulHeight]
  exact Northcott.comp_of_bddAbove _ _ bddAbove_log_preimage_STV111

end Relative

section Arakelov

variable [NumberField K]

theorem finite_setOf_arakelovMulHeight_le (B : ℝ) :
    {V : Submodule K (ι → K) | V.arakelovMulHeight ≤ B}.Finite :=
  (finite_setOf_mulHeight_le B).subset fun V hV ↦ (mulHeight_le_arakelovMulHeight V).trans hV

instance instNorthcottArakelovMulHeight : Northcott (arakelovMulHeight (K := K) (ι := ι)) where
  finite_le := finite_setOf_arakelovMulHeight_le

instance instNorthcottArakelovLogHeight : Northcott (arakelovLogHeight (K := K) (ι := ι)) := by
  rw [show arakelovLogHeight (K := K) (ι := ι) = Real.log ∘ arakelovMulHeight from _root_.funext arakelovLogHeight_eq_log_arakelovMulHeight]
  exact Northcott.comp_of_bddAbove _ _ bddAbove_log_preimage_STV111

end Arakelov

section Absolute

variable [NumberField K]

theorem finite_setOf_absMulHeight_le (B : ℝ) :
    {V : Submodule K (ι → K) | V.absMulHeight ≤ B}.Finite := by
  refine (finite_setOf_mulHeight_le (B ^ (finrank ℚ K : ℝ))).subset fun V hV ↦ ?_
  simp only [Set.mem_ofPred_eq, absMulHeight_eq] at hV ⊢
  have hd : (0 : ℝ) < (finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have hH : (0 : ℝ) < V.mulHeight := mulHeight_pos V
  have key := Real.rpow_le_rpow (Real.rpow_nonneg hH.le _) hV hd.le
  rwa [← Real.rpow_mul hH.le, inv_mul_cancel₀ hd.ne', Real.rpow_one] at key

instance instNorthcottAbsMulHeight : Northcott (absMulHeight (K := K) (ι := ι)) where
  finite_le := finite_setOf_absMulHeight_le

instance instNorthcottAbsLogHeight : Northcott (absLogHeight (K := K) (ι := ι)) := by
  rw [show absLogHeight (K := K) (ι := ι) = Real.log ∘ absMulHeight from _root_.funext absLogHeight_eq_log_absMulHeight]
  exact Northcott.comp_of_bddAbove _ _ bddAbove_log_preimage_STV111

end Absolute

end Submodule

end

end SubspaceVendoredSource111
