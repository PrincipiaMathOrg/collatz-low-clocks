/-
Copyright (c) 2026 Ralf Stephan. All rights reserved. Original author: Ralf Stephan.
Apache 2.0; full license retained in RationalSubspaceLibrary01.
https://github.com/rwst/Subspace-Theorems, commit 2fc7bea12d398fbc8ea758ecb8516efe8e3ef33d.
Ported proof dependency for the exact Principia rational Subspace Theorem input.
Unused declarations are omitted based on the final theorem's kernel dependencies.
All retained statements and mathematical proof bodies remain the upstream ones.
-/
module
public import Collatz.Community.Ledger.RationalSubspaceCore08

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

/- Upstream proof source: DiophantineApproximation.FormSpecialization; private names suffixed STV118. -/
section SubspaceVendoredSource118

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal

namespace MvPolynomial

section EvalZeroAt

variable {σ R : Type*} [CommRing R] [DecidableEq σ]

def evalZeroAt (t : σ) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun s ↦ if s = t then 0 else X s

theorem coeff_evalZeroAt (t : σ) (P : MvPolynomial σ R) (ν : σ →₀ ℕ) :
    (evalZeroAt t P).coeff ν = if ν t = 0 then P.coeff ν else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial μ a =>
      by_cases hμ : μ t = 0
      · have hprod : (μ.prod fun s k ↦ (if s = t then (0 : MvPolynomial σ R) else X s) ^ k)
            = μ.prod fun s k ↦ X s ^ k :=
          Finset.prod_congr rfl fun s hs ↦ by
            have hst : s ≠ t := fun hc ↦ (Finsupp.mem_support_iff.mp hs) (hc ▸ hμ)
            simp [hst]
        have hev : evalZeroAt t (monomial μ a) = monomial μ a := by
          rw [evalZeroAt, aeval_monomial, hprod, MvPolynomial.algebraMap_eq, ← monomial_eq]
        rw [hev]
        split_ifs with hν
        · rfl
        · have hne : μ ≠ ν := fun hc ↦ hν (hc ▸ hμ)
          simp [MvPolynomial.coeff_monomial, hne]
      · have hts : t ∈ μ.support := Finsupp.mem_support_iff.mpr hμ
        have hev : evalZeroAt t (monomial μ a) = 0 := by
          rw [evalZeroAt, aeval_monomial]
          have hz : (μ.prod fun s k ↦ (if s = t then (0 : MvPolynomial σ R) else X s) ^ k) = 0 := by
            rw [Finsupp.prod, ← Finset.prod_erase_mul _ _ hts]
            simp [hμ]
          rw [hz, mul_zero]
        rw [hev]
        split_ifs with hν
        · have hne : μ ≠ ν := fun hc ↦ hμ (hc ▸ hν)
          simp [MvPolynomial.coeff_monomial, hne]
        · simp
  | add p q hp hq =>
      have hsum : ((evalZeroAt t p + evalZeroAt t q).coeff ν)
          = (evalZeroAt t p).coeff ν + (evalZeroAt t q).coeff ν := by simp
      have hpq : ((p + q).coeff ν) = p.coeff ν + q.coeff ν := by simp
      rw [map_add, hsum, hp, hq, hpq]
      split_ifs <;> simp

theorem coeff_evalZeroAt_ne_zero {t : σ} {P : MvPolynomial σ R} {ν : σ →₀ ℕ}
    (h : (evalZeroAt t P).coeff ν ≠ 0) : ν t = 0 ∧ P.coeff ν ≠ 0 := by
  rw [coeff_evalZeroAt] at h
  by_cases hν : ν t = 0
  · exact ⟨hν, by rwa [ite_eq_left hν] at h⟩
  · exact absurd (ite_eq_right hν) h

theorem weightedOrder_le_weightedOrder_evalZeroAt (w : σ → ℝ≥0∞) (t : σ)
    (P : MvPolynomial σ R) :
    weightedOrder w P ≤ weightedOrder w (evalZeroAt t P) :=
  le_weightedOrder fun _ hν ↦
    weightedOrder_le_of_coeff_ne_zero (coeff_evalZeroAt_ne_zero hν).2

end EvalZeroAt

section Commute

variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem evalZeroAt_X_self {σ R : Type*} [CommRing R] [DecidableEq σ] (t : σ) :
    evalZeroAt t (X t : MvPolynomial σ R) = 0 := by simp [evalZeroAt]

omit [Fintype ι] [DecidableEq ι] in
theorem evalZeroAt_X_of_ne {σ R : Type*} [CommRing R] [DecidableEq σ] {s t : σ} (h : s ≠ t) :
    evalZeroAt t (X s : MvPolynomial σ R) = X s := by simp [evalZeroAt, h]

def zeroAt (t : κ × ι) (M : κ → ι → K) : κ → ι → K :=
  fun h i ↦ if (h, i) = t then 0 else M h i

omit [Fintype ι] in
theorem zeroAt_apply_of_ne {t : κ × ι} (M : κ → ι → K) {h : κ} {i : ι}
    (hc : ((h, i) : κ × ι) ≠ t) : zeroAt t M h i = M h i := by simp [zeroAt, hc]

theorem evalZeroAt_substFormInv {i₀ : κ → ι} (M : κ → ι → K) {t : κ × ι} (ht : t.2 ≠ i₀ t.1)
    (P : MvPolynomial (κ × ι) K) :
    evalZeroAt t (substFormInv i₀ M P) = substFormInv i₀ (zeroAt t M) (evalZeroAt t P) := by
  have key : (evalZeroAt t).comp (substFormInv i₀ M)
      = (substFormInv i₀ (zeroAt t M)).comp (evalZeroAt t) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    have hne : ((h, i₀ h) : κ × ι) ≠ t := fun hc ↦ ht (by rw [← hc])
    simp only [AlgHom.comp_apply]
    by_cases hi : i = i₀ h
    · subst hi
      have hsum : ∑ i' ∈ univ.erase (i₀ h), evalZeroAt t (C (M h i') * X ((h, i') : κ × ι))
          = ∑ i' ∈ univ.erase (i₀ h), C (zeroAt t M h i') * X ((h, i') : κ × ι) := by
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
        by_cases hc : ((h, i') : κ × ι) = t
        · rw [hc, evalZeroAt_X_self, mul_zero, zeroAt]
          simp [← hc]
        · rw [evalZeroAt_X_of_ne hc, zeroAt_apply_of_ne M hc]
      rw [evalZeroAt_X_of_ne hne, substFormInv_X_self, substFormInv_X_self,
        zeroAt_apply_of_ne M hne, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
        map_sub, evalZeroAt_X_of_ne hne, map_sum, hsum]
    · rw [substFormInv_X_of_ne i₀ M hi]
      by_cases hc : ((h, i) : κ × ι) = t
      · rw [hc, evalZeroAt_X_self, map_zero]
      · rw [evalZeroAt_X_of_ne hc, substFormInv_X_of_ne i₀ _ hi]
  exact congrArg (fun f ↦ f P) key

end Commute

section Elim

variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

theorem exists_layer {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) {i₀ : κ → ι} {M : κ → ι → K}
    (hM : ∀ h, M h (i₀ h) ≠ 0) {t : κ × ι} (ht : t.2 ≠ i₀ t.1)
    {r : κ → ℕ} {P : MvPolynomial (κ × ι) K} (hP0 : P ≠ 0) (hP : IsMultiHomogeneous r P) :
    ∃ (e : κ × ι →₀ ℕ) (Q : MvPolynomial (κ × ι) K), (∀ s, s ≠ t → e s = 0) ∧ Q ≠ 0 ∧
      (∀ ν, Q.coeff ν ≠ 0 → Q.coeff ν = P.coeff (ν + e)) ∧
      (∀ ν ∈ Q.support, ν t = 0) ∧
      (∃ r' : κ → ℕ, (∀ h, r' h ≤ r h) ∧ IsMultiHomogeneous r' Q) ∧
      formIndex d M P ≤ formIndex d (zeroAt t M) Q := by
  classical
  obtain ⟨t₁, t₂⟩ := t
  have hsupp : P.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun hc ↦ hP0 (support_eq_empty.mp hc)
  have hSne : (P.support.image fun ν ↦ ν ((t₁, t₂) : κ × ι)).Nonempty := hsupp.image _
  set k := (P.support.image fun ν ↦ ν ((t₁, t₂) : κ × ι)).min' hSne with hkdef
  have hkle : ∀ ν ∈ P.support, k ≤ ν ((t₁, t₂) : κ × ι) := fun ν hν ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hν)
  obtain ⟨ν₀, hν₀, hν₀t⟩ : ∃ ν₀ ∈ P.support, ν₀ ((t₁, t₂) : κ × ι) = k :=
    Finset.mem_image.mp (Finset.min'_mem _ hSne)
  set e : κ × ι →₀ ℕ := Finsupp.single ((t₁, t₂) : κ × ι) k with hedef
  have hezero : ∀ s, s ≠ ((t₁, t₂) : κ × ι) → e s = 0 := fun s hs ↦ by
    rw [hedef, Finsupp.single_apply, ite_eq_right (Ne.symm hs)]
  have hele : ∀ ν ∈ P.support, e ≤ ν := by
    intro ν hν s
    rcases eq_or_ne s ((t₁, t₂) : κ × ι) with rfl | hs
    · rw [hedef, Finsupp.single_eq_same]
      exact hkle ν hν
    · rw [hezero s hs]
      exact Nat.zero_le _
  have hmod : modMonomial P e = 0 := by
    ext ν
    by_cases hle : e ≤ ν
    · rw [coeff_modMonomial_of_le _ hle]
      simp
    · rw [coeff_modMonomial_of_not_le _ hle]
      have hns : ν ∉ P.support := fun hc ↦ hle (hele ν hc)
      simp [notMem_support_iff.mp hns]
  have hPR : monomial e 1 * divMonomial P e = P := by
    have h := divMonomial_add_modMonomial P e
    rwa [hmod, add_zero] at h
  set R := divMonomial P e with hRdef
  have hcoeffR : ∀ ν, R.coeff ν = P.coeff (ν + e) := fun ν ↦ by
    rw [hRdef, coeff_divMonomial, add_comm]
  set Q := evalZeroAt ((t₁, t₂) : κ × ι) R with hQdef
  have hcoeffQ : ∀ ν, Q.coeff ν ≠ 0 → Q.coeff ν = P.coeff (ν + e) := by
    intro ν hν
    rw [hQdef, coeff_evalZeroAt, ite_eq_left (coeff_evalZeroAt_ne_zero (by rwa [← hQdef])).1,
      hcoeffR]
  have hsuppQ : ∀ ν ∈ Q.support, ν ((t₁, t₂) : κ × ι) = 0 := fun ν hν ↦
    (coeff_evalZeroAt_ne_zero (by rw [← hQdef]; exact mem_support_iff.mp hν)).1
  have hQ0 : Q ≠ 0 := by
    have hle0 : e ≤ ν₀ := hele ν₀ hν₀
    refine fun hc ↦ (mem_support_iff.mp hν₀) ?_
    have hcq : Q.coeff (ν₀ - e) = 0 := by rw [hc]; simp
    rw [hQdef, coeff_evalZeroAt] at hcq
    have hz : (ν₀ - e) ((t₁, t₂) : κ × ι) = 0 := by
      have : e ((t₁, t₂) : κ × ι) = k := by rw [hedef, Finsupp.single_eq_same]
      simp [Finsupp.tsub_apply, this, hν₀t]
    rw [ite_eq_left hz, hcoeffR, tsub_add_cancel_of_le hle0] at hcq
    exact hcq
  refine ⟨e, Q, hezero, hQ0, hcoeffQ, hsuppQ,
    ⟨fun h ↦ r h - ∑ i, e (h, i), fun h ↦ Nat.sub_le _ _, ?_⟩, ?_⟩
  · intro ν hν h
    have hPc : P.coeff (ν + e) ≠ 0 := by rw [← hcoeffQ ν hν]; exact hν
    have hr := hP hPc h
    have hsplit : ∑ i, (ν + e) (h, i) = (∑ i, ν (h, i)) + ∑ i, e (h, i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    change ∑ i, ν (h, i) = r h - ∑ i, e (h, i)
    omega
  · have hne : ((t₁, i₀ t₁) : κ × ι) ≠ (t₁, t₂) := fun hc ↦ ht (congrArg Prod.snd hc).symm
    have hM' : ∀ h, zeroAt ((t₁, t₂) : κ × ι) M h (i₀ h) ≠ 0 := by
      intro h
      rw [zeroAt_apply_of_ne M (fun hc ↦ ht (by rw [← hc]))]
      exact hM h
    have hw : formWeight i₀ d ((t₁, t₂) : κ × ι) = 0 := by simp [formWeight, ht]
    have hXt : substFormInv i₀ M (X ((t₁, t₂) : κ × ι)) = X (t₁, t₂) :=
      substFormInv_X_of_ne i₀ M ht
    have hmone : substFormInv i₀ M (monomial e 1) = monomial e 1 := by
      rw [hedef, ← X_pow_eq_monomial, map_pow, hXt]
    have hsubP : substFormInv i₀ M P = monomial e 1 * substFormInv i₀ M R := by
      rw [← hPR, map_mul, hmone]
    have hweight : Finsupp.weight (formWeight i₀ d) e = 0 := by
      rw [hedef, Finsupp.weight_apply, Finsupp.sum_single_index (by simp), hw, smul_zero]
    rw [formIndex_eq_weightedOrder hd hM, formIndex_eq_weightedOrder hd hM', hsubP,
      weightedOrder_mul (formWeight_ne_top i₀ d), weightedOrder_monomial one_ne_zero, hweight,
      zero_add, hQdef, ← evalZeroAt_substFormInv M ht]
    exact weightedOrder_le_weightedOrder_evalZeroAt _ _ _

end Elim

section ElimSet

variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

def zeroOut (T : Finset (κ × ι)) (M : κ → ι → K) : κ → ι → K :=
  fun h i ↦ if (h, i) ∈ T then 0 else M h i

omit [Fintype ι] [Fintype κ] in
@[simp]
theorem zeroOut_empty (M : κ → ι → K) : zeroOut ∅ M = M := by
  funext h i
  simp [zeroOut]

omit [Fintype ι] [Fintype κ] in
theorem zeroOut_zeroAt (t : κ × ι) (T : Finset (κ × ι)) (M : κ → ι → K) :
    zeroOut T (zeroAt t M) = zeroOut (insert t T) M := by
  funext h i
  simp only [zeroOut, zeroAt, Finset.mem_insert]
  split_ifs <;> tauto

omit [Fintype ι] [Fintype κ] in
theorem zeroOut_apply_of_mem {T : Finset (κ × ι)} (M : κ → ι → K) {h : κ} {i : ι}
    (hc : ((h, i) : κ × ι) ∈ T) : zeroOut T M h i = 0 := by simp [zeroOut, hc]

omit [Fintype ι] [Fintype κ] in
theorem zeroOut_apply_of_notMem {T : Finset (κ × ι)} (M : κ → ι → K) {h : κ} {i : ι}
    (hc : ((h, i) : κ × ι) ∉ T) : zeroOut T M h i = M h i := by simp [zeroOut, hc]

theorem exists_elimination {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) {i₀ : κ → ι} (T : Finset (κ × ι)) :
    (∀ t ∈ T, t.2 ≠ i₀ t.1) → ∀ (M : κ → ι → K), (∀ h, M h (i₀ h) ≠ 0) →
      ∀ (r : κ → ℕ) (P : MvPolynomial (κ × ι) K), P ≠ 0 → IsMultiHomogeneous r P →
      ∃ (k : κ × ι →₀ ℕ) (Q : MvPolynomial (κ × ι) K),
        (∀ s, s ∉ T → k s = 0) ∧ Q ≠ 0 ∧
        (∀ ν, Q.coeff ν ≠ 0 → Q.coeff ν = P.coeff (ν + k)) ∧
        (∀ t ∈ T, ∀ ν ∈ Q.support, ν t = 0) ∧
        (∃ r' : κ → ℕ, (∀ h, r' h ≤ r h) ∧ IsMultiHomogeneous r' Q) ∧
        formIndex d M P ≤ formIndex d (zeroOut T M) Q := by
  classical
  induction T using Finset.induction with
  | empty =>
      intro _ M _ r P hP0 hP
      refine ⟨0, P, fun s _ ↦ rfl, hP0, fun ν _ ↦ by simp, fun t ht ↦ absurd ht (by simp),
        ⟨r, fun _ ↦ le_rfl, hP⟩, ?_⟩
      rw [zeroOut_empty]
  | insert t T htT ih =>
      intro hT M hM r P hP0 hP
      have htne : t.2 ≠ i₀ t.1 := hT t (Finset.mem_insert_self t T)
      obtain ⟨e, P₁, hezero, hP₁0, hP₁coeff, hP₁supp, ⟨r₁, hr₁, hP₁⟩, hP₁idx⟩ :=
        exists_layer hd hM htne hP0 hP
      have hM₁ : ∀ h, zeroAt t M h (i₀ h) ≠ 0 := by
        intro h
        rw [zeroAt_apply_of_ne M (fun hc ↦ htne (by rw [← hc]))]
        exact hM h
      obtain ⟨k, Q, hkzero, hQ0, hQcoeff, hQsupp, ⟨r₂, hr₂, hQ⟩, hQidx⟩ :=
        ih (fun t' ht' ↦ hT t' (Finset.mem_insert_of_mem ht')) (zeroAt t M) hM₁ r₁ P₁ hP₁0 hP₁
      have hkt : k t = 0 := hkzero t htT
      have hQt : ∀ ν, Q.coeff ν ≠ 0 → ν t = 0 := by
        intro ν hν
        have h1 : P₁.coeff (ν + k) ≠ 0 := by rw [← hQcoeff ν hν]; exact hν
        have h2 := hP₁supp (ν + k) (mem_support_iff.mpr h1)
        simpa [hkt] using h2
      refine ⟨k + e, Q, ?_, hQ0, ?_, ?_, ⟨r₂, fun h ↦ (hr₂ h).trans (hr₁ h), hQ⟩, ?_⟩
      · intro s hs
        rw [Finset.mem_insert] at hs
        push Not at hs
        simp [hkzero s hs.2, hezero s hs.1]
      · intro ν hν
        have h1 : P₁.coeff (ν + k) ≠ 0 := by rw [← hQcoeff ν hν]; exact hν
        rw [hQcoeff ν hν, hP₁coeff (ν + k) h1, add_assoc]
      · intro t' ht' ν hν
        rw [Finset.mem_insert] at ht'
        rcases ht' with rfl | ht'
        · exact hQt ν (mem_support_iff.mp hν)
        · exact hQsupp t' ht' ν hν
      · rw [← zeroOut_zeroAt]
        exact le_trans hP₁idx hQidx

end ElimSet

theorem sum_single_apply {α : Type*} [Fintype α] (c : α → ℕ) (a : α) :
    (∑ b, Finsupp.single b (c b)) a = c a := by
  classical
  rw [Finset.sum_apply',
    Finset.sum_eq_single_of_mem (f := fun b ↦ (Finsupp.single b (c b) : α →₀ ℕ) a) a
      (Finset.mem_univ a) (fun b _ hb ↦ by simp [hb])]
  exact Finsupp.single_eq_same

theorem monomial_eq_prod_X_pow {σ K : Type*} [Field K] [Fintype σ] (ν : σ →₀ ℕ) (a : K) :
    monomial ν a = C a * ∏ p : σ, X p ^ ν p := by
  classical
  rw [monomial_eq, Finsupp.prod]
  refine congrArg _ (Finset.prod_subset (Finset.subset_univ _) fun p _ hp ↦ ?_)
  rw [Finsupp.notMem_support_iff.mp hp, pow_zero]

section DeHom

variable {K : Type*} [Field K] {κ ι : Type*} [DecidableEq ι]

def deHom (i₀ i₁ : κ → ι) : MvPolynomial (κ × ι) K →ₐ[K] MvPolynomial κ K :=
  aeval fun p : κ × ι ↦ if p.2 = i₀ p.1 then X p.1 else if p.2 = i₁ p.1 then 1 else 0

variable (i₀ i₁ : κ → ι)

@[simp]
theorem deHom_X_i₀ (h : κ) : deHom i₀ i₁ (X ((h, i₀ h) : κ × ι)) = (X h : MvPolynomial κ K) := by
  simp [deHom]

theorem deHom_X_i₁ {h : κ} (hne : i₁ h ≠ i₀ h) :
    deHom i₀ i₁ (X ((h, i₁ h) : κ × ι)) = (1 : MvPolynomial κ K) := by
  simp [deHom, hne]

theorem deHom_X_other {h : κ} {i : ι} (h0 : i ≠ i₀ h) (h1 : i ≠ i₁ h) :
    deHom i₀ i₁ (X ((h, i) : κ × ι)) = (0 : MvPolynomial κ K) := by
  simp [deHom, h0, h1]

variable [Finite ι] [Fintype κ]

omit [DecidableEq ι] in

def blockProj (ν : κ × ι →₀ ℕ) : κ →₀ ℕ :=
  ∑ h, Finsupp.single h (ν (h, i₀ h))

omit [DecidableEq ι] [Finite ι] in
theorem blockProj_apply (ν : κ × ι →₀ ℕ) (h : κ) : blockProj i₀ ν h = ν (h, i₀ h) :=
  sum_single_apply _ h

theorem deHom_monomial (hne : ∀ h, i₁ h ≠ i₀ h) {ν : κ × ι →₀ ℕ}
    (hdrop : ∀ h i, i ≠ i₀ h → i ≠ i₁ h → ν (h, i) = 0) (a : K) :
    deHom i₀ i₁ (monomial ν a) = monomial (blockProj i₀ ν) a := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hblock : ∀ h : κ, ∏ i, deHom i₀ i₁ (X ((h, i) : κ × ι)) ^ ν (h, i)
      = (X h : MvPolynomial κ K) ^ ν (h, i₀ h) := by
    intro h
    rw [Finset.prod_eq_single_of_mem (i₀ h) (Finset.mem_univ _) (fun i _ hi ↦ ?_), deHom_X_i₀]
    by_cases h1 : i = i₁ h
    · rw [h1, deHom_X_i₁ i₀ i₁ (hne h), one_pow]
    · rw [deHom_X_other i₀ i₁ hi h1, hdrop h i hi h1, pow_zero]
  rw [monomial_eq_prod_X_pow, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
    map_prod, Fintype.prod_prod_type]
  simp only [map_pow]
  rw [Finset.prod_congr rfl fun h _ ↦ hblock h, blockProj, prod_X_pow_eq_monomial_finset_sum,
    C_mul_monomial, mul_one]

end DeHom

section Compare

variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] (i₀ i₁ : κ → ι) {M : κ → ι → K}

omit [Fintype ι] [Fintype κ] in
theorem evalZeroAt_eq_self_iff {t : κ × ι} {P : MvPolynomial (κ × ι) K} :
    evalZeroAt t P = P ↔ ∀ ν ∈ P.support, ν t = 0 := by
  constructor
  · intro h ν hν
    rw [← h] at hν
    exact (coeff_evalZeroAt_ne_zero (mem_support_iff.mp hν)).1
  · intro h
    ext ν
    rw [coeff_evalZeroAt]
    split_ifs with hν
    · rfl
    · exact (notMem_support_iff.mp fun hc ↦ hν (h ν hc)).symm

omit [Fintype κ] [DecidableEq κ] in

theorem deHom_substFormInv (hne : ∀ h, i₁ h ≠ i₀ h) (hM1 : ∀ h, M h (i₀ h) = 1)
    (P : MvPolynomial (κ × ι) K) :
    deHom i₀ i₁ (substFormInv i₀ M P)
      = taylorAt (fun h ↦ -(M h (i₁ h))) (deHom i₀ i₁ P) := by
  have key : (deHom i₀ i₁).comp (substFormInv i₀ M)
      = (taylorAt (fun h ↦ -(M h (i₁ h)))).comp (deHom i₀ i₁) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    simp only [AlgHom.comp_apply]
    by_cases hi : i = i₀ h
    · subst hi
      have hsum : ∑ i ∈ univ.erase (i₀ h), deHom i₀ i₁ (C (M h i) * X ((h, i) : κ × ι))
          = C (M h (i₁ h)) := by
        rw [Finset.sum_eq_single_of_mem (i₁ h)
          (Finset.mem_erase.mpr ⟨hne h, Finset.mem_univ _⟩) (fun i hi hi1 ↦ ?_)]
        · rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
            deHom_X_i₁ i₀ i₁ (hne h), mul_one]
        · rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
            deHom_X_other i₀ i₁ (Finset.mem_erase.mp hi).1 hi1, mul_zero]
      rw [substFormInv_X_self, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
        map_sub, deHom_X_i₀, map_sum, hsum, hM1 h, inv_one, map_one, one_mul,
        taylorAt_X]
      rw [map_neg]
      ring
    · rw [substFormInv_X_of_ne i₀ M hi]
      by_cases h1 : i = i₁ h
      · rw [h1, deHom_X_i₁ i₀ i₁ (hne h), map_one]
      · rw [deHom_X_other i₀ i₁ hi h1, map_zero]
  exact congrArg (fun f ↦ f P) key

omit [Fintype ι] [Fintype κ] in
theorem zeroAt_eq_self {t : κ × ι} (M : κ → ι → K) (ht : M t.1 t.2 = 0) : zeroAt t M = M := by
  obtain ⟨t₁, t₂⟩ := t
  funext h i
  simp only [zeroAt]
  split_ifs with hc
  · have h1 : h = t₁ := congrArg Prod.fst hc
    have h2 : i = t₂ := congrArg Prod.snd hc
    subst h1
    subst h2
    exact ht.symm
  · rfl

omit [DecidableEq κ] in

theorem deHom_coeff_correspondence (hne : ∀ h, i₁ h ≠ i₀ h) {r : κ → ℕ}
    {S : MvPolynomial (κ × ι) K} (hS : IsMultiHomogeneous r S)
    (hSdrop : ∀ h i, i ≠ i₀ h → i ≠ i₁ h → ∀ ν ∈ S.support, ν (h, i) = 0) :
    (∀ ν ∈ S.support, (deHom i₀ i₁ S).coeff (blockProj i₀ ν) = S.coeff ν) ∧
      ∀ l : κ →₀ ℕ, (deHom i₀ i₁ S).coeff l ≠ 0 → ∃ ν ∈ S.support, blockProj i₀ ν = l := by
  classical
  have hdeHom : deHom i₀ i₁ S
      = ∑ ν ∈ S.support, monomial (blockProj i₀ ν) (S.coeff ν) := by
    conv_lhs => rw [S.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun ν hν ↦
      deHom_monomial i₀ i₁ hne (fun h i hi0 hi1 ↦ hSdrop h i hi0 hi1 ν hν) _
  have hpair : ∀ ν ∈ S.support, ∀ h, ν (h, i₀ h) + ν (h, i₁ h) = r h := by
    intro ν hν h
    rw [← hS (mem_support_iff.mp hν) h,
      ← Finset.sum_subset (Finset.subset_univ ({i₀ h, i₁ h} : Finset ι))
        (fun i _ hi ↦ hSdrop h i (fun hc ↦ hi (by simp [hc])) (fun hc ↦ hi (by simp [hc])) ν hν),
      Finset.sum_pair (Ne.symm (hne h))]
  have hinj : ∀ ν ∈ S.support, ∀ ν' ∈ S.support, blockProj i₀ ν = blockProj i₀ ν' → ν = ν' := by
    intro ν hν ν' hν' hbp
    ext p
    obtain ⟨h, i⟩ := p
    have h0 : ν (h, i₀ h) = ν' (h, i₀ h) := by
      rw [← blockProj_apply i₀ ν h, ← blockProj_apply i₀ ν' h, hbp]
    by_cases hi0 : i = i₀ h
    · rw [hi0]; exact h0
    · by_cases hi1 : i = i₁ h
      · have e1 := hpair ν hν h
        have e2 := hpair ν' hν' h
        rw [hi1]
        omega
      · rw [hSdrop h i hi0 hi1 ν hν, hSdrop h i hi0 hi1 ν' hν']
  refine ⟨fun ν hν ↦ ?_, fun l hl ↦ ?_⟩
  · rw [hdeHom, coeff_sum, Finset.sum_eq_single_of_mem ν hν (fun ν' hν' hne' ↦ ?_)]
    · simp [coeff_monomial]
    · rw [coeff_monomial]
      exact ite_eq_right (fun hc ↦ hne' (hinj ν' hν' ν hν hc))
  · by_contra hc
    push Not at hc
    rw [hdeHom, coeff_sum] at hl
    exact hl (Finset.sum_eq_zero fun ν hν ↦ by
      rw [coeff_monomial]
      exact ite_eq_right (hc ν hν))

omit [DecidableEq κ] in

theorem formIndex_eq_index_deHom {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) (hne : ∀ h, i₁ h ≠ i₀ h)
    (hM1 : ∀ h, M h (i₀ h) = 1) (hMdrop : ∀ h i, i ≠ i₀ h → i ≠ i₁ h → M h i = 0)
    {r : κ → ℕ} {Q : MvPolynomial (κ × ι) K} (hQ : IsMultiHomogeneous r Q)
    (hQdrop : ∀ h i, i ≠ i₀ h → i ≠ i₁ h → ∀ ν ∈ Q.support, ν (h, i) = 0) :
    formIndex d M Q = index d (fun h ↦ -(M h (i₁ h))) (deHom i₀ i₁ Q) := by
  classical
  have hM0 : ∀ h, M h (i₀ h) ≠ 0 := fun h ↦ by rw [hM1 h]; exact one_ne_zero
  have hRdrop : ∀ (h : κ) (i : ι), i ≠ i₀ h → i ≠ i₁ h →
      ∀ ν ∈ (substFormInv i₀ M Q).support, ν (h, i) = 0 := by
    intro h i hi0 hi1
    have hQt : evalZeroAt ((h, i) : κ × ι) Q = Q :=
      evalZeroAt_eq_self_iff.mpr (fun ν hν ↦ hQdrop h i hi0 hi1 ν hν)
    have hcomm := evalZeroAt_substFormInv (t := ((h, i) : κ × ι)) M hi0 Q
    rw [hQt, zeroAt_eq_self M (hMdrop h i hi0 hi1)] at hcomm
    exact evalZeroAt_eq_self_iff.mp hcomm
  obtain ⟨hcoeff, hsurj⟩ :=
    deHom_coeff_correspondence i₀ i₁ hne (hQ.substFormInv i₀ M) hRdrop
  have hwt : ∀ ν : κ × ι →₀ ℕ,
      Finsupp.weight (fun h ↦ ENNReal.ofReal (d h)⁻¹) (blockProj i₀ ν)
        = Finsupp.weight (formWeight i₀ d) ν := by
    intro ν
    rw [weight_formWeight hd, Finsupp.weight_ofReal_inv d hd,
      Finsupp.sum_fintype _ _ (by simp)]
    exact congrArg _ (Finset.sum_congr rfl fun h _ ↦ by rw [blockProj_apply])
  have hord : weightedOrder (formWeight i₀ d) (substFormInv i₀ M Q)
      = weightedOrder (fun h ↦ ENNReal.ofReal (d h)⁻¹)
          (deHom i₀ i₁ (substFormInv i₀ M Q)) := by
    refine le_antisymm (le_weightedOrder fun l hl ↦ ?_) (le_weightedOrder fun ν hν ↦ ?_)
    · obtain ⟨ν, hν, rfl⟩ := hsurj l hl
      rw [hwt]
      exact weightedOrder_le_of_coeff_ne_zero (mem_support_iff.mp hν)
    · rw [← hwt ν]
      exact weightedOrder_le_of_coeff_ne_zero
        (by rw [hcoeff ν (mem_support_iff.mpr hν)]; exact hν)
  rw [formIndex_eq_weightedOrder hd hM0, index_eq_weightedOrder d hd,
    ← deHom_substFormInv i₀ i₁ hne hM1]
  exact hord

end Compare

end MvPolynomial

end

end

end SubspaceVendoredSource118

/- Upstream proof source: DiophantineApproximation.GeneralizedRothLemma; private names suffixed STV119. -/
section SubspaceVendoredSource119

@[expose] public section

noncomputable section

open Finset Height AdmissibleAbsValues

open scoped ENNReal

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mulHeight_le_prod_mulHeight₁_div (b : ι → K) (i₀ : ι) (hb : b i₀ ≠ 0) :
    mulHeight b ≤ ∏ i ∈ univ.erase i₀, mulHeight₁ (b i / b i₀) := by
  classical
  have hci₀ : b i₀ / b i₀ = 1 := div_self hb
  have hbc : mulHeight (fun i ↦ b i / b i₀) = mulHeight b := by
    have hsmul : (fun i ↦ b i / b i₀) = (b i₀)⁻¹ • b := by
      funext i
      simp [div_eq_inv_mul, mul_comm]
    rw [hsmul, mulHeight_smul_eq_mulHeight b (inv_ne_zero hb)]
  have hx : ∀ a : {i : ι // i ∈ univ.erase i₀},
      (![b a.val / b i₀, 1] : Fin 2 → K) ≠ 0 := by
    intro a hc0
    have h1 := congrFun hc0 1
    simp at h1
  have htab := mulHeight_fun_prod_eq (x := fun a : {i : ι // i ∈ univ.erase i₀} ↦
    (![b a.val / b i₀, 1] : Fin 2 → K)) hx
  have hcomp : (fun i ↦ b i / b i₀)
      = (fun I : {i : ι // i ∈ univ.erase i₀} → Fin 2 ↦
          ∏ a, (![b a.val / b i₀, 1] : Fin 2 → K) (I a)) ∘
        (fun i ↦ fun a : {i : ι // i ∈ univ.erase i₀} ↦ if a.val = i then 0 else 1) := by
    funext i
    simp only [Function.comp_apply]
    by_cases hi : i = i₀
    · rw [hi, hci₀]
      refine (Finset.prod_eq_one fun a _ ↦ ?_).symm
      have hane : a.val ≠ i₀ := (Finset.mem_erase.mp a.prop).1
      simp [hane]
    · have hmem : i ∈ univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      rw [Finset.prod_eq_single_of_mem (⟨i, hmem⟩ : {i : ι // i ∈ univ.erase i₀})
        (Finset.mem_univ _) (fun a _ ha ↦ ?_)]
      · simp
      · have hav : a.val ≠ i := fun hc2 ↦ ha (Subtype.ext hc2)
        simp [hav]
  rw [← hbc, hcomp]
  refine le_trans (mulHeight_comp_le _ _) ?_
  rw [htab, ← Finset.prod_coe_sort (univ.erase i₀) (fun i ↦ mulHeight₁ (b i / b i₀))]
  exact le_of_eq (Finset.prod_congr rfl fun a _ ↦ (mulHeight₁_eq_mulHeight _).symm)

theorem exists_logHeight_le_mul_logHeight₁_div (b : ι → K) (i₀ : ι) (hb : b i₀ ≠ 0)
    (hne : (univ.erase i₀).Nonempty) :
    ∃ i₁, i₁ ≠ i₀ ∧
      logHeight b ≤ (#(univ.erase i₀) : ℝ) * logHeight₁ (b i₁ / b i₀) := by
  classical
  obtain ⟨i₁, hi₁, hmax⟩ :=
    Finset.exists_max_image (univ.erase i₀) (fun i ↦ logHeight₁ (b i / b i₀)) hne
  refine ⟨i₁, (Finset.mem_erase.mp hi₁).1, ?_⟩
  have h1 : logHeight b ≤ ∑ i ∈ univ.erase i₀, logHeight₁ (b i / b i₀) := by
    simp only [logHeight_eq_log_mulHeight, logHeight₁_eq_log_mulHeight₁]
    rw [← Real.log_prod (fun i (_ : i ∈ univ.erase i₀) ↦ (mulHeight₁_pos (b i / b i₀)).ne')]
    exact Real.log_le_log (mulHeight_pos b) (mulHeight_le_prod_mulHeight₁_div b i₀ hb)
  refine h1.trans ?_
  have h2 := Finset.sum_le_card_nsmul (univ.erase i₀) (fun i ↦ logHeight₁ (b i / b i₀))
    (logHeight₁ (b i₁ / b i₀)) hmax
  rwa [nsmul_eq_mul] at h2

end Height

namespace MvPolynomial

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

theorem mulHeight_le_of_coeff_subfamily {σ τ : Type*} {P : MvPolynomial σ K}
    {Q : MvPolynomial τ K} (h : ∀ ν ∈ P.support, ∃ μ ∈ Q.support, P.coeff ν = Q.coeff μ) :
    P.mulHeight ≤ Q.mulHeight := by
  classical
  choose f hf hval using h
  rw [MvPolynomial.mulHeight, MvPolynomial.mulHeight,
    Finsupp.mulHeight_eq_mulHeight_subtype P.coeff (le_of_eq rfl),
    Finsupp.mulHeight_eq_mulHeight_subtype Q.coeff (le_of_eq rfl)]
  have key := Height.mulHeight_comp_le
      (fun ν : {ν // ν ∈ P.coeff.support} ↦ (⟨f ν.val ν.prop, hf ν.val ν.prop⟩ :
        {μ // μ ∈ Q.coeff.support}))
      (fun μ : {μ // μ ∈ Q.coeff.support} ↦ Q.coeff μ.val)
  refine le_trans (le_of_eq ?_) key
  exact congrArg Height.mulHeight (_root_.funext fun ν ↦ hval ν.val ν.prop)

theorem logHeight_le_of_coeff_subfamily {σ τ : Type*} {P : MvPolynomial σ K}
    {Q : MvPolynomial τ K} (h : ∀ ν ∈ P.support, ∃ μ ∈ Q.support, P.coeff ν = Q.coeff μ) :
    P.logHeight ≤ Q.logHeight :=
  Real.log_le_log (Finsupp.mulHeight_pos _) (mulHeight_le_of_coeff_subfamily h)

section Main

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in

theorem formIndex_le_of_degree_ratio {n m : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    {d : Fin (m + 1) → ℕ} (hd1 : ∀ h, 1 ≤ d h)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hratio : ∀ h : Fin m, (d h.succ : ℝ) ≤ σ * d h.castSucc)
    {r : Fin (m + 1) → ℕ} {P : MvPolynomial (Fin (m + 1) × ι) K} (hP0 : P ≠ 0)
    (hP : IsMultiHomogeneous r P) (hrd : ∀ h, r h ≤ d h)
    {M : Fin (m + 1) → ι → K} (hM : ∀ h, M h ≠ 0)
    (hheight : ∀ h, (n : ℝ) * σ⁻¹ * (P.logHeight + 4 * (m + 1) * d 0 * totalWeight K)
      ≤ d h * Height.logHeight (M h)) :
    formIndex (fun h ↦ (d h : ℝ)) M P
      ≤ ENNReal.ofReal (2 * ((m : ℝ) + 1) * σ ^ ((1 / 2 : ℝ) ^ m)) := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_forall_apply_ne_zero hM
  obtain ⟨N, hNeq, hN1, hNH⟩ : ∃ N : Fin (m + 1) → ι → K,
      formIndex (fun h ↦ (d h : ℝ)) N P = formIndex (fun h ↦ (d h : ℝ)) M P ∧
        (∀ h, N h (i₀ h) = 1) ∧ (∀ h, Height.logHeight (N h) = Height.logHeight (M h)) :=
    ⟨fun h i ↦ (M h (i₀ h))⁻¹ * M h i, formIndex_smul (fun h ↦ inv_ne_zero (hi₀ h)) P,
      fun h ↦ inv_mul_cancel₀ (hi₀ h),
      fun h ↦ Height.logHeight_smul_eq_logHeight (M h) (inv_ne_zero (hi₀ h))⟩
  have hN0 : ∀ h, N h (i₀ h) ≠ 0 := fun h ↦ by rw [hN1 h]; exact one_ne_zero
  have hchoice : ∀ h, ∃ i₁, i₁ ≠ i₀ h ∧
      Height.logHeight (N h) ≤ (n : ℝ) * Height.logHeight₁ (N h i₁) := by
    intro h
    have hcarde : #(univ.erase (i₀ h)) = n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
      omega
    have hnee : (univ.erase (i₀ h)).Nonempty := by
      rw [← Finset.card_pos, hcarde]
      omega
    obtain ⟨i₁, hi₁ne, hi₁le⟩ :=
      Height.exists_logHeight_le_mul_logHeight₁_div (N h) (i₀ h) (hN0 h) hnee
    exact ⟨i₁, hi₁ne, by rwa [hcarde, hN1 h, div_one] at hi₁le⟩
  choose i₁ hi₁ne hi₁le using hchoice
  obtain ⟨T, hTmem⟩ : ∃ T : Finset (Fin (m + 1) × ι),
      ∀ t : Fin (m + 1) × ι, t ∈ T ↔ (t.2 ≠ i₀ t.1 ∧ t.2 ≠ i₁ t.1) :=
    ⟨univ.filter (fun t ↦ t.2 ≠ i₀ t.1 ∧ t.2 ≠ i₁ t.1), fun t ↦ by simp⟩
  obtain ⟨k, Q, hkzero, hQ0, hQcoeff, hQsupp, ⟨r', hr', hQhom⟩, hidx⟩ :=
    exists_elimination (d := fun h ↦ (d h : ℝ)) (fun _ ↦ Nat.cast_nonneg _) (i₀ := i₀) T
      (fun t htT ↦ ((hTmem t).mp htT).1) N hN0 r P hP0 hP
  have hM1 : ∀ h, zeroOut T N h (i₀ h) = 1 := fun h ↦ by
    rw [zeroOut_apply_of_notMem N (fun hc ↦ ((hTmem _).mp hc).1 rfl), hN1 h]
  have hMi₁ : ∀ h, zeroOut T N h (i₁ h) = N h (i₁ h) := fun h ↦
    zeroOut_apply_of_notMem N (fun hc ↦ ((hTmem _).mp hc).2 rfl)
  have hMdrop : ∀ h i, i ≠ i₀ h → i ≠ i₁ h → zeroOut T N h i = 0 := fun h i h0 h1 ↦
    zeroOut_apply_of_mem N ((hTmem _).mpr ⟨h0, h1⟩)
  have hQdrop : ∀ (h : Fin (m + 1)) (i : ι), i ≠ i₀ h → i ≠ i₁ h →
      ∀ ν ∈ Q.support, ν (h, i) = 0 :=
    fun h i h0 h1 ν hν ↦ hQsupp (h, i) ((hTmem _).mpr ⟨h0, h1⟩) ν hν
  have heq := formIndex_eq_index_deHom i₀ i₁ (d := fun h ↦ (d h : ℝ))
    (fun _ ↦ Nat.cast_nonneg _) hi₁ne hM1 hMdrop hQhom hQdrop
  obtain ⟨hcorr, hsurj⟩ := deHom_coeff_correspondence i₀ i₁ hi₁ne hQhom hQdrop
  have hQ'0 : deHom i₀ i₁ Q ≠ 0 := by
    obtain ⟨ν₀, hν₀⟩ : Q.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun hc ↦ hQ0 (support_eq_empty.mp hc)
    intro hc
    refine (mem_support_iff.mp hν₀) ?_
    rw [← hcorr ν₀ hν₀, hc]
    simp
  have hQ'deg : ∀ h, (deHom i₀ i₁ Q).degreeOf h ≤ d h := by
    intro h
    rw [degreeOf_le_iff]
    intro l hl
    obtain ⟨ν, hν, rfl⟩ := hsurj l (mem_support_iff.mp hl)
    rw [blockProj_apply]
    calc ν (h, i₀ h) ≤ ∑ i, ν (h, i) :=
          Finset.single_le_sum (f := fun i ↦ ν (h, i)) (fun _ _ ↦ Nat.zero_le _) (mem_univ _)
      _ = r' h := hQhom (mem_support_iff.mp hν) h
      _ ≤ r h := hr' h
      _ ≤ d h := hrd h
  have hlh : (deHom i₀ i₁ Q).logHeight ≤ P.logHeight := by
    refine logHeight_le_of_coeff_subfamily fun l hl ↦ ?_
    obtain ⟨ν, hν, rfl⟩ := hsurj l (mem_support_iff.mp hl)
    refine ⟨ν + k, ?_, ?_⟩
    · rw [mem_support_iff, ← hQcoeff ν (mem_support_iff.mp hν)]
      exact mem_support_iff.mp hν
    · rw [hcorr ν hν, hQcoeff ν (mem_support_iff.mp hν)]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hrothheight : ∀ h, (deHom i₀ i₁ Q).logHeight + 4 * (m + 1) * d 0 * totalWeight K
      ≤ σ * (d h * Height.logHeight₁ (-(zeroOut T N h (i₁ h)))) := by
    intro h
    rw [hMi₁ h, Height.logHeight₁_neg]
    have hstep : (n : ℝ) * σ⁻¹ * (P.logHeight + 4 * (m + 1) * d 0 * totalWeight K)
        ≤ (d h : ℝ) * ((n : ℝ) * Height.logHeight₁ (N h (i₁ h))) := by
      refine le_trans (hheight h) ?_
      rw [← hNH h]
      exact mul_le_mul_of_nonneg_left (hi₁le h) (Nat.cast_nonneg _)
    have hA : P.logHeight + 4 * (m + 1) * d 0 * totalWeight K
        ≤ σ * ((d h : ℝ) * Height.logHeight₁ (N h (i₁ h))) := by
      have hfac : (0 : ℝ) < σ / (n : ℝ) := div_pos hσ0 hnpos
      have h3 := mul_le_mul_of_nonneg_left hstep hfac.le
      calc P.logHeight + 4 * (m + 1) * d 0 * totalWeight K
          = (σ / (n : ℝ)) * ((n : ℝ) * σ⁻¹ *
              (P.logHeight + 4 * (m + 1) * d 0 * totalWeight K)) := by
            field_simp
        _ ≤ (σ / (n : ℝ)) * ((d h : ℝ) * ((n : ℝ) * Height.logHeight₁ (N h (i₁ h)))) := h3
        _ = σ * ((d h : ℝ) * Height.logHeight₁ (N h (i₁ h))) := by
            field_simp
    linarith
  have hroth := index_le_of_degree_ratio hd1 hσ0 hσ1 hratio hQ'0 hQ'deg
    (fun h ↦ -(zeroOut T N h (i₁ h))) hrothheight
  rw [← hNeq]
  exact le_trans hidx (le_trans (le_of_eq heq) hroth)

end Main

section Acceptance

end Acceptance

end MvPolynomial

end

end

end SubspaceVendoredSource119

/- Upstream proof source: DiophantineApproximation.MonomialDeviation; private names suffixed STV120. -/
section SubspaceVendoredSource120

@[expose] public section

open Finset Real

namespace Nat

theorem sum_range_choose_mul_choose (k : ℕ) : ∀ r M : ℕ,
    ∑ a ∈ Finset.range (M + 1), a.choose k * (M - a).choose r = (M + 1).choose (k + r + 1) := by
  intro r
  induction r with
  | zero =>
      intro M
      simp only [Nat.choose_zero_right, mul_one, Nat.add_zero]
      rw [← Nat.sum_Icc_choose M k]
      refine (Finset.sum_subset ?_ ?_).symm
      · intro a ha
        simp only [Finset.mem_Icc] at ha
        exact Finset.mem_range.mpr (by omega)
      · intro a ha ha'
        simp only [Finset.mem_range] at ha
        simp only [Finset.mem_Icc] at ha'
        exact Nat.choose_eq_zero_of_lt (by omega)
  | succ r ih =>
      intro M
      induction M with
      | zero => simp [Nat.choose_eq_zero_of_lt]
      | succ M ihM =>
          rw [Finset.sum_range_succ]
          have h0 : (M + 1 - (M + 1)).choose (r + 1) = 0 := by
            rw [Nat.sub_self]; exact Nat.choose_eq_zero_of_lt (by omega)
          rw [h0, mul_zero, Nat.add_zero]
          have key : ∀ a ∈ Finset.range (M + 1),
              a.choose k * (M + 1 - a).choose (r + 1)
                = a.choose k * (M - a).choose r + a.choose k * (M - a).choose (r + 1) := by
            intro a ha
            simp only [Finset.mem_range] at ha
            have : M + 1 - a = (M - a) + 1 := by omega
            rw [this, Nat.choose_succ_succ, Nat.mul_add]
          rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, ih M, ihM,
            show k + (r + 1) + 1 = (k + r + 1) + 1 by ring,
            Nat.choose_succ_succ (M + 1) (k + r + 1)]

end Nat

namespace Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem card_fiber_finsuppAntidiag (i₀ : ι) {N a : ℕ} (ha : a ≤ N) :
    #{f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N | f i₀ = a}
      = #(Finset.finsuppAntidiag (Finset.univ.erase i₀) (N - a)) := by
  have hmem : ∀ f : ι →₀ ℕ, f ∈ {f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N | f i₀ = a}
      ↔ (∑ x, f x = N ∧ f i₀ = a) := by
    intro f
    simp [Finset.mem_finsuppAntidiag]
  have hmem' : ∀ g : ι →₀ ℕ, g ∈ Finset.finsuppAntidiag (Finset.univ.erase i₀) (N - a)
      ↔ (∑ x ∈ Finset.univ.erase i₀, g x = N - a ∧ g.support ⊆ Finset.univ.erase i₀) := by
    intro g; simp [Finset.mem_finsuppAntidiag]
  refine Finset.card_nbij' (fun f ↦ Finsupp.erase i₀ f) (fun g ↦ Finsupp.update g i₀ a)
    (fun f hf ↦ ?_) (fun g hg ↦ ?_) (fun f hf ↦ ?_) (fun g hg ↦ ?_)
  · rw [Finset.mem_coe, hmem] at hf
    rw [Finset.mem_coe, hmem']
    refine ⟨?_, fun x hx ↦ ?_⟩
    · have : ∑ x ∈ Finset.univ.erase i₀, (Finsupp.erase i₀ f) x
          = ∑ x ∈ Finset.univ.erase i₀, f x :=
        Finset.sum_congr rfl fun x hx ↦ Finsupp.erase_ne (Finset.ne_of_mem_erase hx)
      rw [this]
      have := Finset.add_sum_erase Finset.univ (f ·) (Finset.mem_univ i₀)
      omega
    · rw [Finsupp.support_erase] at hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
  · rw [Finset.mem_coe, hmem'] at hg
    rw [Finset.mem_coe, hmem]
    refine ⟨?_, by simp⟩
    change ∑ x, (Finsupp.update g i₀ a) x = N
    have h1 := Finset.add_sum_erase Finset.univ (fun x ↦ (Finsupp.update g i₀ a) x)
      (Finset.mem_univ i₀)
    have h2 : ∑ x ∈ Finset.univ.erase i₀, (Finsupp.update g i₀ a) x
        = ∑ x ∈ Finset.univ.erase i₀, g x :=
      Finset.sum_congr rfl fun x hx ↦ by
        simp [Finsupp.coe_update, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [show ((Finsupp.update g i₀ a) i₀) = a from by simp] at h1
    rw [h2, hg.1] at h1
    omega
  · rw [Finset.mem_coe, hmem] at hf
    ext x
    by_cases hx : x = i₀
    · subst hx; simp [hf.2]
    · simp [hx]
  · rw [Finset.mem_coe, hmem'] at hg
    ext x
    by_cases hx : x = i₀
    · subst hx
      have : g x = 0 := Finsupp.notMem_support_iff.mp
        (fun h ↦ (Finset.mem_erase.mp (hg.2 h)).1 rfl)
      simp [this]
    · simp [hx]

theorem sum_choose_apply_finsuppAntidiag {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    (N k : ℕ) :
    ∑ f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N, (f i₀).choose k
      = (N + n).choose (n + k) := by
  have herase : #(Finset.univ.erase i₀ : Finset ι) = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hcard]
    omega
  have hmaps : ∀ f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N,
      f i₀ ∈ Finset.range (N + 1) := by
    intro f hf
    rw [Finset.mem_finsuppAntidiag] at hf
    have : f i₀ ≤ ∑ x, f x := Finset.single_le_sum (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    have h1 : ∑ x, f x = N := hf.1
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hstep : ∀ a ∈ Finset.range (N + 1),
      (∑ f ∈ {f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N | f i₀ = a},
        (f i₀).choose k) = a.choose k * (N + n - 1 - a).choose (n - 1) := by
    intro a ha
    rw [Finset.mem_range] at ha
    rw [Finset.sum_congr rfl (fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]),
      Finset.sum_const, smul_eq_mul, card_fiber_finsuppAntidiag i₀ (by omega), mul_comm]
    congr 1
    rw [Finset.card_finsuppAntidiag_nat_eq_choose, herase]
    have h1 : n + (N - a) - 1 = N + n - 1 - a := by omega
    rw [h1, ← Nat.choose_symm (show N - a ≤ N + n - 1 - a by omega)]
    congr 1
    omega
  rw [Finset.sum_congr rfl hstep]
  have hext : ∑ a ∈ Finset.range (N + 1), a.choose k * (N + n - 1 - a).choose (n - 1)
      = ∑ a ∈ Finset.range (N + n - 1 + 1), a.choose k * (N + n - 1 - a).choose (n - 1) := by
    have hsub : Finset.range (N + 1) ⊆ Finset.range (N + n - 1 + 1) := by
      intro x hx
      rw [Finset.mem_range] at hx ⊢
      omega
    refine Finset.sum_subset hsub (fun a ha ha' ↦ ?_)
    rw [Finset.mem_range] at ha ha'
    have : (N + n - 1 - a).choose (n - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [this, Nat.mul_zero]
  rw [hext, Nat.sum_range_choose_mul_choose k (n - 1) (N + n - 1)]
  congr 1 <;> omega

theorem exp_neg_le_quadratic {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have h1 : 1 + t + t ^ 2 / 2 ≤ Real.exp t := Real.quadratic_le_exp_of_nonneg ht
  have h2 : (0 : ℝ) < 1 + t + t ^ 2 / 2 := by positivity
  have h3 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-t), Real.exp_pos t, sq_nonneg t, sq_nonneg (t ^ 2)]

theorem sq_eq_two_mul_choose_add (k : ℕ) : k ^ 2 = 2 * k.choose 2 + k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]
      ring_nf
      ring_nf at ih
      omega

variable {n : ℕ}

theorem sum_exp_le (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∑ f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N,
        Real.exp (-(lam * (f i₀ : ℝ) / N))
      ≤ #(Finset.finsuppAntidiag (Finset.univ : Finset ι) N) *
        Real.exp (-(lam / (n + 1)) + lam ^ 2 / ((n + 1) * (n + 2))
          + lam ^ 2 / (2 * N * (n + 1))) := by
  set A := Finset.finsuppAntidiag (Finset.univ : Finset ι) N with hA
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity

  have hC : (#A : ℕ) = (N + n).choose n := by
    simpa using sum_choose_apply_finsuppAntidiag hn hcard i₀ N 0
  have h1 : ∑ f ∈ A, (f i₀) = (N + n).choose (n + 1) := by
    simpa using sum_choose_apply_finsuppAntidiag hn hcard i₀ N 1
  have h2 : ∑ f ∈ A, (f i₀).choose 2 = (N + n).choose (n + 2) :=
    sum_choose_apply_finsuppAntidiag hn hcard i₀ N 2

  have e1 : ((N + n).choose (n + 1) : ℝ) * ((n : ℝ) + 1)
      = ((N + n).choose n : ℝ) * N := by
    have := Nat.choose_succ_right_eq (N + n) n
    have h : N + n - n = N := by omega
    rw [h] at this
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) this
  have e2 : ((N + n).choose (n + 2) : ℝ) * ((n : ℝ) + 2)
      = ((N + n).choose (n + 1) : ℝ) * ((N : ℝ) - 1) := by
    have := Nat.choose_succ_right_eq (N + n) (n + 1)
    have h : N + n - (n + 1) = N - 1 := by omega
    rw [h] at this
    have hc : (((N - 1 : ℕ)) : ℝ) = (N : ℝ) - 1 := by
      have : (1 : ℕ) ≤ N := hN
      push_cast [Nat.cast_sub this]
      ring
    calc ((N + n).choose (n + 2) : ℝ) * ((n : ℝ) + 2)
        = (((N + n).choose (n + 1 + 1) * (n + 1 + 1) : ℕ) : ℝ) := by push_cast; ring
      _ = (((N + n).choose (n + 1) * (N - 1) : ℕ) : ℝ) := by rw [this]
      _ = ((N + n).choose (n + 1) : ℝ) * ((N : ℝ) - 1) := by push_cast [hc]; ring
  set C : ℝ := ((N + n).choose n : ℝ) with hCdef
  set S1 : ℝ := ((N + n).choose (n + 1) : ℝ) with hS1def
  set S2 : ℝ := ((N + n).choose (n + 2) : ℝ) with hS2def
  have hC0 : (0 : ℝ) ≤ C := by positivity
  have hcardC : (#A : ℝ) = C := by rw [hCdef, hC]

  have hsum : ∑ f ∈ A, (1 - lam * (f i₀ : ℝ) / N + (lam * (f i₀ : ℝ) / N) ^ 2 / 2)
      = C - lam / N * S1 + lam ^ 2 / (2 * N ^ 2) * (2 * S2 + S1) := by
    have hs1 : ∑ f ∈ A, ((f i₀ : ℕ) : ℝ) = S1 := by
      rw [← Nat.cast_sum, h1]
    have hs2 : ∑ f ∈ A, (((f i₀ : ℕ) : ℝ)) ^ 2 = 2 * S2 + S1 := by
      have : ∑ f ∈ A, (f i₀) ^ 2 = 2 * ((N + n).choose (n + 2)) + (N + n).choose (n + 1) := by
        rw [Finset.sum_congr rfl fun f _ ↦ sq_eq_two_mul_choose_add (f i₀),
          Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
      calc ∑ f ∈ A, (((f i₀ : ℕ) : ℝ)) ^ 2 = ((∑ f ∈ A, (f i₀) ^ 2 : ℕ) : ℝ) := by push_cast; ring
        _ = 2 * S2 + S1 := by rw [this]; push_cast; ring
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      hcardC]
    rw [show ∑ f ∈ A, lam * (f i₀ : ℝ) / N = lam / N * ∑ f ∈ A, ((f i₀ : ℕ) : ℝ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ ↦ by ring, hs1]
    have hq : ∑ f ∈ A, (lam * (f i₀ : ℝ) / N) ^ 2 / 2
        = lam ^ 2 / (2 * N ^ 2) * ∑ f ∈ A, (((f i₀ : ℕ) : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      field_simp
    rw [hq, hs2]

  have hS1eq : S1 = C * N / ((n : ℝ) + 1) := by
    rw [eq_div_iff (ne_of_gt hn1)]; exact e1
  have h3 : S2 * (((n : ℝ) + 1) * ((n : ℝ) + 2)) = C * N * ((N : ℝ) - 1) := by
    rw [hS1eq] at e2
    field_simp at e2 ⊢
    linarith
  have key : C - lam / N * S1 + lam ^ 2 / (2 * N ^ 2) * (2 * S2 + S1)
      ≤ C * (1 + (-(lam / ((n : ℝ) + 1)) + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
        + lam ^ 2 / (2 * N * ((n : ℝ) + 1)))) := by
    rw [← sub_nonneg, hS1eq]
    have expand : C * (1 + (-(lam / ((n : ℝ) + 1)) + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
          + lam ^ 2 / (2 * N * ((n : ℝ) + 1))))
        - (C - lam / N * (C * N / ((n : ℝ) + 1))
          + lam ^ 2 / (2 * N ^ 2) * (2 * S2 + C * N / ((n : ℝ) + 1)))
        = lam ^ 2 * (C * N ^ 2 - S2 * (((n : ℝ) + 1) * ((n : ℝ) + 2)))
            / (N ^ 2 * (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
      field_simp
      ring
    rw [expand, h3]
    have : C * (N : ℝ) ^ 2 - C * N * ((N : ℝ) - 1) = C * N := by ring
    rw [this]
    positivity
  calc ∑ f ∈ A, Real.exp (-(lam * (f i₀ : ℝ) / N))
      ≤ ∑ f ∈ A, (1 - lam * (f i₀ : ℝ) / N + (lam * (f i₀ : ℝ) / N) ^ 2 / 2) :=
        Finset.sum_le_sum fun f _ ↦ exp_neg_le_quadratic (by positivity)
    _ = C - lam / N * S1 + lam ^ 2 / (2 * N ^ 2) * (2 * S2 + S1) := hsum
    _ ≤ C * (1 + (-(lam / ((n : ℝ) + 1)) + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
          + lam ^ 2 / (2 * N * ((n : ℝ) + 1)))) := key
    _ ≤ C * Real.exp (-(lam / ((n : ℝ) + 1)) + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
          + lam ^ 2 / (2 * N * ((n : ℝ) + 1))) := by
        gcongr
        linarith [Real.add_one_le_exp (-(lam / ((n : ℝ) + 1))
          + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) + lam ^ 2 / (2 * N * ((n : ℝ) + 1)))]
    _ = _ := by rw [hcardC]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem card_le_of_subset_of_sum_exp_le (i₀ : ι) (d : κ → ℕ) {θ lam a b : ℝ} (hlam : 0 ≤ lam)
    (hblock : ∀ h, ∑ j ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h),
        Real.exp (-(lam * (j i₀ : ℝ) / d h))
      ≤ #(Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h))
        * Real.exp (a + b * ((d h : ℝ))⁻¹))
    (E : Finset (κ → ι →₀ ℕ))
    (hE : E ⊆ Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h))
    (hEθ : ∀ J ∈ E, ∑ h, (J h i₀ : ℝ) / d h ≤ θ) :
    (#E : ℝ)
      ≤ #(Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)) *
        Real.exp (lam * θ + Fintype.card κ * a + b * ∑ h, ((d h : ℝ))⁻¹) := by
  set A : κ → Finset (ι →₀ ℕ) :=
    fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h) with hAdef
  set P := Fintype.piFinset A with hPdef
  set g : (κ → ι →₀ ℕ) → ℝ := fun J ↦ Real.exp (lam * (θ - ∑ h, (J h i₀ : ℝ) / d h)) with hgdef
  have hsplit : ∀ J : κ → ι →₀ ℕ,
      g J = Real.exp (lam * θ) * ∏ h, Real.exp (-(lam * (J h i₀ : ℝ) / d h)) := by
    intro J
    rw [← Real.exp_sum, ← Real.exp_add]
    change Real.exp (lam * (θ - ∑ h, (J h i₀ : ℝ) / d h)) = _
    congr 1
    have hneg : ∑ x, -(lam * (J x i₀ : ℝ) / d x) = -(lam * ∑ h, (J h i₀ : ℝ) / d h) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun h _ ↦ by ring
    rw [hneg]
    ring
  have step1 : (#E : ℝ) ≤ ∑ J ∈ P, g J := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hE
      (fun J _ _ ↦ (Real.exp_pos _).le))
    have hcast : (#E : ℝ) = ∑ _J ∈ E, (1 : ℝ) := by simp
    rw [hcast]
    exact Finset.sum_le_sum fun J hJ ↦ Real.one_le_exp (mul_nonneg hlam (by linarith [hEθ J hJ]))
  have step2 : ∑ J ∈ P, g J
      = Real.exp (lam * θ) * ∏ h, ∑ j ∈ A h, Real.exp (-(lam * (j i₀ : ℝ) / d h)) := by
    rw [Finset.prod_univ_sum A (fun h j ↦ Real.exp (-(lam * (j i₀ : ℝ) / d h))), Finset.mul_sum]
    exact Finset.sum_congr rfl fun J _ ↦ hsplit J
  have step3 : ∏ h, ∑ j ∈ A h, Real.exp (-(lam * (j i₀ : ℝ) / d h))
      ≤ ∏ h : κ, ((#(A h) : ℝ) * Real.exp (a + b * ((d h : ℝ))⁻¹)) :=
    Finset.prod_le_prod₀ (fun h _ ↦ Finset.sum_nonneg fun j _ ↦ (Real.exp_pos _).le)
      fun h _ ↦ hblock h
  have step4 : ∏ h : κ, ((#(A h) : ℝ) * Real.exp (a + b * ((d h : ℝ))⁻¹))
      = (#P : ℝ) * Real.exp (Fintype.card κ * a + b * ∑ h, ((d h : ℝ))⁻¹) := by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, hPdef, Fintype.card_piFinset,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    rfl
  calc (#E : ℝ) ≤ ∑ J ∈ P, g J := step1
    _ = Real.exp (lam * θ) * ∏ h, ∑ j ∈ A h, Real.exp (-(lam * (j i₀ : ℝ) / d h)) := step2
    _ ≤ Real.exp (lam * θ) * ∏ h : κ, ((#(A h) : ℝ) * Real.exp (a + b * ((d h : ℝ))⁻¹)) :=
        mul_le_mul_of_nonneg_left step3 (Real.exp_pos _).le
    _ = (#P : ℝ) * Real.exp (lam * θ + Fintype.card κ * a + b * ∑ h, ((d h : ℝ))⁻¹) := by
        rw [step4, ← mul_assoc, mul_comm (Real.exp (lam * θ)) ((#P : ℝ)), mul_assoc,
          ← Real.exp_add, add_assoc]

theorem card_le_of_subset_deviation (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    (d : κ → ℕ) (hd : ∀ h, 1 ≤ d h) {θ lam : ℝ} (hlam : 0 ≤ lam)
    (E : Finset (κ → ι →₀ ℕ))
    (hE : E ⊆ Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h))
    (hEθ : ∀ J ∈ E, ∑ h, (J h i₀ : ℝ) / d h ≤ θ) :
    (#E : ℝ)
      ≤ #(Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)) *
        Real.exp (lam * θ - Fintype.card κ * (lam / ((n : ℝ) + 1))
          + Fintype.card κ * (lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
          + lam ^ 2 / (2 * ((n : ℝ) + 1)) * ∑ h, ((d h : ℝ))⁻¹) := by
  refine (card_le_of_subset_of_sum_exp_le i₀ d hlam (a := -(lam / ((n : ℝ) + 1))
      + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) (b := lam ^ 2 / (2 * ((n : ℝ) + 1)))
    (fun h ↦ ?_) E hE hEθ).trans_eq ?_
  · refine (sum_exp_le hn hcard i₀ (hd h) hlam).trans_eq ?_
    congr 2
    field_simp
  · congr 2
    ring

theorem card_le_of_subset_eta (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    (d : κ → ℕ) (hd : ∀ h, 1 ≤ d h) {η : ℝ} (hη : 0 ≤ η)
    (E : Finset (κ → ι →₀ ℕ))
    (hE : E ⊆ Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h))
    (hEθ : ∀ J ∈ E, ∑ h, (J h i₀ : ℝ) / d h
      ≤ Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η) :
    (#E : ℝ)
      ≤ #(Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)) *
        Real.exp (-(((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * Fintype.card κ / 4)
          + (η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2 / (2 * ((n : ℝ) + 1))
            * ∑ h, ((d h : ℝ))⁻¹) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hθ : (η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2)
        * (Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η)
      - Fintype.card κ * ((η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) / ((n : ℝ) + 1))
      + Fintype.card κ * ((η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2
          / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
      = -(((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * Fintype.card κ / 4) := by
    field_simp
    ring
  refine (card_le_of_subset_deviation hn hcard i₀ d hd
    (show (0:ℝ) ≤ η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 by positivity) E hE hEθ).trans_eq ?_
  rw [hθ]

noncomputable def monomialVariance (n : ℕ) : ℝ := n / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2))

noncomputable def chernoffRate (n : ℕ) (η lam : ℝ) : ℝ :=
  lam * η - lam ^ 2 / 2 * (1 + 4 * lam / (9 * ((n : ℝ) + 1))) * monomialVariance n

noncomputable def chernoffParam (n : ℕ) (η : ℝ) : ℝ := min ((n : ℝ) + 1) (η / monomialVariance n)

noncomputable def layerRate (n : ℕ) (η : ℝ) : ℝ :=
  max (((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 / 4) (chernoffRate n η (chernoffParam n η))

noncomputable def layerError (n : ℕ) (η : ℝ) : ℝ :=
  max ((η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2 / (2 * ((n : ℝ) + 1)))
    (chernoffParam n η ^ 2 / 2 * (1 + 4 * chernoffParam n η / (9 * ((n : ℝ) + 1)))
      * ((n : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))))

theorem monomialVariance_nonneg (n : ℕ) : 0 ≤ monomialVariance n := by
  unfold monomialVariance
  positivity

theorem chernoffParam_nonneg {η : ℝ} (hη : 0 ≤ η) : 0 ≤ chernoffParam n η :=
  le_min (by positivity) (div_nonneg hη (monomialVariance_nonneg n))

theorem chernoffParam_le (η : ℝ) : chernoffParam n η ≤ n + 1 := min_le_left _ _

theorem le_layerRate (n : ℕ) (η : ℝ) :
    ((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 / 4 ≤ layerRate n η :=
  le_max_left _ _

theorem lt_mul_layerRate {x k η : ℝ} (h : 4 * x < ((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * k)
    (hk : 0 ≤ k) : x < k * layerRate n η := by
  have := mul_le_mul_of_nonneg_left (le_layerRate n η) hk
  linarith

theorem exp_le_quadratic_of_le {c u : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu : u ≤ c) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 * (1 + 4 * c / 9) := by
  rcases le_or_gt u 0 with h | h
  · have h' := exp_neg_le_quadratic (t := -u) (by linarith)
    rw [neg_neg] at h'
    nlinarith [mul_nonneg (sq_nonneg u) hc0]
  · have hb := Real.exp_bound' h.le (hu.trans hc1) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg u)]

theorem sum_apply_finsuppAntidiag_moments (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    (i₀ : ι) {N : ℕ} (hN : 1 ≤ N) :
    (∑ f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N, (f i₀ : ℝ)) * ((n : ℝ) + 1)
        = #(Finset.finsuppAntidiag (Finset.univ : Finset ι) N) * N ∧
      (∑ f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N, (f i₀ : ℝ) ^ 2)
          * (((n : ℝ) + 1) * ((n : ℝ) + 2))
        = #(Finset.finsuppAntidiag (Finset.univ : Finset ι) N) * N * (2 * N + n) := by
  set A := Finset.finsuppAntidiag (Finset.univ : Finset ι) N with hA
  have hC : (#A : ℕ) = (N + n).choose n := by
    simpa using sum_choose_apply_finsuppAntidiag hn hcard i₀ N 0
  have h1 : ∑ f ∈ A, (f i₀) = (N + n).choose (n + 1) := by
    simpa using sum_choose_apply_finsuppAntidiag hn hcard i₀ N 1
  have h2 : ∑ f ∈ A, (f i₀).choose 2 = (N + n).choose (n + 2) :=
    sum_choose_apply_finsuppAntidiag hn hcard i₀ N 2
  have e1 : ((N + n).choose (n + 1) : ℝ) * ((n : ℝ) + 1)
      = ((N + n).choose n : ℝ) * N := by
    have := Nat.choose_succ_right_eq (N + n) n
    have h : N + n - n = N := by omega
    rw [h] at this
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) this
  have e2 : ((N + n).choose (n + 2) : ℝ) * ((n : ℝ) + 2)
      = ((N + n).choose (n + 1) : ℝ) * ((N : ℝ) - 1) := by
    have := Nat.choose_succ_right_eq (N + n) (n + 1)
    have h : N + n - (n + 1) = N - 1 := by omega
    rw [h] at this
    have hc : (((N - 1 : ℕ)) : ℝ) = (N : ℝ) - 1 := by
      have : (1 : ℕ) ≤ N := hN
      push_cast [Nat.cast_sub this]
      ring
    calc ((N + n).choose (n + 2) : ℝ) * ((n : ℝ) + 2)
        = (((N + n).choose (n + 1 + 1) * (n + 1 + 1) : ℕ) : ℝ) := by push_cast; ring
      _ = (((N + n).choose (n + 1) * (N - 1) : ℕ) : ℝ) := by rw [this]
      _ = ((N + n).choose (n + 1) : ℝ) * ((N : ℝ) - 1) := by push_cast [hc]; ring
  have hs1 : ∑ f ∈ A, (f i₀ : ℝ) = ((N + n).choose (n + 1) : ℝ) := by
    rw [← Nat.cast_sum, h1]
  have hs2 : ∑ f ∈ A, (f i₀ : ℝ) ^ 2
      = 2 * ((N + n).choose (n + 2) : ℝ) + ((N + n).choose (n + 1) : ℝ) := by
    have : ∑ f ∈ A, (f i₀) ^ 2 = 2 * ((N + n).choose (n + 2)) + (N + n).choose (n + 1) := by
      rw [Finset.sum_congr rfl fun f _ ↦ sq_eq_two_mul_choose_add (f i₀),
        Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
    exact_mod_cast this
  have hcardC : (#A : ℝ) = ((N + n).choose n : ℝ) := by rw [hC]
  rw [hs1, hs2, hcardC]
  refine ⟨e1, ?_⟩
  linear_combination (2 * ((n : ℝ) + 1)) * e2 + (2 * (N : ℝ) + n) * e1

theorem sum_exp_le_variance (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 ≤ lam) (hlam1 : lam ≤ n + 1) :
    ∑ f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N,
        Real.exp (-(lam * (f i₀ : ℝ) / N))
      ≤ #(Finset.finsuppAntidiag (Finset.univ : Finset ι) N) *
        Real.exp ((-(lam / ((n : ℝ) + 1)) + lam ^ 2 / 2 * (1 + 4 * lam / (9 * ((n : ℝ) + 1)))
            * monomialVariance n)
          + lam ^ 2 / 2 * (1 + 4 * lam / (9 * ((n : ℝ) + 1)))
            * ((n : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * ((N : ℝ))⁻¹) := by
  set A := Finset.finsuppAntidiag (Finset.univ : Finset ι) N with hA
  obtain ⟨m1, m2⟩ := sum_apply_finsuppAntidiag_moments hn hcard i₀ hN
  rw [← hA] at m1 m2
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  set K : ℝ := 1 + 4 * lam / (9 * ((n : ℝ) + 1)) with hK
  set c : ℝ := lam / ((n : ℝ) + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by rw [hc, div_le_one hn1]; exact hlam1
  have hKc : K = 1 + 4 * c / 9 := by rw [hK, hc]; field_simp
  set X : ℝ := lam ^ 2 / 2 * K * (monomialVariance n
    + (n : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) * ((N : ℝ))⁻¹) with hX

  have hterm : ∀ f ∈ A, Real.exp (-(lam * (f i₀ : ℝ) / N))
      ≤ Real.exp (-c) * ((1 + c + c ^ 2 / 2 * K)
        + (-(lam / N) - lam * c * K / N) * (f i₀ : ℝ)
        + lam ^ 2 * K / (2 * (N : ℝ) ^ 2) * (f i₀ : ℝ) ^ 2) := by
    intro f _
    have hx : (0 : ℝ) ≤ lam * (f i₀ : ℝ) / N := by positivity
    have hu : -(lam * (f i₀ : ℝ) / N) + c ≤ c := by linarith
    have h := exp_le_quadratic_of_le hc0 hc1 hu
    rw [← hKc] at h
    calc Real.exp (-(lam * (f i₀ : ℝ) / N))
        = Real.exp (-c) * Real.exp (-(lam * (f i₀ : ℝ) / N) + c) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-c) * (1 + (-(lam * (f i₀ : ℝ) / N) + c)
          + (-(lam * (f i₀ : ℝ) / N) + c) ^ 2 / 2 * K) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = _ := by
          congr 1
          field_simp
          ring

  have hS1 : ∑ f ∈ A, (f i₀ : ℝ) = #A * N / ((n : ℝ) + 1) := by
    rw [eq_div_iff hn1.ne']; exact m1
  have hS2 : ∑ f ∈ A, (f i₀ : ℝ) ^ 2 = #A * N * (2 * N + n) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    rw [eq_div_iff (by positivity)]; exact m2
  have hsum : ∑ f ∈ A, ((1 + c + c ^ 2 / 2 * K)
        + (-(lam / N) - lam * c * K / N) * (f i₀ : ℝ)
        + lam ^ 2 * K / (2 * (N : ℝ) ^ 2) * (f i₀ : ℝ) ^ 2) = #A * (1 + X) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, hS1, hS2, hX, hc, monomialVariance]
    field_simp
    ring
  calc ∑ f ∈ A, Real.exp (-(lam * (f i₀ : ℝ) / N))
      ≤ ∑ f ∈ A, Real.exp (-c) * ((1 + c + c ^ 2 / 2 * K)
        + (-(lam / N) - lam * c * K / N) * (f i₀ : ℝ)
        + lam ^ 2 * K / (2 * (N : ℝ) ^ 2) * (f i₀ : ℝ) ^ 2) := Finset.sum_le_sum hterm
    _ = Real.exp (-c) * (#A * (1 + X)) := by rw [← Finset.mul_sum, hsum]
    _ ≤ Real.exp (-c) * (#A * Real.exp X) := by
        gcongr
        linarith [Real.add_one_le_exp X]
    _ = _ := by
        rw [mul_left_comm, ← Real.exp_add, hX, hc]
        congr 2
        ring

theorem card_le_of_subset_chernoffRate (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    (d : κ → ℕ) (hd : ∀ h, 1 ≤ d h) {η lam : ℝ} (hlam : 0 ≤ lam) (hlam1 : lam ≤ n + 1)
    (E : Finset (κ → ι →₀ ℕ))
    (hE : E ⊆ Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h))
    (hEθ : ∀ J ∈ E, ∑ h, (J h i₀ : ℝ) / d h
      ≤ Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η) :
    (#E : ℝ)
      ≤ #(Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)) *
        Real.exp (-(Fintype.card κ * chernoffRate n η lam)
          + lam ^ 2 / 2 * (1 + 4 * lam / (9 * ((n : ℝ) + 1)))
            * ((n : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * ∑ h, ((d h : ℝ))⁻¹) := by
  refine (card_le_of_subset_of_sum_exp_le i₀ d hlam
    (fun h ↦ sum_exp_le_variance hn hcard i₀ (hd h) hlam hlam1) E hE hEθ).trans_eq ?_
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  congr 2
  rw [chernoffRate]
  field_simp
  ring

theorem card_le_of_subset_layerRate (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    (d : κ → ℕ) (hd : ∀ h, 1 ≤ d h) {η : ℝ} (hη : 0 ≤ η)
    (E : Finset (κ → ι →₀ ℕ))
    (hE : E ⊆ Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h))
    (hEθ : ∀ J ∈ E, ∑ h, (J h i₀ : ℝ) / d h
      ≤ Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η) :
    (#E : ℝ)
      ≤ #(Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)) *
        Real.exp (-(Fintype.card κ * layerRate n η) + layerError n η * ∑ h, ((d h : ℝ))⁻¹) := by
  have hS : 0 ≤ ∑ h, ((d h : ℝ))⁻¹ := Finset.sum_nonneg fun h _ ↦ by positivity
  have hκ : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  rcases le_total (((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 / 4)
    (chernoffRate n η (chernoffParam n η)) with h | h
  · refine (card_le_of_subset_chernoffRate hn hcard i₀ d hd (chernoffParam_nonneg hη)
      (chernoffParam_le η) E hE hEθ).trans ?_
    rw [layerRate, max_eq_right h]
    gcongr
    exact le_max_right _ _
  · refine (card_le_of_subset_eta hn hcard i₀ d hd hη E hE hEθ).trans ?_
    rw [layerRate, max_eq_left h]
    gcongr
    · linarith
    · exact le_max_left _ _

end Finset

end

end SubspaceVendoredSource120
