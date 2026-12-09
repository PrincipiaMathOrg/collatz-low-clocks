/-
Copyright (c) 2026 Ralf Stephan. All rights reserved. Original author: Ralf Stephan.
Apache 2.0; full license retained in RationalSubspaceLibrary01.
https://github.com/rwst/Subspace-Theorems, commit 2fc7bea12d398fbc8ea758ecb8516efe8e3ef33d.
Ported proof dependency for the exact Principia rational Subspace Theorem input.
Unused declarations are omitted based on the final theorem's kernel dependencies.
All retained statements and mathematical proof bodies remain the upstream ones.
-/
module
public import Collatz.Community.Ledger.RationalSubspaceCore07

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

/- Upstream proof source: DiophantineApproximation.ExceptionalSubspace; private names suffixed STV112. -/
section SubspaceVendoredSource112

@[expose] public section

noncomputable section

open Finset Module exteriorPower Matrix Real NumberField Height

def Module.Dual.vec {K ι : Type*} [Field K] [DecidableEq ι]
    (f : Dual K (ι → K)) : ι → K := fun j ↦ f (Pi.single j 1)

theorem Module.Dual.vec_dotProduct {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (f : Dual K (ι → K)) (x : ι → K) : f.vec ⬝ᵥ x = f x := by
  rw [Module.Dual.apply_eq_sum f x, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

theorem exists_smul_eq_of_forall_dotProduct_eq_zero {K ι : Type*} [Field K] [Fintype ι]
    {ζ ζ' : ι → K} (hζ' : ζ' ≠ 0)
    (h : ∀ x : ι → K, ζ' ⬝ᵥ x = 0 → ζ ⬝ᵥ x = 0) : ∃ μ : K, ζ = μ • ζ' := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hζ'
  rw [Pi.zero_apply] at hj
  refine ⟨ζ j / ζ' j, _root_.funext fun i ↦ ?_⟩
  have hx : ζ' ⬝ᵥ (ζ' j • Pi.single i 1 - ζ' i • Pi.single j (1 : K)) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_single, dotProduct_single]
    ring
  have hy := h _ hx
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_single, dotProduct_single] at hy
  simp only [smul_eq_mul, mul_one] at hy
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj]
  linear_combination hy

namespace AbsoluteValue

variable {K ι : Type*} [Field K]

theorem apply_sum_le_of_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (T : Finset ι) (f : ι → K) {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ i ∈ T, v (f i) ≤ b) :
    v (∑ i ∈ T, f i) ≤ b :=
  Finset.sum_induction f (fun t ↦ v t ≤ b) (fun p q hp hq ↦ (hv p q).trans (max_le hp hq))
    (by simpa using hb0) hb

end AbsoluteValue

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
  {S₀ : Finset (FinitePlace K)} {c : AbsoluteValue K ℝ → ι → ℝ}

omit [Fintype ι] in

theorem prod_mul_rpow_eq_mul_rpow_weightAt {Q : ℝ} (hQ : 0 < Q) (A : ℝ)
    (k : AbsoluteValue K ℝ → ι) :
    (∏ w : InfinitePlace K, (A * Q ^ c w.1 (k w.1)) ^ w.mult)
      * ∏ w ∈ S₀, (A * Q ^ c w.1 (k w.1)) ^ (fun _ ↦ 1 : FinitePlace K → ℕ) w
      = A ^ (Height.totalWeight K + #S₀) * Q ^ weightAt S₀ c k := by
  rw [prod_mul_rpow_pow hQ univ (fun w : InfinitePlace K ↦ c w.1 (k w.1)) (fun w ↦ w.mult),
    prod_mul_rpow_pow hQ S₀ (fun w : FinitePlace K ↦ c w.1 (k w.1)) (fun _ ↦ 1),
    mul_mul_mul_comm, ← pow_add, ← Real.rpow_add hQ]
  refine congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_)
  · rw [← NumberField.totalWeight_eq_sum_mult K, Finset.sum_const, smul_eq_mul, mul_one]
  · rw [weightAt]
    simp only [Nat.cast_one, mul_one]
    exact congrArg₂ _ (Finset.sum_congr rfl fun w _ ↦ by ring) rfl

omit [Fintype ι] in

theorem one_le_mul_mulHeight_rpow_weightAt {κ : Type*} [Finite κ] {Q : ℝ} (hQ : 1 ≤ Q) {D : K}
    (hD : D ≠ 0) {A : ℝ} (hA : 1 ≤ A) {ζ : κ → K} (hζ : ζ ≠ 0) {k : AbsoluteValue K ℝ → ι}
    (hI : ∀ w : InfinitePlace K, w D ≤ A * (⨆ i, w (ζ i)) * Q ^ c w.1 (k w.1))
    (hF : ∀ w ∈ S₀, w D ≤ A * (⨆ i, w (ζ i)) * Q ^ c w.1 (k w.1))
    (hO : ∀ w : FinitePlace K, w ∉ S₀ → w D ≤ ⨆ i, w (ζ i)) :
    (1 : ℝ) ≤ A ^ (Height.totalWeight K + #S₀) * Height.mulHeight ζ * Q ^ weightAt S₀ c k := by
  classical
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hnn : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ⨆ i, v (ζ i) :=
    fun v ↦ Real.iSup_nonneg fun i ↦ v.nonneg _
  set g : FinitePlace K → ℝ := fun w ↦ if w ∈ S₀ then A * Q ^ c w.1 (k w.1) else 1 with hg
  have hgsub : Function.mulSupport g ⊆ (S₀ : Set (FinitePlace K)) := fun w hw ↦ by
    by_contra h
    exact hw (by simp only [g, ite_eq_right_iff]; exact fun h' ↦ absurd h' h)
  have hgsupp : g.HasFiniteMulSupport := S₀.finite_toSet.subset hgsub
  have hζsupp := FinitePlace.hasFiniteMulSupport_iSup hζ
  have hfin : ∀ w : FinitePlace K, w D ≤ g w * ⨆ i, w (ζ i) := fun w ↦ by
    by_cases hw : w ∈ S₀
    · simp only [g, hw, ↓reduceIte]
      exact (hF w hw).trans_eq (mul_right_comm _ _ _)
    · simp only [g, hw, ↓reduceIte, one_mul]
      exact hO w hw
  have hpf := NumberField.prod_abs_eq_one hD
  have h1 : (∏ w : InfinitePlace K, w D ^ w.mult)
      ≤ ∏ w : InfinitePlace K, ((A * Q ^ c w.1 (k w.1)) * ⨆ i, w (ζ i)) ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (w.1.nonneg _) _)
      fun w _ ↦ pow_le_pow_left₀ (w.1.nonneg _) ((hI w).trans_eq (mul_right_comm _ _ _)) _
  have h2 : (∏ᶠ w : FinitePlace K, w D) ≤ (∏ᶠ w, g w) * ∏ᶠ w : FinitePlace K, ⨆ i, w (ζ i) := by
    rw [← finprod_mul_distrib hgsupp hζsupp]
    exact finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hD) (fun w ↦ w.1.nonneg _)
      ((hgsupp.union hζsupp).subset (Function.mulSupport_mul _ _)) hfin
  have hgS : ∏ᶠ w, g w
      = ∏ w ∈ S₀, (A * Q ^ c w.1 (k w.1)) ^ (fun _ ↦ 1 : FinitePlace K → ℕ) w := by
    rw [finprod_eq_prod_of_mulSupport_subset g hgsub]
    exact Finset.prod_congr rfl fun w hw ↦ by simp [g, hw]
  have hsplit : ∏ w : InfinitePlace K, ((A * Q ^ c w.1 (k w.1)) * ⨆ i, w (ζ i)) ^ w.mult
      = (∏ w : InfinitePlace K, (A * Q ^ c w.1 (k w.1)) ^ w.mult)
        * ∏ w : InfinitePlace K, (⨆ i, w (ζ i)) ^ w.mult := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ ↦ mul_pow _ _ _
  have hpos : (0 : ℝ) ≤ ∏ w : InfinitePlace K, ((A * Q ^ c w.1 (k w.1)) * ⨆ i, w (ζ i)) ^ w.mult :=
    Finset.prod_nonneg fun w _ ↦ pow_nonneg (mul_nonneg (by positivity) (hnn w.1)) _
  have h3 := mul_le_mul h1 h2 (finprod_nonneg fun w ↦ w.1.nonneg _) hpos
  rw [hpf, hsplit, hgS] at h3
  rw [NumberField.mulHeight_eq hζ, mul_right_comm,
    ← prod_mul_rpow_eq_mul_rpow_weightAt hQ0 A k]
  refine h3.trans (le_of_eq ?_)
  ring

variable {n : ℕ} [LinearOrder ι]

omit [NumberField K] in

theorem mem_span_vec_of_normal {V : Submodule K (ι → K)} {y : Fin n → ι → K}
    (hyli : LinearIndependent K y) (hyspan : Submodule.span K (Set.range y) = V)
    (hlk : 1 + n = Fintype.card ι) {ζ : ι → K} (hker : ∀ x, x ∈ V ↔ ζ ⬝ᵥ x = 0)
    {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l) (T : Finset ι)
    (hT : ∀ i, i ∈ T ↔
      plucker n (fun j i' ↦ l i' (y j)) (Set.powersetCard.omitOne hlk i) ≠ 0) :
    ζ ∈ Submodule.span K (Set.range fun i : {i : ι // i ∈ T} ↦ (l i.1).vec) := by
  classical
  have hinj : Function.Injective (LinearMap.pi l) := by
    obtain ⟨e, he⟩ := LinearMap.exists_inverse_forms hl
    exact fun x x' hx ↦ _root_.funext fun i ↦ by
      rw [← he x i, ← he x' i]
      exact congrArg (e i) hx
  have hy'li : LinearIndependent K (fun j i' ↦ l i' (y j)) := by
    have : (fun j ↦ (fun i' ↦ l i' (y j))) = (LinearMap.pi l) ∘ y := rfl
    rw [this]
    exact hyli.map' (LinearMap.pi l) (LinearMap.ker_eq_bot.mpr hinj)
  obtain ⟨d, hd0, hdker, hdsupp⟩ := Submodule.exists_normal hy'li rfl hlk
  set ζ' : ι → K := ∑ i, d i • (l i).vec with hζ'def
  have hζ'dot : ∀ x : ι → K, ζ' ⬝ᵥ x = d ⬝ᵥ (LinearMap.pi l x) := by
    intro x
    rw [hζ'def, _root_.sum_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_dotProduct, smul_eq_mul, Module.Dual.vec_dotProduct]
      rfl
  have hmapV : Submodule.span K (Set.range (fun j i' ↦ l i' (y j) : Fin n → ι → K))
      = Submodule.map (LinearMap.pi l) V := by
    rw [← hyspan, ← Submodule.span_image, ← Set.range_comp]
    rfl
  have hker' : ∀ x : ι → K, ζ' ⬝ᵥ x = 0 ↔ x ∈ V := by
    intro x
    rw [hζ'dot, ← hdker, hmapV]
    constructor
    · rintro ⟨z, hz, hzx⟩
      rwa [hinj hzx] at hz
    · exact fun hx ↦ ⟨x, hx, rfl⟩
  have hζ'0 : ζ' ≠ 0 := by
    intro h
    have hV : V = ⊤ := by
      refine eq_top_iff.mpr fun x _ ↦ (hker' x).mp ?_
      rw [h]
      simp
    have h1 : Module.finrank K V = n := by
      rw [← hyspan]
      exact (finrank_span_eq_card hyli).trans (Fintype.card_fin n)
    rw [hV, finrank_top, finrank_fintype_fun_eq_card] at h1
    omega
  obtain ⟨μ, hμ⟩ := exists_smul_eq_of_forall_dotProduct_eq_zero hζ'0
    fun x hx ↦ (hker x).mp ((hker' x).mp hx)
  refine (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨fun i ↦ μ * d i.1, ?_⟩
  rw [hμ, hζ'def, Finset.smul_sum]
  rw [Finset.sum_coe_sort T (fun i ↦ (μ * d i) • (l i).vec)]
  refine (Finset.sum_subset (Finset.subset_univ T) fun i _ hi ↦ ?_).trans
    (Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul])
  rw [(hdsupp i).mp (not_not.mp (fun hc ↦ hi ((hT i).mpr hc))), mul_zero, zero_smul]

variable [Nonempty ι] {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}

def patternSpace (S₀ : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (p : (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ S₀} → Finset ι)) :
    Submodule K (ι → K) :=
  (⨅ w : InfinitePlace K,
      Submodule.span K (Set.range fun i : {i : ι // i ∈ p.1 w} ↦ (L w.1 i.1).vec))
    ⊓ ⨅ w : {w : FinitePlace K // w ∈ S₀},
      Submodule.span K (Set.range fun i : {i : ι // i ∈ p.2 w} ↦ (L w.1.1 i.1).vec)

omit [NumberField K] [Nonempty ι] in

theorem apply_dotProduct_le_of_mem_span_vec (v : AbsoluteValue K ℝ) {l : ι → Dual K (ι → K)}
    (hl : LinearIndependent K l) (T : Finset ι) {ζ : ι → K}
    (hζ : ζ ∈ Submodule.span K (Set.range fun i : {i : ι // i ∈ T} ↦ (l i.1).vec)) (x : ι → K)
    {b : ℝ} (hb : 0 ≤ b) (hx : ∀ i ∈ T, v (l i x) ≤ b) :
    v (ζ ⬝ᵥ x) ≤ Fintype.card ι * invFormBound v l * (⨆ k, v (ζ k)) * b := by
  classical
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hζ
  set β' : ι → K := fun i ↦ if h : i ∈ T then β ⟨i, h⟩ else 0 with hβ'
  refine apply_dotProduct_le_of_forall_eq_sum v hl (T := T) (β := β')
    (fun i hi ↦ by simp [β', hi]) (fun x' ↦ ?_) x hb hx
  rw [← hβ, _root_.sum_dotProduct]
  have h1 : ∑ i : {i : ι // i ∈ T}, (β i • (l i.1).vec) ⬝ᵥ x' = ∑ i ∈ T, β' i * l i x' := by
    rw [← Finset.sum_coe_sort T (fun i ↦ β' i * l i x')]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_dotProduct, smul_eq_mul, Module.Dual.vec_dotProduct]
      simp [β', i.2]
  rw [h1]
  exact Finset.sum_subset (Finset.subset_univ T) fun i _ hi ↦ by simp [β', hi]

variable (S₀ L) in

def patternHeight
    (p : (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ S₀} → Finset ι)) : ℝ :=
  sInf ((fun ζ ↦ Height.mulHeight ζ) '' {ζ | ζ ∈ patternSpace S₀ L p ∧ ζ ≠ 0})

variable (S₀ L) in
open scoped Classical in

def patternHeightBound : ℝ :=
  ∑ p : (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ S₀} → Finset ι),
    max 1 (patternHeight S₀ L p)

variable (S₀ L) in

def patternConst : ℝ :=
  Fintype.card ι * (1 + ∑ w : InfinitePlace K, invFormBound w.1 (L w.1)
    + ∑ w : {w : FinitePlace K // w ∈ S₀}, invFormBound w.1.1 (L w.1.1))

omit [Nonempty ι] in
open scoped Classical in

theorem exists_mem_patternSpace_mulHeight_le
    (p : (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ S₀} → Finset ι))
    (h : ∃ ξ ∈ patternSpace S₀ L p, ξ ≠ 0) :
    ∃ ζ ∈ patternSpace S₀ L p, ζ ≠ 0 ∧ Height.mulHeight ζ ≤ 2 * patternHeightBound S₀ L := by
  classical
  set U : Set ℝ := (fun ζ ↦ Height.mulHeight ζ) '' {ζ | ζ ∈ patternSpace S₀ L p ∧ ζ ≠ 0}
  have hUne : U.Nonempty := by
    obtain ⟨ξ, hξ, hξ0⟩ := h
    exact ⟨_, ξ, ⟨hξ, hξ0⟩, rfl⟩
  have hinf1 : 1 ≤ patternHeight S₀ L p :=
    le_csInf hUne (by rintro _ ⟨ζ, -, rfl⟩; exact Height.one_le_mulHeight _)
  obtain ⟨_, ⟨ζ, ⟨hζ, hζ0⟩, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt hUne (lt_two_mul_self (by linarith) : patternHeight S₀ L p < _)
  refine ⟨ζ, hζ, hζ0, hlt.le.trans ?_⟩
  have hle : max 1 (patternHeight S₀ L p) ≤ patternHeightBound S₀ L :=
    Finset.single_le_sum (f := fun p ↦ max 1 (patternHeight S₀ L p))
      (fun p _ ↦ zero_le_one.trans (le_max_left _ _)) (Finset.mem_univ p)
  linarith [le_max_right 1 (patternHeight S₀ L p)]

theorem exists_finite_forall_mem_of_weightAt_lt {n : ℕ} (hlk : 1 + n = Fintype.card ι)
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ S₀, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (𝒲 : Set (Submodule K (ι → K))) (C₄ : ℝ), 𝒲.Finite ∧
      𝒲.ncard ≤ 1 ∧
      C₄ = 4 * ((Height.totalWeight K + #S₀ : ℕ) * Real.log (patternConst S₀ L)
        + Real.log (2 * patternHeightBound S₀ L)) + 1 ∧
      ∀ Q : ℝ, 1 ≤ Q → C₄ / ε ≤ Real.log Q →
      ∀ y : Fin n → ι → K, LinearIndependent K y →
        (∀ j, y j ∈ approxDomain S₀ L c Q) →
        ∀ k : AbsoluteValue K ℝ → ι,
          (∀ (w : InfinitePlace K) (i : ι),
             plucker n (fun j i' ↦ L w.1 i' (y j)) (Set.powersetCard.omitOne hlk i) ≠ 0 →
             c w.1 i ≤ c w.1 (k w.1)) →
          (∀ w ∈ S₀, ∀ i : ι,
             plucker n (fun j i' ↦ L w.1 i' (y j)) (Set.powersetCard.omitOne hlk i) ≠ 0 →
             c w.1 i ≤ c w.1 (k w.1)) →
          weightAt S₀ c k < -ε / 4 →
          Submodule.span K (Set.range y) ∈ 𝒲 := by
  classical
  have hchoice : ∀ p : (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ S₀} → Finset ι),
      ∃ ζ : ι → K, (∃ ξ ∈ patternSpace S₀ L p, ξ ≠ 0) →
        ζ ∈ patternSpace S₀ L p ∧ ζ ≠ 0 ∧ Height.mulHeight ζ ≤ 2 * patternHeightBound S₀ L := by
    intro p
    by_cases h : ∃ ξ ∈ patternSpace S₀ L p, ξ ≠ 0
    · obtain ⟨ζ, hζ, hζ0, hH⟩ := exists_mem_patternSpace_mulHeight_le p h
      exact ⟨ζ, fun _ ↦ ⟨hζ, hζ0, hH⟩⟩
    · exact ⟨0, fun hc ↦ absurd hc h⟩
  choose ζ hdata using hchoice
  set m : ℕ := Height.totalWeight K + #S₀ with hm
  set A := patternConst S₀ L with hAdef
  set HB := patternHeightBound S₀ L with hHB
  have hIFB : ∀ v : AbsoluteValue K ℝ, LinearIndependent K (L v) → 0 ≤ invFormBound v (L v) :=
    fun v _ ↦ by rw [invFormBound]; positivity
  have hsumI : 0 ≤ ∑ w : InfinitePlace K, invFormBound w.1 (L w.1) :=
    Finset.sum_nonneg fun w _ ↦ hIFB _ (hLinf w)
  have hsumF : 0 ≤ ∑ w : {w : FinitePlace K // w ∈ S₀}, invFormBound w.1.1 (L w.1.1) :=
    Finset.sum_nonneg fun w _ ↦ hIFB _ (hLfin w.1 w.2)
  have hN1 : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
  have hA1 : 1 ≤ A := by
    rw [hAdef, patternConst]
    nlinarith
  have hAI : ∀ w : InfinitePlace K, Fintype.card ι * invFormBound w.1 (L w.1) ≤ A := by
    intro w
    rw [hAdef, patternConst]
    have := Finset.single_le_sum (f := fun w : InfinitePlace K ↦ invFormBound w.1 (L w.1))
      (fun w _ ↦ hIFB _ (hLinf w)) (Finset.mem_univ w)
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hAF : ∀ w : {w : FinitePlace K // w ∈ S₀},
      Fintype.card ι * invFormBound w.1.1 (L w.1.1) ≤ A := by
    intro w
    rw [hAdef, patternConst]
    have := Finset.single_le_sum
      (f := fun w : {w : FinitePlace K // w ∈ S₀} ↦ invFormBound w.1.1 (L w.1.1))
      (fun w _ ↦ hIFB _ (hLfin w.1 w.2)) (Finset.mem_univ w)
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

  set pat : (InfinitePlace K → ι) × ({w : FinitePlace K // w ∈ S₀} → ι) →
      (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ S₀} → Finset ι) :=
    fun k ↦ (fun w ↦ univ.filter fun i ↦ c w.1 i ≤ c w.1 (k.1 w),
      fun w ↦ univ.filter fun i ↦ c w.1.1 i ≤ c w.1.1 (k.2 w)) with hpat
  set pat' : (AbsoluteValue K ℝ → ι) →
      (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ S₀} → Finset ι) :=
    fun k ↦ pat (fun w ↦ k w.1, fun w ↦ k w.1.1) with hpat'

  set B : Set (AbsoluteValue K ℝ → ι) :=
    {k | weightAt S₀ c k < -ε / 4 ∧ ∃ ξ ∈ patternSpace S₀ L (pat' k), ξ ≠ 0} with hBdef
  refine ⟨if hB : B.Nonempty then {LinearMap.ker (Module.piEquiv ι K K (ζ (pat' hB.some)))}
      else ∅, 4 * ((m : ℝ) * Real.log A + Real.log (2 * HB)) + 1, ?_, ?_, rfl, ?_⟩
  · split_ifs
    · exact Set.finite_singleton _
    · exact Set.finite_empty
  · split_ifs
    · rw [Set.ncard_singleton]
    · rw [Set.ncard_empty]; exact zero_le_one
  intro Q hQ hQlarge y hyli hy k hkI hkF hbad
  have hQ0 : (0 : ℝ) < Q := by linarith
  set T : AbsoluteValue K ℝ → Finset ι := fun v ↦
    univ.filter fun i ↦ plucker n (fun j i' ↦ L v i' (y j))
      (Set.powersetCard.omitOne hlk i) ≠ 0 with hT
  set p₀ := pat' k with hp₀
  obtain ⟨ζQ, hζQ0, hζQker, -⟩ := Submodule.exists_normal hyli rfl hlk
  have hmemT : ∀ (v : AbsoluteValue K ℝ) (i : ι), i ∈ T v ↔
      plucker n (fun j i' ↦ L v i' (y j)) (Set.powersetCard.omitOne hlk i) ≠ 0 := by
    intro v i
    rw [hT]
    simp

  have hspan : ∀ (v : AbsoluteValue K ℝ), (∀ i, i ∈ T v → c v i ≤ c v (k v)) →
      LinearIndependent K (L v) →
      ζQ ∈ Submodule.span K (Set.range
        fun i : {i : ι // i ∈ univ.filter fun i ↦ c v i ≤ c v (k v)} ↦ (L v i.1).vec) := by
    intro v hkv hv
    refine Submodule.span_mono ?_ (mem_span_vec_of_normal hyli rfl hlk hζQker hv (T v) (hmemT v))
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hkv i.1 i.2⟩⟩, rfl⟩
  have hζQU : ζQ ∈ patternSpace S₀ L p₀ := by
    refine ⟨Submodule.mem_iInf _ |>.mpr fun w ↦ ?_, Submodule.mem_iInf _ |>.mpr fun w ↦ ?_⟩
    · exact hspan w.1 (fun i hi ↦ hkI w i ((hmemT w.1 i).mp hi)) (hLinf w)
    · exact hspan w.1.1 (fun i hi ↦ hkF w.1 w.2 i ((hmemT w.1.1 i).mp hi)) (hLfin w.1 w.2)

  have hB : B.Nonempty := ⟨k, hbad, ζQ, hζQU, hζQ0⟩
  set k₀ := hB.some with hk₀def
  have hk₀ : k₀ ∈ B := hB.some_mem
  set p₁ := pat' k₀ with hp₁
  obtain ⟨hζU, hζ0, hζH⟩ := hdata p₁ hk₀.2
  have hvanish : ∀ j, ζ p₁ ⬝ᵥ y j = 0 := by
    intro j
    by_contra hne
    have hnn : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ⨆ i, v (ζ p₁ i) :=
      fun v ↦ Real.iSup_nonneg fun i ↦ v.nonneg _
    have hI : ∀ w : InfinitePlace K,
        w (ζ p₁ ⬝ᵥ y j) ≤ A * (⨆ i, w (ζ p₁ i)) * Q ^ c w.1 (k₀ w.1) := by
      intro w
      refine (apply_dotProduct_le_of_mem_span_vec w.1 (hLinf w) _
        (Submodule.mem_iInf _ |>.mp hζU.1 w) (y j) (b := Q ^ c w.1 (k₀ w.1))
        (Real.rpow_nonneg hQ0.le _)
        fun i hi ↦ ?_).trans ?_
      · exact le_trans ((hy j).1 w i)
          (Real.rpow_le_rpow_of_exponent_le hQ (Finset.mem_filter.1 hi).2)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hAI w) (hnn w.1))
          (Real.rpow_nonneg hQ0.le _)
    have hF : ∀ w ∈ S₀, w (ζ p₁ ⬝ᵥ y j) ≤ A * (⨆ i, w (ζ p₁ i)) * Q ^ c w.1 (k₀ w.1) := by
      intro w hw
      refine (apply_dotProduct_le_of_mem_span_vec w.1 (hLfin w hw) _
        (Submodule.mem_iInf _ |>.mp hζU.2 ⟨w, hw⟩) (y j) (b := Q ^ c w.1 (k₀ w.1))
        (Real.rpow_nonneg hQ0.le _)
        fun i hi ↦ ?_).trans ?_
      · exact le_trans ((hy j).2.1 w hw i)
          (Real.rpow_le_rpow_of_exponent_le hQ (Finset.mem_filter.1 hi).2)
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hAF ⟨w, hw⟩) (hnn w.1)) (Real.rpow_nonneg hQ0.le _)
    have hO : ∀ w : FinitePlace K, w ∉ S₀ → w (ζ p₁ ⬝ᵥ y j) ≤ ⨆ i, w (ζ p₁ i) := by
      intro w hw
      rw [dotProduct]
      refine AbsoluteValue.apply_sum_le_of_le_of_isNonarchimedean (fun a b ↦ w.add_le a b)
        univ _ (hnn w.1) fun i _ ↦ ?_
      rw [map_mul]
      have h1 : w (ζ p₁ i) ≤ ⨆ i, w (ζ p₁ i) := Finite.le_ciSup_of_le i le_rfl
      have hmul := mul_le_mul h1 ((hy j).2.2 w hw i) (w.1.nonneg _) (hnn w.1)
      rwa [mul_one] at hmul
    have hone := one_le_mul_mulHeight_rpow_weightAt (c := c) hQ hne hA1 hζ0 hI hF hO
    have hstep : Q ^ weightAt S₀ c k₀ ≤ Q ^ (-ε / 4) :=
      Real.rpow_le_rpow_of_exponent_le hQ hk₀.1.le
    have hApos : (0 : ℝ) < A ^ m := pow_pos (by linarith) _
    have hH1 : (1 : ℝ) ≤ Height.mulHeight (ζ p₁) := Height.one_le_mulHeight _
    have hHB : (0 : ℝ) < 2 * HB := by linarith
    have h2 : (1 : ℝ) ≤ A ^ m * (2 * HB) * Q ^ (-ε / 4) :=
      le_trans hone (mul_le_mul (mul_le_mul_of_nonneg_left hζH hApos.le) hstep
        (Real.rpow_nonneg hQ0.le _) (mul_nonneg hApos.le hHB.le))
    have h3 : Q ^ (ε / 4) ≤ A ^ m * (2 * HB) := by
      rw [show (-ε / 4 : ℝ) = -(ε / 4) by ring, Real.rpow_neg hQ0.le] at h2
      have hp : (0 : ℝ) < Q ^ (ε / 4) := Real.rpow_pos_of_pos hQ0 _
      have hmul := mul_le_mul_of_nonneg_right h2 hp.le
      rwa [one_mul, mul_assoc, inv_mul_cancel₀ hp.ne', mul_one] at hmul
    have h4 : (ε / 4) * Real.log Q ≤ (m : ℝ) * Real.log A + Real.log (2 * HB) := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hQ0 (ε / 4)) h3
      rwa [Real.log_rpow hQ0, Real.log_mul hApos.ne' hHB.ne', Real.log_pow] at this
    have h5 : (4 * ((m : ℝ) * Real.log A + Real.log (2 * HB)) + 1) / ε ≤ Real.log Q := hQlarge
    rw [div_le_iff₀ hε] at h5
    nlinarith
  have hVrank : Module.finrank K (Submodule.span K (Set.range y)) = n :=
    (finrank_span_eq_card hyli).trans (Fintype.card_fin n)
  have hle : Submodule.span K (Set.range y) ≤ LinearMap.ker (Module.piEquiv ι K K (ζ p₁)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul]
    have := hvanish j
    rw [dotProduct_comm] at this
    simpa [dotProduct] using this
  have hlt : Module.finrank K (LinearMap.ker (Module.piEquiv ι K K (ζ p₁))) < Fintype.card ι := by
    have hne : Module.piEquiv ι K K (ζ p₁) ≠ 0 := by
      simpa using (Module.piEquiv ι K K).map_eq_zero_iff.not.mpr hζ0
    have := Submodule.finrank_lt (K := K) (V := ι → K)
      (s := LinearMap.ker (Module.piEquiv ι K K (ζ p₁))) (by rwa [Ne, LinearMap.ker_eq_top])
    rwa [finrank_fintype_fun_eq_card] at this
  have heq := Submodule.eq_of_le_of_finrank_le hle (by rw [hVrank]; omega)
  simp only [hB, ↓reduceDIte, Set.mem_singleton_iff]
  exact heq

omit [NumberField K] [Nonempty ι] in

theorem _root_.Set.powersetCard.omitOne_surjective {n : ℕ} (hlk : 1 + n = Fintype.card ι) :
    Function.Surjective (Set.powersetCard.omitOne (ι := ι) hlk) := fun s ↦
  ⟨Set.powersetCard.ofSingleton.symm (Set.powersetCard.compl hlk s), by
    rw [Set.powersetCard.omitOne, Equiv.apply_symm_apply, Equiv.symm_apply_apply]⟩

theorem exists_finite_forall_logHeight_approxSpan {n : ℕ} (hlk : 1 + n = Fintype.card ι)
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ S₀, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) (hweight : approxWeight S₀ c ≤ -ε / 2) :
    ∃ (𝒲 : Set (Submodule K (ι → K))) (C₄ C₅ C₆ : ℝ), 𝒲.Finite ∧
      𝒲.ncard ≤ 1 ∧
      C₄ = 4 * ((Height.totalWeight K + #S₀ : ℕ) * Real.log (patternConst S₀ L)
        + Real.log (2 * patternHeightBound S₀ L)) + 1 ∧
      C₅ = |((Fintype.card (InfinitePlace K) + #S₀ : ℕ) : ℝ) * Real.log (normalKappa n S₀ L)⁻¹
        + (Height.totalWeight K : ℝ) * Real.log n.factorial| ∧
      ∀ Q : ℝ, 1 ≤ Q → C₄ / ε ≤ Real.log Q →
        Module.finrank K (approxSpan S₀ L c Q) = n →
          approxSpan S₀ L c Q ∈ 𝒲 ∨
            (ε * Real.log Q / (4 * (Fintype.card (InfinitePlace K) + #S₀ : ℕ))
                  - C₅ ≤ (approxSpan S₀ L c Q).logHeight ∧
              (approxSpan S₀ L c Q).logHeight
                ≤ (n : ℝ) * (∑ w : InfinitePlace K, (w.mult : ℝ) * cMax c w.1
                    + ∑ w ∈ S₀, cMax c w.1) * Real.log Q + C₆) := by
  classical
  obtain ⟨𝒲, C₄, h𝒲fin, h𝒲card, hC₄eq, hexc⟩ :=
    exists_finite_forall_mem_of_weightAt_lt (c := c) hlk hLinf hLfin hε
  obtain ⟨C₆, hC₆1, hC₆⟩ := exists_one_le_forall_mulHeight_plucker_le (c := c) hLinf hLfin
  obtain ⟨κ, hκ0, hκeq, hκ⟩ := exists_pos_forall_prod_le (c := c) hlk hLinf hLfin
  set NS : ℕ := Fintype.card (InfinitePlace K) + #S₀ with hNS
  have hNS1 : 1 ≤ NS := by
    have : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
    omega
  refine ⟨𝒲, C₄, |(NS : ℝ) * Real.log κ⁻¹
      + (Height.totalWeight K : ℝ) * Real.log n.factorial|, Real.log C₆, h𝒲fin, h𝒲card, hC₄eq,
      by rw [hκeq], ?_⟩
  intro Q hQ hQlarge hrank
  have hQ0 : (0 : ℝ) < Q := by linarith
  obtain ⟨y, hymem, hyli, hyspan⟩ :=
    Submodule.exists_linearIndependent_fin (s := approxDomain S₀ L c Q) (n := n) hrank
  have hVeq : Submodule.span K (Set.range y) = approxSpan S₀ L c Q := hyspan
  have hHeq : (approxSpan S₀ L c Q).logHeight = Real.log (Height.mulHeight (plucker n y)) := by
    rw [← hVeq, Submodule.logHeight_eq_log_mulHeight, Submodule.mulHeight_span_range hyli]
  set H := Height.mulHeight (plucker n y) with hHdef
  have hH1 : 1 ≤ H := Height.one_le_mulHeight _
  have hH0 : (0 : ℝ) < H := by linarith

  have hupper : (approxSpan S₀ L c Q).logHeight
      ≤ (n : ℝ) * (∑ w : InfinitePlace K, (w.mult : ℝ) * cMax c w.1
          + ∑ w ∈ S₀, cMax c w.1) * Real.log Q + Real.log C₆ := by
    rw [hHeq]
    refine le_trans (Real.log_le_log hH0 (hC₆ Q hQ y hyli hymem)) (le_of_eq ?_)
    rw [Real.log_mul (by linarith) (by positivity), Real.log_rpow hQ0]
    ring

  set T : AbsoluteValue K ℝ → Finset ι := fun v ↦
    univ.filter fun i ↦ plucker n (fun j i' ↦ L v i' (y j))
      (Set.powersetCard.omitOne hlk i) ≠ 0 with hT
  have hmemT : ∀ (v : AbsoluteValue K ℝ) (i : ι), i ∈ T v ↔
      plucker n (fun j i' ↦ L v i' (y j)) (Set.powersetCard.omitOne hlk i) ≠ 0 := by
    intro v i
    rw [hT]
    simp
  have hTne : ∀ v : AbsoluteValue K ℝ, LinearIndependent K (L v) → (T v).Nonempty := by
    intro v hv
    obtain ⟨e, he⟩ := LinearMap.exists_inverse_forms hv
    have hinj : Function.Injective (LinearMap.pi (L v)) := fun x x' hx ↦
      _root_.funext fun i ↦ by rw [← he x i, ← he x' i]; exact congrArg (e i) hx
    have hy'li : LinearIndependent K (fun j i' ↦ L v i' (y j)) := by
      have hcomp : (fun j ↦ (fun i' ↦ L v i' (y j))) = (LinearMap.pi (L v)) ∘ y := rfl
      rw [hcomp]
      exact hyli.map' (LinearMap.pi (L v)) (LinearMap.ker_eq_bot.mpr hinj)
    obtain ⟨s, hs⟩ := Function.ne_iff.mp (plucker_ne_zero hy'li)
    obtain ⟨i, rfl⟩ := Set.powersetCard.omitOne_surjective hlk s
    exact ⟨i, (hmemT v i).mpr (by simpa using hs)⟩
  have hex : ∀ v : AbsoluteValue K ℝ, ∃ i : ι,
      ((T v).Nonempty → i ∈ T v) ∧ ∀ i' ∈ T v, c v i' ≤ c v i := by
    intro v
    by_cases h : (T v).Nonempty
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (T v) (c v) h
      exact ⟨i, fun _ ↦ hi, hmax⟩
    · exact ⟨Classical.ofNonempty, fun hc ↦ absurd hc h, fun i' hi' ↦ absurd ⟨i', hi'⟩ h⟩
  choose k hkmem hkmax using hex
  rcases lt_or_ge (weightAt S₀ c k) (-ε / 4) with hbad | hgood
  · exact Or.inl (hVeq ▸ hexc Q hQ hQlarge y hyli hymem k
      (fun w i hi ↦ hkmax w.1 i ((hmemT w.1 i).mpr hi))
      (fun w _ i hi ↦ hkmax w.1 i ((hmemT w.1 i).mpr hi)) hbad)
  · refine Or.inr ⟨?_, hupper⟩
    have hsI : ∀ w : InfinitePlace K,
        plucker n (fun j i ↦ L w.1 i (y j)) (Set.powersetCard.omitOne hlk (k w.1)) ≠ 0 :=
      fun w ↦ (hmemT w.1 (k w.1)).mp (hkmem w.1 (hTne w.1 (hLinf w)))
    have hsF : ∀ w ∈ S₀,
        plucker n (fun j i ↦ L w.1 i (y j)) (Set.powersetCard.omitOne hlk (k w.1)) ≠ 0 :=
      fun w hw ↦ (hmemT w.1 (k w.1)).mp (hkmem w.1 (hTne w.1 (hLfin w hw)))
    have hlow := hκ y hyli hymem (fun v ↦ Set.powersetCard.omitOne hlk (k v)) hsI hsF
    have hup := prod_apply_plucker_pi_le (c := c) hlk hQ hymem k
    have hchain : κ ^ NS * H
        ≤ H ^ NS * ((n.factorial : ℝ) ^ Height.totalWeight K * Q ^ (-ε / 4)) := by
      refine le_trans hlow (mul_le_mul_of_nonneg_left (le_trans hup ?_) (pow_nonneg hH0.le _))
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ ?_) (by positivity)
      linarith
    have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    have hlog := Real.log_le_log (by positivity) hchain
    rw [Real.log_mul (by positivity) (by linarith), Real.log_pow,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_rpow hQ0] at hlog
    have hLH : (0 : ℝ) ≤ Real.log H := Real.log_nonneg hH1
    have hLn : (0 : ℝ) ≤ Real.log (n.factorial : ℝ) := Real.log_nonneg hfac
    have hNSr : (1 : ℝ) ≤ (NS : ℝ) := by exact_mod_cast hNS1
    set C₅ := |(NS : ℝ) * Real.log κ⁻¹
      + (Height.totalWeight K : ℝ) * Real.log n.factorial| with hC₅def
    have hC₅ : (NS : ℝ) * (-Real.log κ)
        + (Height.totalWeight K : ℝ) * Real.log n.factorial ≤ C₅ := by
      rw [hC₅def, ← Real.log_inv κ]
      exact le_abs_self _
    have hC₅0 : (0 : ℝ) ≤ C₅ := abs_nonneg _
    have hkey : (0 : ℝ) ≤ C₅ * ((NS : ℝ) - 1) := mul_nonneg hC₅0 (by linarith)
    rw [hHeq, div_sub' (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [hlog, hLH, hLn, hNSr, hC₅, hC₅0, hkey]

end NumberField

end

end

end SubspaceVendoredSource112

/- Upstream proof source: DiophantineApproximation.MultiHomogeneous; private names suffixed STV113. -/
section SubspaceVendoredSource113

@[expose] public section

open Finset

namespace MvPolynomial

variable {κ ι R : Type*} [CommRing R] [Fintype ι]

def IsMultiHomogeneous (d : κ → ℕ) (P : MvPolynomial (κ × ι) R) : Prop :=
  ∀ ⦃ν : κ × ι →₀ ℕ⦄, P.coeff ν ≠ 0 → ∀ h, ∑ i, ν (h, i) = d h

section Weight

variable [Finite κ] [DecidableEq κ]

def blockWeight (κ ι : Type*) [DecidableEq κ] : κ × ι → (κ → ℕ) := fun p ↦ Pi.single p.1 1

theorem weight_blockWeight (ν : κ × ι →₀ ℕ) (h : κ) :
    Finsupp.weight (blockWeight κ ι) ν h = ∑ i, ν (h, i) := by
  have : Fintype κ := Fintype.ofFinite κ
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (g := fun h' ↦ if h' = h then ∑ i, ν (h', i) else 0)
    (fun h' _ ↦ ?_), Finset.sum_ite_eq' Finset.univ h]
  · simp
  · by_cases hh : h' = h
    · subst hh
      simp [blockWeight]
    · simp [blockWeight, hh]

theorem isMultiHomogeneous_iff {d : κ → ℕ} {P : MvPolynomial (κ × ι) R} :
    IsMultiHomogeneous d P ↔ IsWeightedHomogeneous (blockWeight κ ι) P d := by
  constructor
  · intro hP ν hν
    funext h
    rw [weight_blockWeight]
    exact hP hν h
  · intro hP ν hν h
    rw [← weight_blockWeight ν h, hP hν]

end Weight

section Aeval

variable {σ M : Type*} [AddCommMonoid M] {w : σ → M}

theorem IsWeightedHomogeneous.finset_prod {α : Type*} {s : Finset α}
    {f : α → MvPolynomial σ R} {m : α → M}
    (h : ∀ a ∈ s, IsWeightedHomogeneous w (f a) (m a)) :
    IsWeightedHomogeneous w (∏ a ∈ s, f a) (∑ a ∈ s, m a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isWeightedHomogeneous_one (R := R) (σ := σ) w
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).mul
        (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

theorem IsWeightedHomogeneous.finset_sum {α : Type*} {s : Finset α}
    {f : α → MvPolynomial σ R} {m : M}
    (h : ∀ a ∈ s, IsWeightedHomogeneous w (f a) m) :
    IsWeightedHomogeneous w (∑ a ∈ s, f a) m := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isWeightedHomogeneous_zero (R := R) (σ := σ) w m
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

theorem IsWeightedHomogeneous.aeval {τ : Type*} {w' : τ → M} {g : σ → MvPolynomial τ R}
    (hg : ∀ s, IsWeightedHomogeneous w' (g s) (w s)) {P : MvPolynomial σ R} {m : M}
    (hP : IsWeightedHomogeneous w P m) :
    IsWeightedHomogeneous w' (MvPolynomial.aeval g P) m := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine IsWeightedHomogeneous.finset_sum fun ν hν ↦ ?_
  rw [aeval_monomial]
  have hprod : IsWeightedHomogeneous w' (ν.prod fun s k ↦ g s ^ k) m := by
    rw [Finsupp.prod]
    have := IsWeightedHomogeneous.finset_prod (w := w') (s := ν.support)
      (f := fun s ↦ g s ^ ν s) (m := fun s ↦ ν s • w s)
      (fun s _ ↦ (hg s).pow (ν s))
    have hw : ∑ a ∈ ν.support, ν a • w a = Finsupp.weight w ν := by
      rw [Finsupp.weight_apply, Finsupp.sum]
    rwa [hw, hP (mem_support_iff.mp hν)] at this
  simpa using hprod.C_mul _

end Aeval

section BlockSubst

noncomputable def blockSubst (A : Matrix ι ι R) :
    MvPolynomial (κ × ι) R →ₐ[R] MvPolynomial (κ × ι) R :=
  aeval fun p : κ × ι ↦ ∑ i, C (A p.2 i) * X (p.1, i)

@[simp]
theorem blockSubst_X (A : Matrix ι ι R) (h : κ) (j : ι) :
    blockSubst A (X (h, j)) = ∑ i, C (A j i) * X ((h, i) : κ × ι) := by
  simp [blockSubst]

theorem blockSubst_comp (A B : Matrix ι ι R) (P : MvPolynomial (κ × ι) R) :
    blockSubst A (blockSubst B P) = blockSubst (B * A) P := by
  have : (blockSubst A).comp (blockSubst B)
      = (blockSubst (B * A) : MvPolynomial (κ × ι) R →ₐ[R] MvPolynomial (κ × ι) R) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, j⟩ := p
    rw [AlgHom.comp_apply, blockSubst_X, map_sum, blockSubst_X (B * A) h j]
    calc ∑ i, blockSubst A (C (B j i) * X ((h, i) : κ × ι))
        = ∑ i, ∑ l, C (B j i * A i l) * X ((h, l) : κ × ι) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, MvPolynomial.algHom_C, blockSubst_X, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by
            simp only [MvPolynomial.algebraMap_eq, map_mul]; ring
      _ = ∑ l, ∑ i, C (B j i * A i l) * X ((h, l) : κ × ι) := Finset.sum_comm
      _ = ∑ l, C ((B * A) j l) * X ((h, l) : κ × ι) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Matrix.mul_apply, ← Finset.sum_mul, ← map_sum]
  exact congrArg (fun f ↦ f P) this

variable [DecidableEq ι]

theorem blockSubst_one (P : MvPolynomial (κ × ι) R) :
    blockSubst (1 : Matrix ι ι R) P = P := by
  have : (blockSubst (1 : Matrix ι ι R)
      : MvPolynomial (κ × ι) R →ₐ[R] MvPolynomial (κ × ι) R) = AlgHom.id R _ := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, j⟩ := p
    rw [blockSubst_X, AlgHom.id_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Ne.symm hij]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  exact congrArg (fun f ↦ f P) this

theorem blockSubst_blockSubst {A M : Matrix ι ι R} (hMA : M * A = 1)
    (P : MvPolynomial (κ × ι) R) : blockSubst A (blockSubst M P) = P := by
  rw [blockSubst_comp, hMA, blockSubst_one]

theorem blockSubst_coeff_mem_of_row {C : Matrix ι ι R} {i₀ i : ι}
    (hC : ∀ j, C i₀ j = (1 : Matrix ι ι R) i j) {U : Set (κ → ℕ)} (hU : IsUpperSet U)
    {Q : MvPolynomial (κ × ι) R} (hQ : ∀ J, Q.coeff J ≠ 0 → (fun h ↦ J (h, i₀)) ∈ U)
    (J : κ × ι →₀ ℕ) (hJ : (blockSubst C Q).coeff J ≠ 0) : (fun h ↦ J (h, i)) ∈ U := by
  classical
  set 𝔞 : ι → Ideal (MvPolynomial (κ × ι) R) := fun k ↦
    Ideal.span ((fun s ↦ monomial s (1 : R)) '' {J : κ × ι →₀ ℕ | (fun h ↦ J (h, k)) ∈ U})
    with h𝔞
  have hmem : ∀ k (P : MvPolynomial (κ × ι) R),
      P ∈ 𝔞 k ↔ ∀ J, P.coeff J ≠ 0 → (fun h ↦ J (h, k)) ∈ U := by
    intro k P
    rw [h𝔞, mem_ideal_span_monomial_image]
    refine ⟨fun hP J hJ ↦ ?_, fun hP J hJ ↦ ⟨J, hP J (mem_support_iff.1 hJ), le_rfl⟩⟩
    obtain ⟨s, hs, hsJ⟩ := hP J (mem_support_iff.2 hJ)
    exact hU (fun h ↦ hsJ (h, k)) hs

  set g : κ × ι → κ × ι := fun p ↦ (p.1, Equiv.swap i₀ i p.2) with hg
  have hginj : Function.Injective g := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [hg, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    rw [h.1, h.2]
  have hgen : ∀ J : κ × ι →₀ ℕ, (fun h ↦ J (h, i₀)) ∈ U →
      blockSubst C (monomial J 1) ∈ 𝔞 i := by
    intro J hJU
    set J₁ := J.filter fun p ↦ p.2 = i₀ with hJ₁
    set J₂ := J.filter fun p ↦ ¬p.2 = i₀ with hJ₂
    have hsplit : monomial J (1 : R) = monomial J₁ 1 * monomial J₂ 1 := by
      rw [monomial_mul_monomial, one_mul, hJ₁, hJ₂, Finsupp.filter_add_filter_not]
    have h₁ : blockSubst C (monomial J₁ (1 : R)) = monomial (J₁.mapDomain g) 1 := by
      rw [blockSubst, aeval_monomial, map_one, one_mul, monomial_eq, C_1, one_mul,
        Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      refine Finsupp.prod_congr fun p hp ↦ ?_
      have hp2 : p.2 = i₀ := by
        by_contra hne
        exact (Finsupp.mem_support_iff.1 hp) (Finsupp.filter_apply_neg _ _ hne)
      congr 1
      simp only [hC, hp2, Matrix.one_apply, hg, Equiv.swap_apply_left]
      simp
    rw [hsplit, map_mul]
    refine Ideal.mul_mem_right _ _ ?_
    rw [h₁, hmem]
    intro N hN
    rw [coeff_monomial] at hN
    split_ifs at hN with hNe
    · subst hNe
      have : ∀ h : κ, (J₁.mapDomain g) (h, i) = J (h, i₀) := by
        intro h
        have e : ((h, i) : κ × ι) = g (h, i₀) := by simp [hg]
        rw [e, Finsupp.mapDomain_apply_of_injective hginj, hJ₁,
          Finsupp.filter_apply_pos (p := fun p : κ × ι ↦ p.2 = i₀) _ rfl]
      simpa only [this] using hJU
    · exact absurd rfl hN
  have hQa : Q ∈ 𝔞 i₀ := (hmem i₀ Q).2 hQ
  have hle : 𝔞 i₀ ≤ (𝔞 i).comap (blockSubst C : MvPolynomial (κ × ι) R →ₐ[R] _) := by
    rw [h𝔞, Ideal.span_le]
    rintro _ ⟨J, hJ, rfl⟩
    exact hgen J hJ
  exact (hmem i _).1 (hle hQa) J hJ

omit [DecidableEq ι] in
variable [Finite κ] [DecidableEq κ] in
omit [DecidableEq κ] in
theorem IsMultiHomogeneous.blockSubst {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) (A : Matrix ι ι R) :
    IsMultiHomogeneous d (MvPolynomial.blockSubst A P) := by
  classical
  rw [isMultiHomogeneous_iff] at hP ⊢
  refine IsWeightedHomogeneous.aeval (fun p ↦ ?_) hP
  obtain ⟨h, j⟩ := p
  refine IsWeightedHomogeneous.finset_sum fun i _ ↦ ?_
  have hX : IsWeightedHomogeneous (blockWeight κ ι)
      (X ((h, i) : κ × ι) : MvPolynomial (κ × ι) R) (blockWeight κ ι (h, i)) :=
    isWeightedHomogeneous_X R (blockWeight κ ι) (h, i)
  simpa [blockWeight] using hX.C_mul (A j i)

end BlockSubst

section ChainRule

theorem pderiv_blockSubst (A : Matrix ι ι R) (h₀ : κ) (k : ι) (Q : MvPolynomial (κ × ι) R) :
    pderiv ((h₀, k) : κ × ι) (blockSubst A Q)
      = ∑ j, A j k • blockSubst A (pderiv ((h₀, j) : κ × ι) Q) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
      simp only [map_add, hp, hq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_add]
  | mul_X p s hp =>
      obtain ⟨h₁, j₁⟩ := s
      have hbX : blockSubst A (X ((h₁, j₁) : κ × ι)) = ∑ i, C (A j₁ i) * X ((h₁, i) : κ × ι) :=
        blockSubst_X A h₁ j₁
      have hd : pderiv ((h₀, k) : κ × ι) (∑ i, C (A j₁ i) * X ((h₁, i) : κ × ι))
          = if h₁ = h₀ then C (A j₁ k) else 0 := by
        rw [map_sum]
        by_cases hh : h₁ = h₀
        · subst hh
          rw [Finset.sum_eq_single k]
          · simp
          · intro i _ hik
            rw [pderiv_C_mul, pderiv_X_of_ne (by simp [hik]), mul_zero]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        · rw [ite_eq_right hh, Finset.sum_eq_zero]
          intro i _
          rw [pderiv_C_mul, pderiv_X_of_ne (by simp [hh]), mul_zero]
      rw [map_mul, pderiv_mul, hp, hbX, hd]
      have hrhs : ∀ j : ι,
          A j k • blockSubst A (pderiv ((h₀, j) : κ × ι) (p * X ((h₁, j₁) : κ × ι)))
          = A j k • (blockSubst A (pderiv ((h₀, j) : κ × ι) p)
              * ∑ i, C (A j₁ i) * X ((h₁, i) : κ × ι))
            + A j k • (blockSubst A p * (if (h₁, j₁) = ((h₀, j) : κ × ι) then 1 else 0)) := by
        intro j
        rw [pderiv_mul, map_add, map_mul, map_mul, hbX, smul_add]
        congr 2
        classical
        rw [pderiv_X]
        by_cases hij : (h₁, j₁) = ((h₀, j) : κ × ι) <;> simp [hij]
      rw [Finset.sum_congr rfl fun j _ ↦ hrhs j, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ smul_mul_assoc _ _ _
      · by_cases hh : h₁ = h₀
        · subst hh
          rw [Finset.sum_eq_single j₁]
          · simp [MvPolynomial.smul_eq_C_mul, mul_comm]
          · intro j _ hj
            simp [Ne.symm hj]
          · intro hj; exact absurd (Finset.mem_univ j₁) hj
        · rw [ite_eq_right hh, mul_zero, Finset.sum_eq_zero]
          intro j _
          simp [hh]

end ChainRule

section Vanishing

variable [DecidableEq κ]

theorem sum_single_block (h₀ : κ) (j : ι) (h : κ) :
    ∑ i, (Finsupp.single ((h₀, j) : κ × ι) 1) (h, i) = if h = h₀ then 1 else 0 := by
  by_cases hh : h = h₀
  · subst hh
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Ne.symm hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [ite_eq_right hh, Finset.sum_eq_zero]
    intro i _
    have hne : ((h₀, j) : κ × ι) ≠ (h, i) := fun hc ↦ hh (congrArg Prod.fst hc).symm
    simp [hne]

variable {K : Type*} [Field K] [CharZero K] [DecidableEq ι] [Fintype κ]

omit [DecidableEq κ] in

theorem coeff_blockSubst_hasseDeriv_eq_zero {A M : Matrix ι ι K} (hAM : A * M = 1) :
    ∀ (N : ℕ) (I : κ × ι →₀ ℕ), ∑ t, I t = N →
      ∀ (Q : MvPolynomial (κ × ι) K) (J : κ × ι →₀ ℕ),
        (∀ I' : κ × ι →₀ ℕ, (∀ h, ∑ i, I' (h, i) = ∑ i, I (h, i)) → Q.coeff (J + I') = 0) →
        (blockSubst M (hasseDeriv I (blockSubst A Q))).coeff J = 0 := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro I hIN Q J hQ
    rcases eq_or_ne I 0 with rfl | hI0
    · rw [hasseDeriv_zero_apply, blockSubst_blockSubst hAM]
      simpa using hQ 0 (fun h ↦ rfl)
    · obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hI0
      obtain ⟨h₀, k⟩ := s
      set I'' : κ × ι →₀ ℕ := I - Finsupp.single ((h₀, k) : κ × ι) 1 with hI''def
      have hIs : 1 ≤ I (h₀, k) := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hs)
      have hIeq : I'' + Finsupp.single ((h₀, k) : κ × ι) 1 = I := by
        ext t
        rcases eq_or_ne t ((h₀, k) : κ × ι) with rfl | ht
        · simp only [hI''def, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp [hI''def, Ne.symm ht]
      have hblk : ∀ h : κ, ∑ i, I (h, i) = ∑ i, I'' (h, i) + (if h = h₀ then 1 else 0) := by
        intro h
        rw [← hIeq]
        simp only [Finsupp.add_apply]
        rw [Finset.sum_add_distrib, sum_single_block]
      have hsingle : ∑ t : κ × ι, (Finsupp.single ((h₀, k) : κ × ι) 1) t = 1 := by
        rw [Finset.sum_eq_single ((h₀, k) : κ × ι)]
        · simp
        · intro t _ ht
          simp [Ne.symm ht]
        · intro ht; exact absurd (Finset.mem_univ ((h₀, k) : κ × ι)) ht
      have hdeg : ∑ t, I'' t < N := by
        have hsum := congrArg (fun f : κ × ι →₀ ℕ ↦ ∑ t, f t) hIeq
        simp only [Finsupp.add_apply, Finset.sum_add_distrib, hsingle] at hsum
        omega
      set c : ℕ := I''.prod fun j k' ↦ (k' + (Finsupp.single ((h₀, k) : κ × ι) 1) j).choose k'
        with hcdef
      have hc : 0 < c := by
        rw [hcdef, Finsupp.prod]
        exact Finset.prod_pos fun j _ ↦ Nat.choose_pos (Nat.le_add_right _ _)
      have hcomp : hasseDeriv I'' (hasseDeriv (Finsupp.single ((h₀, k) : κ × ι) 1)
          (blockSubst A Q)) = (c : ℕ) • hasseDeriv I (blockSubst A Q) := by
        rw [hasseDeriv_comp, hIeq]
      have hzero : (blockSubst M (hasseDeriv I'' (hasseDeriv (Finsupp.single
          ((h₀, k) : κ × ι) 1) (blockSubst A Q)))).coeff J = 0 := by
        rw [hasseDeriv_single_one, pderiv_blockSubst]
        rw [map_sum, map_sum, coeff_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [map_smul, map_smul, coeff_smul, smul_eq_mul]
        have hzz := ih (∑ t, I'' t) hdeg I'' rfl (pderiv ((h₀, j) : κ × ι) Q) J ?_
        · rw [hzz, mul_zero]
        · intro I''' hI'''
          rw [← hasseDeriv_single_one, hasseDeriv_coeff]
          have : Q.coeff (J + I''' + Finsupp.single ((h₀, j) : κ × ι) 1) = 0 := by
            rw [add_assoc]
            refine hQ _ fun h ↦ ?_
            simp only [Finsupp.add_apply]
            rw [Finset.sum_add_distrib, sum_single_block, hI''' h, hblk h]
          rw [this, mul_zero]
      rw [hcomp, map_nsmul, coeff_smul, nsmul_eq_mul] at hzero
      have hcK : (c : K) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
      exact (mul_eq_zero.mp hzero).resolve_left hcK

end Vanishing

section Monomials

theorem IsMultiHomogeneous.coeff_hasseDeriv {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) {I ν : κ × ι →₀ ℕ} (hν : (hasseDeriv I P).coeff ν ≠ 0) (h : κ) :
    ∑ i, ν (h, i) + ∑ i, I (h, i) = d h := by
  rw [hasseDeriv_coeff] at hν
  have hc : P.coeff (ν + I) ≠ 0 := fun hc ↦ hν (by rw [hc, mul_zero])
  rw [← hP hc h, ← Finset.sum_add_distrib]
  rfl

theorem IsMultiHomogeneous.hasseDeriv {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) (I : κ × ι →₀ ℕ) :
    IsMultiHomogeneous (fun h ↦ d h - ∑ i, I (h, i)) (hasseDeriv I P) := by
  intro ν hν h
  have h1 := hP.coeff_hasseDeriv hν h
  change ∑ i, ν (h, i) = d h - ∑ i, I (h, i)
  omega

section TotalDegree

variable [Fintype κ]

theorem IsMultiHomogeneous.sum_eq {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) {ν : κ × ι →₀ ℕ} (hν : P.coeff ν ≠ 0) :
    ∑ t, ν t = ∑ h, d h := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun h _ ↦ hP hν h

end TotalDegree

variable [DecidableEq ι] [Fintype κ] [DecidableEq κ]

noncomputable def blockSplit : (κ × ι →₀ ℕ) ≃ (κ → ι →₀ ℕ) :=
  Finsupp.equivFunOnFinite.trans <| (Equiv.curry κ ι ℕ).trans <|
    Equiv.piCongrRight fun _ ↦ Finsupp.equivFunOnFinite.symm

omit [DecidableEq ι] [DecidableEq κ] in
@[simp]
theorem blockSplit_apply (ν : κ × ι →₀ ℕ) (h : κ) (i : ι) : blockSplit ν h i = ν (h, i) := rfl

noncomputable def multiMons (d : κ → ℕ) : Finset (κ × ι →₀ ℕ) :=
  (Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)).map
    (blockSplit (κ := κ) (ι := ι)).symm.toEmbedding

@[simp]
theorem mem_multiMons {d : κ → ℕ} {ν : κ × ι →₀ ℕ} :
    ν ∈ multiMons d ↔ ∀ h, ∑ i, ν (h, i) = d h := by
  rw [multiMons, Finset.mem_map_equiv]
  simp only [Fintype.mem_piFinset, Finset.mem_finsuppAntidiag, Equiv.symm_symm]
  have hsum : ∀ (μ : κ × ι →₀ ℕ) (h : κ),
      (Finset.univ : Finset ι).sum ⇑(blockSplit μ h) = ∑ i, μ (h, i) :=
    fun μ h ↦ Finset.sum_congr rfl fun i _ ↦ blockSplit_apply μ h i
  constructor
  · intro hν h
    rw [← hsum ν h]
    exact (hν h).1
  · intro hν h
    exact ⟨by rw [hsum ν h]; exact hν h, Finset.subset_univ _⟩

theorem card_multiMons (d : κ → ℕ) :
    #(multiMons (ι := ι) d)
      = #(Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)) :=
  Finset.card_map _

theorem mem_multiMons_iff_blockSplit_mem {d : κ → ℕ} {ν : κ × ι →₀ ℕ} :
    ν ∈ multiMons d ↔ blockSplit ν
      ∈ Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h) := by
  rw [multiMons, Finset.mem_map_equiv, Equiv.symm_symm]

theorem le_of_mem_multiMons {d : κ → ℕ} {ν : κ × ι →₀ ℕ} (hν : ν ∈ multiMons d) (t : κ × ι) :
    ν t ≤ d t.1 := by
  obtain ⟨h, i⟩ := t
  rw [← mem_multiMons.mp hν h]
  exact Finset.single_le_sum (f := fun i ↦ ν (h, i)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

theorem multiMons_nonempty [Nonempty ι] (d : κ → ℕ) : (multiMons (ι := ι) d).Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨blockSplit.symm fun h ↦ Finsupp.single i₀ (d h), mem_multiMons.mpr fun h ↦ ?_⟩
  have hval : ∀ i, (blockSplit.symm fun h ↦ Finsupp.single i₀ (d h) : κ × ι →₀ ℕ) (h, i)
      = Finsupp.single i₀ (d h) i := by
    intro i
    rw [← blockSplit_apply, Equiv.apply_symm_apply]
  rw [Finset.sum_congr rfl fun i _ ↦ hval i, Finset.sum_eq_single i₀]
  · exact Finsupp.single_eq_same
  · exact fun i _ hi ↦ Finsupp.single_eq_of_ne hi
  · exact fun hi ↦ absurd (Finset.mem_univ i₀) hi

theorem card_multiMons_le (d : κ → ℕ) :
    #(multiMons (ι := ι) d) ≤ ∏ _t : κ × ι, (d _t.1 + 1) := by
  classical
  have hcard : ∏ t : κ × ι, (d t.1 + 1)
      = #(Fintype.piFinset fun t : κ × ι ↦ Finset.range (d t.1 + 1)) := by
    rw [Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun t _ ↦ (Finset.card_range _).symm
  rw [hcard]
  refine Finset.card_le_card_of_injOn (fun ν ↦ (⇑ν : κ × ι → ℕ)) (fun ν hν ↦ ?_)
    (fun a _ b _ hab ↦ DFunLike.coe_injective hab)
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  exact fun t ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (le_of_mem_multiMons (Finset.mem_coe.mp hν) t))

end Monomials

section OfMulti

variable {K : Type*} [Field K] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

noncomputable def ofMulti (d : κ → ℕ) :
    ((multiMons (ι := ι) d) → K) →ₗ[K] MvPolynomial (κ × ι) K :=
  ∑ ν : (multiMons (ι := ι) d), (monomial (ν : κ × ι →₀ ℕ)).comp (LinearMap.proj ν)

theorem ofMulti_apply (x : (multiMons (ι := ι) d) → K) :
    ofMulti d x = ∑ ν : (multiMons (ι := ι) d), monomial (ν : κ × ι →₀ ℕ) (x ν) := by
  simp [ofMulti, LinearMap.sum_apply]

@[simp]
theorem coeff_ofMulti (x : (multiMons (ι := ι) d) → K) (ν : (multiMons (ι := ι) d)) :
    (ofMulti d x).coeff (ν : κ × ι →₀ ℕ) = x ν := by
  rw [ofMulti_apply, MvPolynomial.coeff_sum, Finset.sum_eq_single ν ?_ (by simp)]
  · simp [coeff_monomial]
  · intro μ _ hμ
    rw [coeff_monomial]
    exact ite_eq_right fun h ↦ absurd (Subtype.ext h) hμ

theorem coeff_ofMulti_of_notMem (x : (multiMons (ι := ι) d) → K) {ν : κ × ι →₀ ℕ}
    (hν : ν ∉ multiMons (ι := ι) d) : (ofMulti d x).coeff ν = 0 := by
  rw [ofMulti_apply, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  have hne : (μ : κ × ι →₀ ℕ) ≠ ν := fun h ↦ hν (h ▸ μ.2)
  simp [coeff_monomial, hne]

theorem isMultiHomogeneous_ofMulti (x : (multiMons (ι := ι) d) → K) :
    IsMultiHomogeneous d (ofMulti d x) := by
  intro ν hν h
  by_contra hc
  exact hν (coeff_ofMulti_of_notMem x (fun hm ↦ hc (mem_multiMons.mp hm h)))

theorem coeff_blockSubst_ofMulti (M : Matrix ι ι K) (x : (multiMons (ι := ι) d) → K)
    (N : κ × ι →₀ ℕ) :
    (blockSubst M (ofMulti d x)).coeff N
      = ∑ ν : (multiMons (ι := ι) d),
          x ν * (blockSubst M (monomial (ν : κ × ι →₀ ℕ) (1 : K))).coeff N := by
  rw [ofMulti_apply, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [show (monomial (ν : κ × ι →₀ ℕ) (x ν) : MvPolynomial (κ × ι) K)
      = C (x ν) * monomial (ν : κ × ι →₀ ℕ) 1 by rw [C_mul_monomial, mul_one],
    map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, coeff_C_mul]

theorem ofMulti_eq_zero_iff (x : (multiMons (ι := ι) d) → K) :
    ofMulti d x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext ν
    rw [← coeff_ofMulti x ν, h]
    simp
  · rintro rfl
    simp

end OfMulti

end MvPolynomial

end

end SubspaceVendoredSource113

/- Upstream proof source: DiophantineApproximation.FormIndex; private names suffixed STV114. -/
section SubspaceVendoredSource114

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal

namespace MvPolynomial

theorem prod_X_pow_eq_monomial_finset_sum {σ α R : Type*} [CommSemiring R] (s : Finset α)
    (f : α → σ) (j : α → ℕ) :
    ∏ a ∈ s, (X (f a) : MvPolynomial σ R) ^ j a
      = monomial (∑ a ∈ s, Finsupp.single (f a) (j a)) 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq_monomial,
        monomial_mul_monomial, one_mul]

def orderIdeal (R : Type*) [CommRing R] {σ : Type*} (w : σ → ℝ≥0∞) (c : ℝ≥0∞) :
    Ideal (MvPolynomial σ R) where
  carrier := {Q | c ≤ weightedOrder w Q}
  add_mem' := fun {P Q} hP hQ ↦
    le_trans (le_min (hP : c ≤ weightedOrder w P) (hQ : c ≤ weightedOrder w Q))
      (le_weightedOrder_add w P Q)
  zero_mem' := by simp
  smul_mem' := fun a {Q} hQ ↦ by
    have h1 : c ≤ weightedOrder w (a * Q) :=
      le_trans (hQ : c ≤ weightedOrder w Q) (le_trans le_add_self (add_le_weightedOrder_mul w a Q))
    simpa [smul_eq_mul] using h1

@[simp]
theorem mem_orderIdeal {R : Type*} [CommRing R] {σ : Type*} {w : σ → ℝ≥0∞} {c : ℝ≥0∞}
    {Q : MvPolynomial σ R} : Q ∈ orderIdeal R w c ↔ c ≤ weightedOrder w Q := Iff.rfl

variable {K : Type*} [Field K] {κ ι : Type*}

section MonExp

variable [Fintype κ]

theorem prod_X_pow_blockDiag (i₀ : κ → ι) (j : κ → ℕ) :
    ∏ h, (X (h, i₀ h) : MvPolynomial (κ × ι) K) ^ j h
      = monomial (∑ h, Finsupp.single ((h, i₀ h) : κ × ι) (j h)) 1 :=
  prod_X_pow_eq_monomial_finset_sum _ _ _

variable [DecidableEq ι]

theorem blockDiag_exp_apply (i₀ : κ → ι) (j : κ → ℕ) (h : κ) (i : ι) :
    (∑ h', Finsupp.single ((h', i₀ h') : κ × ι) (j h')) (h, i) = if i = i₀ h then j h else 0 := by
  classical
  rw [Finset.sum_apply',
    Finset.sum_eq_single_of_mem h (Finset.mem_univ h)
      (fun h' _ hne ↦ by simp [Prod.mk.injEq, hne]),
    Finsupp.single_apply]
  by_cases hi : i = i₀ h
  · subst hi; simp
  · simp [Prod.mk.injEq, hi, Ne.symm hi]

end MonExp

section Weight

variable [Fintype κ] [DecidableEq ι]

def formWeight (i₀ : κ → ι) (d : κ → ℝ) : κ × ι → ℝ≥0∞ :=
  fun p ↦ if p.2 = i₀ p.1 then ENNReal.ofReal (d p.1)⁻¹ else 0

variable [Finite ι]

theorem weight_formWeight {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) (i₀ : κ → ι) (ν : κ × ι →₀ ℕ) :
    Finsupp.weight (formWeight i₀ d) ν
      = ENNReal.ofReal (∑ h, (ν (h, i₀ h) : ℝ) / d h) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    ENNReal.ofReal_sum_of_nonneg fun h _ ↦ div_nonneg (Nat.cast_nonneg _) (hd h)]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem (i₀ h) (Finset.mem_univ _)
      (fun i _ hi ↦ by simp [formWeight, hi])]
  simp only [formWeight, ite_true]
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    div_eq_mul_inv]

theorem weight_blockDiag_exp {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) (i₀ : κ → ι) (j : κ → ℕ) :
    Finsupp.weight (formWeight i₀ d) (∑ h, Finsupp.single ((h, i₀ h) : κ × ι) (j h))
      = ENNReal.ofReal (∑ h, (j h : ℝ) / d h) := by
  rw [weight_formWeight hd]
  refine congrArg _ (Finset.sum_congr rfl fun h _ ↦ ?_)
  rw [blockDiag_exp_apply]
  simp

end Weight

section Ideals

variable [Fintype κ] [DecidableEq ι]

def monIdeal (t : ℝ) (d : κ → ℝ) (i₀ : κ → ι) : Ideal (MvPolynomial (κ × ι) K) :=
  Ideal.span {p | ∃ j : κ → ℕ, t ≤ ∑ h, (j h : ℝ) / d h ∧
    p = ∏ h, (X (h, i₀ h) : MvPolynomial (κ × ι) K) ^ j h}

variable [Finite ι]

theorem mem_monIdeal_iff {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) (i₀ : κ → ι) (t : ℝ)
    (Q : MvPolynomial (κ × ι) K) :
    Q ∈ monIdeal t d i₀ ↔ ENNReal.ofReal t ≤ weightedOrder (formWeight i₀ d) Q := by
  classical
  constructor
  · intro hQ
    refine (Ideal.span_le.mpr ?_ : monIdeal t d i₀ ≤ orderIdeal K (formWeight i₀ d) _) hQ
    rintro p ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, mem_orderIdeal, prod_X_pow_blockDiag,
      weightedOrder_monomial (one_ne_zero), weight_blockDiag_exp hd]
    exact ENNReal.ofReal_le_ofReal hj
  · intro hQ
    rw [Q.as_sum]
    refine Ideal.sum_mem _ fun ν hν ↦ ?_
    have hle : (∑ h, Finsupp.single ((h, i₀ h) : κ × ι) (ν (h, i₀ h))) ≤ ν := by
      intro p
      obtain ⟨h, i⟩ := p
      rw [blockDiag_exp_apply]
      by_cases hi : i = i₀ h
      · subst hi; simp
      · simp [hi]
    have hsplit : monomial ν (Q.coeff ν)
        = monomial (ν - ∑ h, Finsupp.single ((h, i₀ h) : κ × ι) (ν (h, i₀ h))) (Q.coeff ν)
          * ∏ h, (X (h, i₀ h) : MvPolynomial (κ × ι) K) ^ ν (h, i₀ h) := by
      rw [prod_X_pow_blockDiag, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle]
    rw [hsplit]
    refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨fun h ↦ ν (h, i₀ h), ?_, rfl⟩)
    have hw := le_trans hQ (weightedOrder_le_of_coeff_ne_zero
      (w := formWeight i₀ d) (mem_support_iff.mp hν))
    rw [weight_formWeight hd] at hw
    exact (ENNReal.ofReal_le_ofReal_iff
      (Finset.sum_nonneg fun h _ ↦ div_nonneg (Nat.cast_nonneg _) (hd h))).mp hw

end Ideals

section Subst

variable [Fintype ι] [DecidableEq ι]

def blockForm (M : κ → ι → K) (h : κ) : MvPolynomial (κ × ι) K :=
  ∑ i, C (M h i) * X (h, i)

variable (i₀ : κ → ι) (M : κ → ι → K)

def substForm : MvPolynomial (κ × ι) K →ₐ[K] MvPolynomial (κ × ι) K :=
  aeval fun p : κ × ι ↦ if p.2 = i₀ p.1 then blockForm M p.1 else X p

def substFormInv : MvPolynomial (κ × ι) K →ₐ[K] MvPolynomial (κ × ι) K :=
  aeval fun p : κ × ι ↦ if p.2 = i₀ p.1 then
      C (M p.1 (i₀ p.1))⁻¹ *
        (X p - ∑ i ∈ univ.erase (i₀ p.1), C (M p.1 i) * X ((p.1, i) : κ × ι))
    else X p

@[simp]
theorem substForm_X_self (h : κ) : substForm i₀ M (X (h, i₀ h)) = blockForm M h := by
  simp [substForm]

theorem substForm_X_of_ne {h : κ} {i : ι} (hi : i ≠ i₀ h) :
    substForm i₀ M (X (h, i)) = X (h, i) := by
  simp [substForm, hi]

@[simp]
theorem substFormInv_X_self (h : κ) :
    substFormInv i₀ M (X (h, i₀ h))
      = C (M h (i₀ h))⁻¹ *
        (X (h, i₀ h) - ∑ i ∈ univ.erase (i₀ h), C (M h i) * X ((h, i) : κ × ι)) := by
  simp [substFormInv]

theorem substFormInv_X_of_ne {h : κ} {i : ι} (hi : i ≠ i₀ h) :
    substFormInv i₀ M (X (h, i)) = X (h, i) := by
  simp [substFormInv, hi]

variable {i₀ M}

theorem substForm_substFormInv (hM : ∀ h, M h (i₀ h) ≠ 0) (P : MvPolynomial (κ × ι) K) :
    substForm i₀ M (substFormInv i₀ M P) = P := by
  have key : (substForm i₀ M).comp (substFormInv i₀ M)
      = AlgHom.id K (MvPolynomial (κ × ι) K) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    rcases eq_or_ne i (i₀ h) with rfl | hi
    · rw [AlgHom.comp_apply, substFormInv_X_self, map_mul, MvPolynomial.algHom_C, map_sub,
        substForm_X_self, map_sum, AlgHom.id_apply]
      have hrest : ∑ i ∈ univ.erase (i₀ h), substForm i₀ M (C (M h i) * X ((h, i) : κ × ι))
          = ∑ i ∈ univ.erase (i₀ h), C (M h i) * X ((h, i) : κ × ι) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
          substForm_X_of_ne i₀ M (Finset.mem_erase.mp hi).1]
      rw [MvPolynomial.algebraMap_eq, hrest, blockForm,
        ← Finset.sum_erase_add _ _ (Finset.mem_univ (i₀ h)), add_sub_cancel_left,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hM h), map_one, one_mul]
    · rw [AlgHom.comp_apply, substFormInv_X_of_ne i₀ M hi, substForm_X_of_ne i₀ M hi,
        AlgHom.id_apply]
  exact congrArg (fun f ↦ f P) key

theorem substFormInv_substForm (hM : ∀ h, M h (i₀ h) ≠ 0) (P : MvPolynomial (κ × ι) K) :
    substFormInv i₀ M (substForm i₀ M P) = P := by
  have key : (substFormInv i₀ M).comp (substForm i₀ M)
      = AlgHom.id K (MvPolynomial (κ × ι) K) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    rcases eq_or_ne i (i₀ h) with rfl | hi
    · rw [AlgHom.comp_apply, substForm_X_self, blockForm, map_sum, AlgHom.id_apply,
        ← Finset.sum_erase_add _ _ (Finset.mem_univ (i₀ h))]
      have hrest : ∑ i ∈ univ.erase (i₀ h), substFormInv i₀ M (C (M h i) * X ((h, i) : κ × ι))
          = ∑ i ∈ univ.erase (i₀ h), C (M h i) * X ((h, i) : κ × ι) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
          substFormInv_X_of_ne i₀ M (Finset.mem_erase.mp hi).1]
      rw [hrest, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
        substFormInv_X_self, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ (hM h), map_one, one_mul]
      ring
    · rw [AlgHom.comp_apply, substForm_X_of_ne i₀ M hi, substFormInv_X_of_ne i₀ M hi,
        AlgHom.id_apply]
  exact congrArg (fun f ↦ f P) key

theorem substFormInv_injective (hM : ∀ h, M h (i₀ h) ≠ 0) :
    Function.Injective (substFormInv i₀ M) :=
  Function.LeftInverse.injective (substForm_substFormInv hM)

variable [Fintype κ] in

def formIdeal (t : ℝ) (d : κ → ℝ) (M : κ → ι → K) : Ideal (MvPolynomial (κ × ι) K) :=
  Ideal.span {p | ∃ j : κ → ℕ, t ≤ ∑ h, (j h : ℝ) / d h ∧ p = ∏ h, blockForm M h ^ j h}

end Subst

section Index

variable [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [Fintype κ] in
theorem substFormInv_blockForm {i₀ : κ → ι} {M : κ → ι → K} (hM : ∀ h, M h (i₀ h) ≠ 0) (h : κ) :
    substFormInv i₀ M (blockForm M h) = X (h, i₀ h) := by
  have := substFormInv_substForm hM (X ((h, i₀ h) : κ × ι))
  rwa [substForm_X_self] at this

theorem mem_formIdeal_iff {i₀ : κ → ι} {M : κ → ι → K} (hM : ∀ h, M h (i₀ h) ≠ 0) (t : ℝ)
    (d : κ → ℝ) (P : MvPolynomial (κ × ι) K) :
    P ∈ formIdeal t d M ↔ substFormInv i₀ M P ∈ monIdeal t d i₀ := by
  have hfwd : formIdeal t d M ≤ Ideal.comap (substFormInv i₀ M).toRingHom (monIdeal t d i₀) := by
    refine Ideal.span_le.mpr ?_
    rintro p ⟨j, hj, rfl⟩
    refine Ideal.mem_comap.mpr (Ideal.subset_span ⟨j, hj, ?_⟩)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_prod]
    exact Finset.prod_congr rfl fun h _ ↦ by rw [map_pow, substFormInv_blockForm hM]
  have hbwd : monIdeal t d i₀ ≤ Ideal.comap (substForm i₀ M).toRingHom (formIdeal t d M) := by
    refine Ideal.span_le.mpr ?_
    rintro p ⟨j, hj, rfl⟩
    refine Ideal.mem_comap.mpr (Ideal.subset_span ⟨j, hj, ?_⟩)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_prod]
    exact Finset.prod_congr rfl fun h _ ↦ by rw [map_pow, substForm_X_self]
  refine ⟨fun hP ↦ hfwd hP, fun hP ↦ ?_⟩
  have := hbwd hP
  rwa [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    substForm_substFormInv hM] at this

def formIndex (d : κ → ℝ) (M : κ → ι → K) (P : MvPolynomial (κ × ι) K) : ℝ≥0∞ :=
  ⨆ t : ℝ, ⨆ _ : P ∈ formIdeal t d M, ENNReal.ofReal t

theorem formIndex_eq_weightedOrder {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) {i₀ : κ → ι} {M : κ → ι → K}
    (hM : ∀ h, M h (i₀ h) ≠ 0) (P : MvPolynomial (κ × ι) K) :
    formIndex d M P = weightedOrder (formWeight i₀ d) (substFormInv i₀ M P) := by
  have hmem : ∀ t : ℝ, P ∈ formIdeal t d M ↔
      ENNReal.ofReal t ≤ weightedOrder (formWeight i₀ d) (substFormInv i₀ M P) := fun t ↦ by
    rw [mem_formIdeal_iff hM, mem_monIdeal_iff hd]
  refine le_antisymm (iSup_le fun t ↦ iSup_le fun ht ↦ (hmem t).mp ht) (le_of_forall_lt ?_)
  intro c hc
  obtain ⟨c', hcc', hc'ω⟩ := exists_between hc
  have hc'top : c' ≠ ⊤ := ne_top_of_lt hc'ω
  have hc'eq : ENNReal.ofReal c'.toReal = c' := ENNReal.ofReal_toReal hc'top
  refine lt_of_lt_of_le hcc' ?_
  rw [← hc'eq]
  exact le_iSup_of_le c'.toReal
    (le_iSup_of_le ((hmem c'.toReal).mpr (by rw [hc'eq]; exact hc'ω.le)) le_rfl)

end Index

section MultiHom

variable [Fintype ι] [DecidableEq ι] [Finite κ] [DecidableEq κ]

omit [DecidableEq ι] in
theorem isMultiHomogeneous_aeval {d : κ → ℕ} {g : κ × ι → MvPolynomial (κ × ι) K}
    (hg : ∀ p, IsWeightedHomogeneous (blockWeight κ ι) (g p) (blockWeight κ ι p))
    {P : MvPolynomial (κ × ι) K} (hP : IsMultiHomogeneous d P) :
    IsMultiHomogeneous d (aeval g P) := by
  rw [isMultiHomogeneous_iff] at hP ⊢
  exact IsWeightedHomogeneous.aeval hg hP

omit [DecidableEq κ] in

theorem IsMultiHomogeneous.substFormInv {d : κ → ℕ} {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) (i₀ : κ → ι) (M : κ → ι → K) :
    IsMultiHomogeneous d (MvPolynomial.substFormInv i₀ M P) := by
  classical
  refine isMultiHomogeneous_aeval (fun p ↦ ?_) hP
  obtain ⟨h, i⟩ := p
  by_cases hi : i = i₀ h
  · have hsum : IsWeightedHomogeneous (blockWeight κ ι)
        (∑ i' ∈ univ.erase (i₀ h), C (M h i') * X ((h, i') : κ × ι))
        (blockWeight κ ι ((h, i) : κ × ι)) := by
      refine IsWeightedHomogeneous.sum _ _ _ fun i' _ ↦ ?_
      have hX := isWeightedHomogeneous_X K (blockWeight κ ι) ((h, i') : κ × ι)
      simpa [blockWeight] using hX.C_mul (M h i')
    have hX := isWeightedHomogeneous_X K (blockWeight κ ι) ((h, i) : κ × ι)
    have hsub := (hX.sub hsum).C_mul (M h (i₀ h))⁻¹
    simpa [hi] using hsub
  · simpa [hi] using isWeightedHomogeneous_X K (blockWeight κ ι) ((h, i) : κ × ι)

end MultiHom

section Valuation

variable [Fintype ι] [DecidableEq ι] [Fintype κ] {d : κ → ℝ} {M : κ → ι → K}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem exists_forall_apply_ne_zero (hM : ∀ h, M h ≠ 0) : ∃ i₀ : κ → ι, ∀ h, M h (i₀ h) ≠ 0 := by
  have hex : ∀ h, ∃ i, M h i ≠ 0 := fun h ↦ Function.ne_iff.mp (hM h)
  choose i₀ hi₀ using hex
  exact ⟨i₀, hi₀⟩

omit [Fintype ι] [Fintype κ] in
theorem formWeight_ne_top (i₀ : κ → ι) (dd : κ → ℝ) (p : κ × ι) : formWeight i₀ dd p ≠ ⊤ := by
  simp only [formWeight]
  split <;> simp

omit [DecidableEq ι] in
@[simp]
theorem formIndex_zero :
    formIndex d M (0 : MvPolynomial (κ × ι) K) = ⊤ := by
  refine eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ ?_)
  have hctop : c ≠ ⊤ := hc.ne
  refine lt_of_lt_of_le (ENNReal.lt_add_right hctop one_ne_zero) ?_
  refine le_iSup_of_le (c + 1).toReal (le_iSup_of_le (Submodule.zero_mem _) ?_)
  exact le_of_eq (ENNReal.ofReal_toReal (by simp [hctop])).symm

omit [DecidableEq ι] in

theorem formIndex_smul {a : κ → K} (ha : ∀ h, a h ≠ 0) (P : MvPolynomial (κ × ι) K) :
    formIndex d (fun h i ↦ a h * M h i) P = formIndex d M P := by
  have hform : ∀ h, blockForm (fun h i ↦ a h * M h i) h = C (a h) * blockForm M h := by
    intro h
    rw [blockForm, blockForm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, mul_assoc]
  have hexp : ∀ j : κ → ℕ, ∏ h, blockForm (fun h i ↦ a h * M h i) h ^ j h
      = C (∏ h, a h ^ j h) * ∏ h, blockForm M h ^ j h := by
    intro j
    rw [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun h _ ↦ by rw [hform, mul_pow, map_pow]
  have hideal : ∀ t : ℝ, formIdeal t d (fun h i ↦ a h * M h i) = formIdeal t d M := by
    intro t
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro p ⟨j, hj, rfl⟩
      rw [SetLike.mem_coe, hexp j]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, hj, rfl⟩)
    · rintro p ⟨j, hj, rfl⟩
      have hane : (∏ h, a h ^ j h) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun h _ ↦ pow_ne_zero _ (ha h)
      have hback : ∏ h, blockForm M h ^ j h
          = C (∏ h, a h ^ j h)⁻¹ * ∏ h, blockForm (fun h i ↦ a h * M h i) h ^ j h := by
        rw [hexp j, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hane, map_one, one_mul]
      rw [SetLike.mem_coe, hback]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, hj, rfl⟩)
  simp only [formIndex, hideal]

end Valuation

end MvPolynomial

end

end

end SubspaceVendoredSource114

/- Upstream proof source: DiophantineApproximation.PolynomialGrid; private names suffixed STV115. -/
section SubspaceVendoredSource115

@[expose] public section

open Finset

noncomputable section

namespace Polynomial

theorem exists_eval_hasseDeriv_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {F : R[X]} (hF : F ≠ 0) {e B : ℕ} (hB : 0 < B) (hdeg : F.natDegree ≤ e) :
    ∃ z : ℤ, z.natAbs ≤ B ∧ ∃ i : ℕ, B * i ≤ e ∧ (hasseDeriv i F).eval (z : R) ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hMB : B * (e / B) ≤ e := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self e B
  have hdvd : ∀ z : ℤ, z.natAbs ≤ B → (X - C ((z : R))) ^ (e / B + 1) ∣ F := by
    intro z hz
    have h0 : (X : R[X]) ^ (e / B + 1) ∣ taylor (z : R) F := by
      rw [X_pow_dvd_iff]
      intro d hd
      rw [taylor_coeff]
      exact hcon z hz d (le_trans (Nat.mul_le_mul_left B (by omega)) hMB)
    obtain ⟨q, hq⟩ := h0
    refine ⟨taylor (-(z : R)) q, ?_⟩
    have hinv : taylor (-(z : R)) (taylor (z : R) F) = F := by
      rw [taylor_taylor, neg_add_cancel, taylor_zero]
    calc F = taylor (-(z : R)) (taylor (z : R) F) := hinv.symm
      _ = taylorAlgHom (-(z : R)) ((X : R[X]) ^ (e / B + 1) * q) := by rw [hq]; rfl
      _ = (X - C (z : R)) ^ (e / B + 1) * taylor (-(z : R)) q := by
          rw [map_mul, map_pow]
          have hx : (taylorAlgHom (-(z : R))) X = X - C (z : R) := by
            rw [show (taylorAlgHom (-(z : R))) X = taylor (-(z : R)) X from rfl, taylor_X, map_neg,
              ← sub_eq_add_neg]
          rw [hx]
          rfl
  have hmul : ∀ z : ℤ, z.natAbs ≤ B → e / B + 1 ≤ rootMultiplicity ((z : R)) F :=
    fun z hz ↦ (le_rootMultiplicity_iff hF).mpr (hdvd z hz)
  set Z : Finset R := (Finset.Icc (-(B : ℤ)) (B : ℤ)).image (fun z : ℤ ↦ (z : R)) with hZ
  have hcard : #Z = 2 * B + 1 := by
    rw [hZ, Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc]
    omega
  have hcount : ∀ z ∈ Z, e / B + 1 ≤ F.roots.count z := by
    intro z hzZ
    rw [hZ, Finset.mem_image] at hzZ
    obtain ⟨w, hw, rfl⟩ := hzZ
    rw [Finset.mem_Icc] at hw
    rw [count_roots]
    exact hmul w (by omega)
  have hsub : Z ⊆ F.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, ← Multiset.count_pos]
    exact lt_of_lt_of_le (Nat.succ_pos _) (hcount z hz)
  have h1 : ∑ z ∈ Z, F.roots.count z ≤ Multiset.card F.roots := by
    rw [← Multiset.toFinset_sum_count_eq F.roots]
    exact Finset.sum_le_sum_of_subset hsub
  have h2 : #Z * (e / B + 1) ≤ ∑ z ∈ Z, F.roots.count z := by
    rw [Finset.card_eq_sum_ones, Finset.sum_mul]
    exact Finset.sum_le_sum fun z hz ↦ by simpa using hcount z hz
  have h3 : Multiset.card F.roots ≤ e := le_trans (card_roots' F) hdeg
  have h4 : e < B * (e / B + 1) := by
    have h5 := Nat.div_add_mod e B
    have h6 := Nat.mod_lt e hB
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h7 : B * (e / B + 1) ≤ #Z * (e / B + 1) := by
    rw [hcard]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

end Polynomial

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] [DecidableEq σ]

theorem prod_update_eq (n : σ →₀ ℕ) (g : σ → R) (a : σ) (t : R) :
    (n.prod fun j k ↦ (Function.update g a t) j ^ k)
      = t ^ n a * ∏ j ∈ n.support.erase a, g j ^ n j := by
  classical
  rw [Finsupp.prod]
  by_cases ha : a ∈ n.support
  · rw [← Finset.mul_prod_erase _ _ ha, Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  · rw [Finset.erase_eq_of_notMem ha, Finsupp.notMem_support_iff.mp ha, pow_zero, one_mul]
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (by rintro rfl; exact ha hj)]

theorem erase_support_sub_single (m : σ →₀ ℕ) (a : σ) (i : ℕ) :
    (m - Finsupp.single a i).support.erase a = m.support.erase a := by
  ext j
  simp only [Finset.mem_erase, Finsupp.mem_support_iff, Finsupp.tsub_apply, ne_eq,
    and_congr_right_iff]
  intro hj
  rw [Finsupp.single_eq_of_ne hj, Nat.sub_zero]

noncomputable def toPolynomial (a : σ) (u : σ → R) : MvPolynomial σ R →ₐ[R] Polynomial R :=
  aeval (Function.update (fun j ↦ Polynomial.C (u j)) a Polynomial.X)

theorem toPolynomial_monomial (a : σ) (u : σ → R) (m : σ →₀ ℕ) (b : R) :
    toPolynomial a u (monomial m b)
      = Polynomial.C (b * ∏ j ∈ m.support.erase a, u j ^ m j) * Polynomial.X ^ m a := by
  rw [toPolynomial, aeval_monomial, prod_update_eq]
  simp only [map_mul, map_prod, map_pow, Polynomial.algebraMap_eq]
  ring

theorem natDegree_toPolynomial_le (a : σ) (u : σ → R) (P : MvPolynomial σ R) :
    (toPolynomial a u P).natDegree ≤ P.degreeOf a := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  rw [toPolynomial_monomial, Polynomial.C_mul_X_pow_eq_monomial]
  exact le_trans (Polynomial.natDegree_monomial_le _) (degreeOf_le_iff.mp (le_refl _) m hm)

theorem eval_hasseDeriv_toPolynomial (a : σ) (u : σ → R) (t : R) (i : ℕ)
    (P : MvPolynomial σ R) :
    (Polynomial.hasseDeriv i (toPolynomial a u P)).eval t
      = eval (Function.update u a t) (hasseDeriv (Finsupp.single a i) P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m b =>
      rw [toPolynomial_monomial, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial, hasseDeriv_monomial,
        Finsupp.prod_single_index (by simp), eval_monomial, prod_update_eq,
        Finsupp.tsub_apply, Finsupp.single_eq_same, erase_support_sub_single]
      have hj : ∀ j ∈ m.support.erase a, u j ^ (m - Finsupp.single a i) j = u j ^ m j := by
        intro j hj
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), Nat.sub_zero]
      rw [Finset.prod_congr rfl hj]
      ring
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, Polynomial.eval_add, hp, hq]

theorem exists_eval_hasseDeriv_ne_zero {k : Type*} [Field k] [CharZero k] {σ : Type*}
    [Finite σ] {f : MvPolynomial σ k} (hf : f ≠ 0) {e : σ → ℕ}
    (he : ∀ j, f.degreeOf j ≤ e j) {B : ℕ} (hB : 0 < B) :
    ∃ z : σ → ℤ, (∀ j, (z j).natAbs ≤ B) ∧ ∃ i : σ →₀ ℕ, (∀ j, B * i j ≤ e j) ∧
      eval (fun j ↦ ((z j : k))) (hasseDeriv i f) ≠ 0 := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  have : Infinite k := CharZero.infinite k
  obtain ⟨w, hw⟩ : ∃ w : σ → k, eval w f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hf (MvPolynomial.funext fun x ↦ by rw [hcon x, map_zero])
  have key : ∀ s : Finset σ, ∃ z : σ → ℤ, (∀ j, (z j).natAbs ≤ B) ∧ ∃ i : σ →₀ ℕ,
      (∀ j, B * i j ≤ e j) ∧ (∀ j, j ∉ s → i j = 0) ∧
      eval (fun j ↦ if j ∈ s then ((z j : k)) else w j) (hasseDeriv i f) ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨fun _ ↦ 0, fun j ↦ by simp, 0, fun j ↦ by simp, fun j _ ↦ rfl, ?_⟩
        simpa [hasseDeriv_zero_apply] using hw
    | insert a s ha ih =>
        obtain ⟨z, hz, i, hi, hisupp, hne⟩ := ih
        set u : σ → k := fun j ↦ if j ∈ s then ((z j : k)) else w j with hu
        set g : MvPolynomial σ k := hasseDeriv i f with hg
        have hF0 : toPolynomial a u g ≠ 0 := by
          intro hc
          refine hne ?_
          have := eval_hasseDeriv_toPolynomial a u (u a) 0 g
          rw [hc] at this
          simp only [map_zero, Polynomial.eval_zero, Finsupp.single_zero,
            hasseDeriv_zero_apply] at this
          rw [Function.update_eq_self] at this
          exact this.symm
        have hdeg : (toPolynomial a u g).natDegree ≤ e a :=
          le_trans (natDegree_toPolynomial_le a u g)
            (le_trans (le_trans (degreeOf_hasseDeriv_le i f a) (Nat.sub_le _ _)) (he a))
        obtain ⟨za, hza, ia, hia, hval⟩ :=
          Polynomial.exists_eval_hasseDeriv_ne_zero hF0 hB hdeg
        rw [eval_hasseDeriv_toPolynomial] at hval
        refine ⟨Function.update z a za, ?_, Finsupp.single a ia + i, ?_, ?_, ?_⟩
        · intro j
          rcases eq_or_ne j a with rfl | hj
          · rwa [Function.update_self]
          · rw [Function.update_of_ne hj]; exact hz j
        · intro j
          rcases eq_or_ne j a with rfl | hj
          · rw [Finsupp.add_apply, Finsupp.single_eq_same, hisupp j ha, Nat.add_zero]
            exact hia
          · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj, Nat.zero_add]
            exact hi j
        · intro j hj
          rw [Finset.mem_insert] at hj
          push Not at hj
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj.1, Nat.zero_add]
          exact hisupp j hj.2
        · have hdisj : Disjoint (Finsupp.single a ia).support i.support := by
            refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_
            have hja : j = a := by simpa using Finsupp.support_single_subset hj1
            subst hja
            exact Finsupp.mem_support_iff.mp hj2 (hisupp j ha)
          rw [← hasseDeriv_comp_of_disjoint hdisj]
          have hpt : (fun j ↦ if j ∈ insert a s then ((Function.update z a za j : k)) else w j)
              = Function.update u a ((za : k)) := by
            funext j
            rcases eq_or_ne j a with rfl | hj
            · rw [Function.update_self, Function.update_self,
                ite_eq_left (Finset.mem_insert_self _ _)]
            · rw [Function.update_of_ne hj, Function.update_of_ne hj, hu]
              simp only [Finset.mem_insert, hj, false_or]
          rw [hpt]
          exact hval
  obtain ⟨z, hz, i, hi, _, hne⟩ := key Finset.univ
  exact ⟨z, hz, i, hi, by simpa using hne⟩

end MvPolynomial

section Acceptance

end Acceptance

end

end

end SubspaceVendoredSource115

/- Upstream proof source: DiophantineApproximation.SmallPoint; private names suffixed STV116. -/
section SubspaceVendoredSource116

@[expose] public section

open Finset

noncomputable section

namespace MvPolynomial

section Shift

variable {σ R : Type*} [CommRing R]

def shift (c : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun j ↦ C (c j) + X j

@[simp]
theorem shift_X (c : σ → R) (j : σ) : shift c (X j) = C (c j) + X j := by simp [shift]

theorem coeff_shift (c : σ → R) (P : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (shift c P).coeff μ = eval c (hasseDeriv μ P) := by
  have hmap : (MvPolynomial.map (eval c)).comp
      ((aeval (fun j ↦ C (X j) + X j) :
          MvPolynomial σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R)) :
        MvPolynomial σ R →+* MvPolynomial σ (MvPolynomial σ R))
      = (shift c : MvPolynomial σ R →+* MvPolynomial σ R) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun j ↦ ?_)
    · simp [shift]
    · simp [shift]
  have h := congrArg (fun f ↦ (f P).coeff μ) hmap
  simp only [RingHom.coe_comp, Function.comp_apply, coeff_map, RingHom.coe_coe] at h
  rw [← h, coeff_taylor]

end Shift

section Homogeneous

variable {κ ι R : Type*} [CommRing R] [Fintype ι]

theorem isMultiHomogeneous_monomial (μ : κ × ι →₀ ℕ) (c : R) :
    IsMultiHomogeneous (fun h ↦ ∑ i, μ (h, i)) (monomial μ c) := by
  classical
  intro ν hν h
  rcases eq_or_ne μ ν with rfl | hne
  · rfl
  · rw [coeff_monomial, ite_eq_right hne] at hν
    exact absurd rfl hν

theorem IsMultiHomogeneous.degreeOf_le {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) (h : κ) (i : ι) : P.degreeOf (h, i) ≤ d h := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  rw [← hP (mem_support_iff.mp hm) h]
  exact Finset.single_le_sum (f := fun i ↦ m (h, i)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

end Homogeneous

section LinSubst

variable {κ ι ρ R : Type*} [CommRing R] [Fintype ι] [Fintype ρ]

def linSubst (y : κ → ρ → ι → R) :
    MvPolynomial (κ × ι) R →ₐ[R] MvPolynomial (κ × ρ) R :=
  aeval fun p : κ × ι ↦ ∑ l, C (y p.1 l p.2) * X (p.1, l)

omit [Fintype ι] in
@[simp]
theorem linSubst_X (y : κ → ρ → ι → R) (h : κ) (i : ι) :
    linSubst y (X (h, i)) = ∑ l, C (y h l i) * X ((h, l) : κ × ρ) := by
  simp [linSubst]

omit [Fintype ι] in

theorem eval_linSubst (y : κ → ρ → ι → R) (u : κ × ρ → R) (P : MvPolynomial (κ × ι) R) :
    eval u (linSubst y P) = eval (fun p : κ × ι ↦ ∑ l, u (p.1, l) * y p.1 l p.2) P := by
  have h : ((aeval u : MvPolynomial (κ × ρ) R →ₐ[R] R).comp (linSubst y))
      = aeval (fun p : κ × ι ↦ ∑ l, u (p.1, l) * y p.1 l p.2) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    rw [AlgHom.comp_apply, linSubst_X, map_sum, aeval_X]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, aeval_C, aeval_X, mul_comm]; simp
  have h2 := congrArg (fun f ↦ f P) h
  simpa [aeval_eq_eval] using h2

omit [Fintype ι] in

theorem shift_linSubst (y : κ → ρ → ι → R) (z : κ × ρ → R) (P : MvPolynomial (κ × ι) R) :
    shift z (linSubst y P)
      = linSubst y (shift (fun p : κ × ι ↦ ∑ l, z (p.1, l) * y p.1 l p.2) P) := by
  have h : (shift z).comp (linSubst y)
      = (linSubst y).comp (shift (fun p : κ × ι ↦ ∑ l, z (p.1, l) * y p.1 l p.2)) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    have hL : shift z (linSubst y (X ((h, i) : κ × ι)))
        = ∑ l, (C (y h l i) * C (z (h, l)) + C (y h l i) * X ((h, l) : κ × ρ)) := by
      rw [linSubst_X, map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, shift_X, mul_add]
    have hR : linSubst y
          (shift (fun p : κ × ι ↦ ∑ l, z (p.1, l) * y p.1 l p.2) (X ((h, i) : κ × ι)))
        = (∑ l, C (y h l i) * C (z (h, l))) + ∑ l, C (y h l i) * X ((h, l) : κ × ρ) := by
      rw [shift_X, map_add, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, linSubst_X]
      refine congrArg (fun q ↦ q + ∑ l, C (y h l i) * X ((h, l) : κ × ρ)) ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, mul_comm]
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hL, hR, Finset.sum_add_distrib]
  exact congrArg (fun f ↦ f P) h

variable [Finite κ]

theorem IsMultiHomogeneous.linSubst {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) (y : κ → ρ → ι → R) :
    IsMultiHomogeneous d (MvPolynomial.linSubst y P) := by
  classical
  rw [isMultiHomogeneous_iff] at hP ⊢
  refine IsWeightedHomogeneous.aeval (fun p ↦ ?_) hP
  obtain ⟨h, i⟩ := p
  refine IsWeightedHomogeneous.finset_sum fun l _ ↦ ?_
  have hX : IsWeightedHomogeneous (blockWeight κ ρ)
      (X ((h, l) : κ × ρ) : MvPolynomial (κ × ρ) R) (blockWeight κ ρ (h, l)) :=
    isWeightedHomogeneous_X R (blockWeight κ ρ) (h, l)
  simpa [blockWeight] using hX.C_mul (y h l i)

theorem exists_coeff_ne_zero_of_coeff_linSubst_ne_zero (y : κ → ρ → ι → R)
    (Q : MvPolynomial (κ × ι) R) {J : κ × ρ →₀ ℕ} (hJ : (linSubst y Q).coeff J ≠ 0) :
    ∃ μ : κ × ι →₀ ℕ, Q.coeff μ ≠ 0 ∧ ∀ h, ∑ l, J (h, l) = ∑ i, μ (h, i) := by
  classical
  have hsum : (linSubst y Q).coeff J
      = ∑ μ ∈ Q.support, (linSubst y (monomial μ (Q.coeff μ))).coeff J := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum, coeff_sum]
  rw [hsum] at hJ
  obtain ⟨μ, hμsupp, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hJ
  exact ⟨μ, mem_support_iff.mp hμsupp,
    fun h ↦ ((isMultiHomogeneous_monomial μ (Q.coeff μ)).linSubst y) hμ h⟩

end LinSubst

section SmallPoint

variable {k : Type*} [Field k] [CharZero k] {κ ι ρ : Type*} [Fintype ι] [Fintype ρ]
  [Finite κ]

theorem exists_eval_hasseDeriv_add_ne_zero {d : κ → ℕ} {P : MvPolynomial (κ × ι) k}
    (hP : IsMultiHomogeneous d P) (y : κ → ρ → ι → k) (I : κ × ι →₀ ℕ)
    (hne : linSubst y (hasseDeriv I P) ≠ 0) {B : ℕ} (hB : 0 < B) :
    ∃ z : κ → ρ → ℤ, (∀ h l, (z h l).natAbs ≤ B) ∧ ∃ I' : κ × ι →₀ ℕ,
      (∀ h, B * ∑ i, I' (h, i) ≤ Fintype.card ρ * d h) ∧
      eval (fun p : κ × ι ↦ ∑ l, (z p.1 l : k) * y p.1 l p.2) (hasseDeriv (I + I') P) ≠ 0 := by
  classical
  have hRmh : IsMultiHomogeneous (fun h ↦ d h - ∑ i, I (h, i))
      (linSubst y (hasseDeriv I P)) := (hP.hasseDeriv I).linSubst y
  have hdeg : ∀ p : κ × ρ, (linSubst y (hasseDeriv I P)).degreeOf p ≤ d p.1 := by
    intro p
    obtain ⟨h, l⟩ := p
    exact le_trans (hRmh.degreeOf_le h l) (Nat.sub_le _ _)
  obtain ⟨Z, hZ, J, hJ, hval⟩ := exists_eval_hasseDeriv_ne_zero hne hdeg hB
  have h1 : (shift (fun p ↦ ((Z p : k))) (linSubst y (hasseDeriv I P))).coeff J ≠ 0 := by
    rw [coeff_shift]
    exact hval
  rw [shift_linSubst] at h1
  obtain ⟨μ, hμ, hdegs⟩ := exists_coeff_ne_zero_of_coeff_linSubst_ne_zero y _ h1
  rw [coeff_shift, hasseDeriv_comp] at hμ
  refine ⟨fun h l ↦ Z (h, l), fun h l ↦ hZ (h, l), μ, fun h ↦ ?_, ?_⟩
  · calc B * ∑ i, μ (h, i) = B * ∑ l, J (h, l) := by rw [hdegs h]
      _ = ∑ l, B * J (h, l) := Finset.mul_sum _ _ _
      _ ≤ ∑ _l : ρ, d h := Finset.sum_le_sum fun l _ ↦ hJ (h, l)
      _ = Fintype.card ρ * d h := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  · rw [add_comm I μ]
    refine right_ne_zero_of_mul (a := ((μ.prod fun j m ↦ (m + I j).choose m : ℕ) : k)) ?_
    rw [← nsmul_eq_mul, ← map_nsmul]
    exact hμ

variable [Fintype κ]

theorem exists_eval_hasseDeriv_ne_zero_of_sum_div_le {d : κ → ℕ} {P : MvPolynomial (κ × ι) k}
    (hP : IsMultiHomogeneous d P) (y : κ → ρ → ι → k) {η : ℝ} (hη : 0 < η) (I : κ × ι →₀ ℕ)
    (hI : ∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ) ≤ Fintype.card κ * η / 2)
    (hne : linSubst y (hasseDeriv I P) ≠ 0) :
    ∃ z : κ → ρ → ℤ, (∀ h l, ((z h l).natAbs : ℝ) ≤ 2 * Fintype.card ρ / η + 1) ∧
      ∃ I' : κ × ι →₀ ℕ, I ≤ I' ∧
        ∑ h, (∑ i, (I' (h, i) : ℝ)) / (d h : ℝ) ≤ Fintype.card κ * η ∧
        eval (fun p : κ × ι ↦ ∑ l, (z p.1 l : k) * y p.1 l p.2) (hasseDeriv I' P) ≠ 0 := by
  classical
  set B : ℕ := max ⌈2 * (Fintype.card ρ : ℝ) / η⌉₊ 1 with hBdef
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hnn : (0 : ℝ) ≤ 2 * (Fintype.card ρ : ℝ) / η := by positivity
  have hBge : 2 * (Fintype.card ρ : ℝ) / η ≤ B := by
    rw [hBdef, Nat.cast_max]
    exact le_max_of_le_left (Nat.le_ceil _)
  have hBle : (B : ℝ) ≤ 2 * Fintype.card ρ / η + 1 := by
    rw [hBdef, Nat.cast_max]
    exact max_le (le_of_lt (Nat.ceil_lt_add_one hnn)) (by linarith)
  obtain ⟨z, hz, I₀, hI₀, hval⟩ := exists_eval_hasseDeriv_add_ne_zero hP y I hne hB
  have hcardρ : (Fintype.card ρ : ℝ) ≤ η / 2 * B := by
    rw [div_le_iff₀ hη] at hBge
    linarith
  have hterm : ∀ h, (∑ i, (I₀ (h, i) : ℝ)) / (d h : ℝ) ≤ η / 2 := by
    intro h
    have hcast : (B : ℝ) * ∑ i, (I₀ (h, i) : ℝ) ≤ (Fintype.card ρ : ℝ) * (d h : ℝ) := by
      have h0 : ((B * ∑ i, I₀ (h, i) : ℕ) : ℝ) ≤ ((Fintype.card ρ * d h : ℕ) : ℝ) := by
        exact_mod_cast hI₀ h
      push_cast at h0
      exact h0
    rcases Nat.eq_zero_or_pos (d h) with hd | hd
    · rw [hd, Nat.cast_zero, div_zero]
      linarith
    · have hdR : (0 : ℝ) < d h := by exact_mod_cast hd
      rw [div_le_iff₀ hdR]
      refine le_of_mul_le_mul_left ?_ hBR
      calc (B : ℝ) * ∑ i, (I₀ (h, i) : ℝ) ≤ (Fintype.card ρ : ℝ) * (d h : ℝ) := hcast
        _ ≤ (η / 2 * B) * (d h : ℝ) := mul_le_mul_of_nonneg_right hcardρ (le_of_lt hdR)
        _ = B * (η / 2 * (d h : ℝ)) := by ring
  have hI₀sum : ∑ h, (∑ i, (I₀ (h, i) : ℝ)) / (d h : ℝ) ≤ Fintype.card κ * η / 2 := by
    calc ∑ h, (∑ i, (I₀ (h, i) : ℝ)) / (d h : ℝ) ≤ ∑ _h : κ, η / 2 :=
          Finset.sum_le_sum fun h _ ↦ hterm h
      _ = Fintype.card κ * η / 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hsplit : ∑ h, (∑ i, (((I + I₀) (h, i) : ℕ) : ℝ)) / (d h : ℝ)
      = (∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ))
        + ∑ h, (∑ i, (I₀ (h, i) : ℝ)) / (d h : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← add_div, ← Finset.sum_add_distrib]
    exact congrArg (fun q ↦ q / (d h : ℝ))
      (Finset.sum_congr rfl fun i _ ↦ by rw [Finsupp.add_apply]; push_cast; ring)
  refine ⟨z, fun h l ↦ le_trans (by exact_mod_cast hz h l) hBle, I + I₀, le_self_add, ?_, hval⟩
  rw [hsplit]
  linarith

end SmallPoint

section Acceptance

end Acceptance

end MvPolynomial

end

end

end SubspaceVendoredSource116

/- Upstream proof source: DiophantineApproximation.FormIndexSubspace; private names suffixed STV117. -/
section SubspaceVendoredSource117

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal

namespace MvPolynomial

section ZeroCoords

variable {σ K : Type*} [Field K] {s : σ → Prop} [DecidablePred s]

def zeroCoords (s : σ → Prop) [DecidablePred s] :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun j ↦ if s j then 0 else X j

theorem zeroCoords_monomial_of_forall {ν : σ →₀ ℕ} (hν : ∀ j, s j → ν j = 0) (a : K) :
    zeroCoords s (monomial ν a) = monomial ν a := by
  rw [zeroCoords, aeval_monomial, MvPolynomial.algebraMap_eq, monomial_eq]
  refine congrArg (fun q ↦ C a * q) (Finsupp.prod_congr fun j hj ↦ ?_)
  have hsj : ¬ s j := fun h ↦ (Finsupp.mem_support_iff.mp hj) (hν j h)
  simp only [hsj, ite_false]

theorem zeroCoords_monomial_of_exists {ν : σ →₀ ℕ} {j : σ} (hj : s j) (hν : ν j ≠ 0) (a : K) :
    zeroCoords s (monomial ν a) = 0 := by
  rw [zeroCoords, aeval_monomial]
  refine mul_eq_zero_of_right _ ?_
  refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hν) ?_
  simp only [hj, ite_true]
  exact zero_pow hν

theorem coeff_zeroCoords (P : MvPolynomial σ K) {μ : σ →₀ ℕ} (hμ : ∀ j, s j → μ j = 0) :
    (zeroCoords s P).coeff μ = P.coeff μ := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  rw [Finset.sum_eq_single μ]
  · by_cases hm : μ ∈ P.support
    · rw [zeroCoords_monomial_of_forall hμ, coeff_monomial, ite_eq_left rfl]
    · rw [notMem_support_iff.mp hm]
      simp
  · intro ν _ hne
    by_cases hall : ∀ j, s j → ν j = 0
    · rw [zeroCoords_monomial_of_forall hall, coeff_monomial, ite_eq_right hne]
    · push Not at hall
      obtain ⟨j, hj, hjν⟩ := hall
      rw [zeroCoords_monomial_of_exists hj hjν]
      simp
  · intro hm
    rw [notMem_support_iff.mp hm]
    simp

theorem eval_zeroCoords (u : σ → K) (P : MvPolynomial σ K) :
    eval u (zeroCoords s P) = eval (fun j ↦ if s j then 0 else u j) P := by
  have key : ((aeval u : MvPolynomial σ K →ₐ[K] K).comp (zeroCoords s))
      = aeval (fun j ↦ if s j then (0 : K) else u j) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, zeroCoords, aeval_X, aeval_X]
    by_cases h : s j <;> simp [h]
  have h2 := congrArg (fun f ↦ f P) key
  simpa [aeval_eq_eval] using h2

variable [Infinite K]

omit [DecidablePred s] in

theorem exists_eval_ne_zero_of_coeff_ne_zero {P : MvPolynomial σ K} {μ : σ →₀ ℕ}
    (hμ : ∀ j, s j → μ j = 0) (hcoeff : P.coeff μ ≠ 0) :
    ∃ w : σ → K, (∀ j, s j → w j = 0) ∧ eval w P ≠ 0 := by
  classical
  have hne : zeroCoords s P ≠ 0 := fun h ↦ hcoeff (by rw [← coeff_zeroCoords P hμ, h]; simp)
  have : ∃ u : σ → K, eval u (zeroCoords s P) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (MvPolynomial.funext fun u ↦ by rw [hc u, map_zero])
  obtain ⟨u, hu⟩ := this
  refine ⟨fun j ↦ if s j then 0 else u j, fun j hj ↦ by simp only [hj, ite_true], ?_⟩
  rwa [eval_zeroCoords] at hu

end ZeroCoords

section FormCoord

variable {K κ ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

def formCoordInv (i₀ : κ → ι) (M : κ → ι → K) (h : κ) (l i : ι) : K :=
  if i = i₀ h then (M h (i₀ h))⁻¹ * (if l = i₀ h then 1 else -(M h l))
  else if l = i then 1 else 0

omit [Fintype ι] in
theorem formCoordInv_of_eq (i₀ : κ → ι) (M : κ → ι → K) (h : κ) (l : ι) :
    formCoordInv i₀ M h l (i₀ h) = (M h (i₀ h))⁻¹ * (if l = i₀ h then 1 else -(M h l)) := by
  simp [formCoordInv]

omit [Fintype ι] in
theorem formCoordInv_of_ne (i₀ : κ → ι) (M : κ → ι → K) (h : κ) (l : ι) {i : ι}
    (hi : i ≠ i₀ h) : formCoordInv i₀ M h l i = if l = i then 1 else 0 := by
  simp [formCoordInv, hi]

theorem substFormInv_eq_linSubst (i₀ : κ → ι) (M : κ → ι → K) :
    substFormInv i₀ M = linSubst (formCoordInv i₀ M) := by
  refine MvPolynomial.algHom_ext fun p ↦ ?_
  obtain ⟨h, i⟩ := p
  rw [linSubst_X]
  rcases eq_or_ne i (i₀ h) with rfl | hi
  · rw [substFormInv_X_self, ← Finset.add_sum_erase _ _ (Finset.mem_univ (i₀ h))]
    have hsum : ∑ l ∈ univ.erase (i₀ h), C (formCoordInv i₀ M h l (i₀ h)) * X ((h, l) : κ × ι)
        = -(C (M h (i₀ h))⁻¹ * ∑ i ∈ univ.erase (i₀ h), C (M h i) * X ((h, i) : κ × ι)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' : l ≠ i₀ h := (Finset.mem_erase.mp hl).1
      rw [formCoordInv_of_eq]
      simp only [hl', ite_false, C_mul, C_neg]
      ring
    rw [hsum, formCoordInv_of_eq, ite_eq_left (rfl : i₀ h = i₀ h), mul_one]
    ring
  · rw [substFormInv_X_of_ne i₀ M hi, Finset.sum_eq_single i]
    · rw [formCoordInv_of_ne i₀ M h i hi, ite_eq_left (rfl : i = i), C_1, one_mul]
    · intro l _ hl
      rw [formCoordInv_of_ne i₀ M h l hi, ite_eq_right hl, C_0, zero_mul]
    · intro hc
      exact absurd (Finset.mem_univ i) hc

end FormCoord

section Bridge

variable {K κ ι ρ : Type*} [Field K] [Infinite K] [Fintype κ] [Fintype ι] [DecidableEq ι]
  [Fintype ρ]

omit [DecidableEq ι] in

theorem exists_linSubst_hasseDeriv_ne_zero_of_formIndex_le
    {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) {M : κ → ι → K} (hM : ∀ h, M h ≠ 0)
    {y : κ → ρ → ι → K}
    (hy : ∀ (h : κ) (x : ι → K), ∑ i, M h i * x i = 0 →
      x ∈ Submodule.span K (Set.range (y h)))
    {P : MvPolynomial (κ × ι) K} (hP : P ≠ 0) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : formIndex d M P ≤ ENNReal.ofReal t) :
    ∃ I : κ × ι →₀ ℕ, ∑ h, (∑ i, (I (h, i) : ℝ)) / d h ≤ t ∧
      linSubst y (hasseDeriv I P) ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_forall_apply_ne_zero hM
  set Q := substFormInv i₀ M P with hQdef
  have hQ0 : Q ≠ 0 := fun h ↦ hP (substFormInv_injective hi₀ (by rw [hQdef] at h; rw [h, map_zero]))
  obtain ⟨ν, hν, hweq⟩ := exists_coeff_ne_zero_weightedOrder_eq (formWeight i₀ d) hQ0
  have hνt : ∑ h, (ν (h, i₀ h) : ℝ) / d h ≤ t := by
    have h1 : ENNReal.ofReal (∑ h, (ν (h, i₀ h) : ℝ) / d h) ≤ ENNReal.ofReal t := by
      rw [← weight_formWeight hd i₀ ν, ← hweq, ← formIndex_eq_weightedOrder hd hi₀ P]
      exact ht
    exact (ENNReal.ofReal_le_ofReal_iff ht0).mp h1
  set J : κ × ι →₀ ℕ := ν.filter (fun p ↦ p.2 = i₀ p.1) with hJdef
  have hJapply : ∀ p : κ × ι, J p = if p.2 = i₀ p.1 then ν p else 0 := fun p ↦ by
    rw [hJdef, Finsupp.filter_apply]
  have hJle : J ≤ ν := by
    rw [Finsupp.le_def]
    intro p
    rw [hJapply p]
    split
    · exact le_rfl
    · exact Nat.zero_le _
  have hJsum : ∀ h : κ, ∑ i, J (h, i) = ν (h, i₀ h) := fun h ↦ by
    rw [Finset.sum_eq_single (i₀ h)]
    · rw [hJapply, ite_eq_left (rfl : i₀ h = i₀ h)]
    · intro i _ hi
      rw [hJapply, ite_eq_right hi]
    · intro hc
      exact absurd (Finset.mem_univ (i₀ h)) hc
  have hsub0 : ∀ p : κ × ι, p.2 = i₀ p.1 → (ν - J) p = 0 := fun p hp ↦ by
    rw [Finsupp.tsub_apply, hJapply p, ite_eq_left hp, Nat.sub_self]
  have hcoeff : (hasseDeriv J Q).coeff (ν - J) ≠ 0 := by
    rw [hasseDeriv_coeff, tsub_add_cancel_of_le hJle]
    have hone : (J.prod fun j k ↦ ((ν - J) j + k).choose k) = 1 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hjne : J j ≠ 0 := Finsupp.mem_support_iff.mp hj
      have hjp : j.2 = i₀ j.1 := by
        by_contra hc
        exact hjne (by rw [hJapply j, ite_eq_right hc])
      rw [hsub0 j hjp, Nat.zero_add, Nat.choose_self]
    rw [hone, Nat.cast_one, one_mul]
    exact hν
  obtain ⟨w', hw'0, hw'⟩ :=
    exists_eval_ne_zero_of_coeff_ne_zero (s := fun p : κ × ι ↦ p.2 = i₀ p.1)
      (P := hasseDeriv J Q) hsub0 hcoeff
  have hshift : (shift w' Q).coeff J ≠ 0 := by rw [coeff_shift]; exact hw'
  set pt : κ × ι → K := fun p ↦ ∑ l, w' (p.1, l) * formCoordInv i₀ M p.1 l p.2 with hptdef
  have hsl : shift w' Q = linSubst (formCoordInv i₀ M) (shift pt P) := by
    rw [hQdef, substFormInv_eq_linSubst, shift_linSubst]
  obtain ⟨I, hI, hIdeg⟩ :=
    exists_coeff_ne_zero_of_coeff_linSubst_ne_zero (formCoordInv i₀ M) (shift pt P)
      (by rw [← hsl]; exact hshift)
  refine ⟨I, ?_, ?_⟩
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun h _ ↦ ?_)) hνt
    congr 1
    rw [← Nat.cast_sum, ← hIdeg h, hJsum h]
  · have hev : eval pt (hasseDeriv I P) ≠ 0 := by rw [← coeff_shift]; exact hI
    have hker : ∀ h : κ, ∑ i, M h i * pt (h, i) = 0 := by
      intro h
      have h1 : eval pt (blockForm M h) = eval w' (substFormInv i₀ M (blockForm M h)) := by
        rw [substFormInv_eq_linSubst, eval_linSubst]
      rw [substFormInv_blockForm hi₀] at h1
      have h2 : eval pt (blockForm M h) = ∑ i, M h i * pt (h, i) := by
        rw [blockForm, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, eval_C, eval_X]
      rw [h2] at h1
      rw [h1, eval_X, hw'0 (h, i₀ h) rfl]
    have hmem : ∀ h : κ, ∃ u : ρ → K, ∀ i, ∑ l, u l * y h l i = pt (h, i) := by
      intro h
      obtain ⟨u, hu⟩ := Submodule.mem_span_range_iff_exists_fun K |>.mp
        (hy h (fun i ↦ pt (h, i)) (hker h))
      refine ⟨u, fun i ↦ ?_⟩
      have := congrFun hu i
      simpa using this
    choose u hu using hmem
    intro hzero
    have h3 := eval_linSubst y (fun p : κ × ρ ↦ u p.1 p.2) (hasseDeriv I P)
    rw [hzero, map_zero] at h3
    exact hev (by simpa [hu] using h3.symm)

end Bridge

end MvPolynomial

end

end

end SubspaceVendoredSource117
