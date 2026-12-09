/-
Copyright (c) 2026 Ralf Stephan. All rights reserved. Original author: Ralf Stephan.
Apache 2.0; full license retained in RationalSubspaceLibrary01.
https://github.com/rwst/Subspace-Theorems, commit 2fc7bea12d398fbc8ea758ecb8516efe8e3ef33d.
Ported proof dependency for the exact Principia rational Subspace Theorem input.
Unused declarations are omitted based on the final theorem's kernel dependencies.
All retained statements and mathematical proof bodies remain the upstream ones.
-/
module
public import Collatz.Community.Ledger.RationalSubspaceCore05

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

/- Upstream proof source: DiophantineApproximation.EvertseLemma; private names suffixed STV99. -/
section SubspaceVendoredSource99

@[expose] public section

open Module

section Core

variable {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E]

noncomputable def evertseConst (A : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => max (evertseConst A m) (max (m * evertseConst A m) (max (m * A * evertseConst A m)
      (2 * max 1 (m * (2 * max (m * A * evertseConst A m) 1)))))

namespace AbsoluteValue

private theorem apply_sum_fin_le_mul_STV99 (v : AbsoluteValue K ℝ) {n : ℕ} (f : Fin n → K) {b : ℝ}
    (h : ∀ i, v (f i) ≤ b) : v (∑ i, f i) ≤ n * b := by
  calc v (∑ i, f i) ≤ ∑ i, v (f i) := v.sum_le _ _
    _ ≤ ∑ _i : Fin n, b := Finset.sum_le_sum fun i _ ↦ h i
    _ = n * b := by simp

private theorem apply_sum_fin_le_of_isNonarchimedean_STV99 {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v)
    {n : ℕ} (f : Fin n → K) {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, v (f i) ≤ b) :
    v (∑ i, f i) ≤ b :=
  Finset.sum_induction f (fun y ↦ v y ≤ b) (fun a c ha hc ↦ (hv a c).trans (max_le ha hc))
    (by simpa using hb) fun i _ ↦ h i

private theorem exists_reduction_STV99 {m : ℕ} (v : AbsoluteValue K ℝ) {a : Fin (m + 1) → Fin (m + 1) → K}
    (ha : LinearIndependent K a) {ν : Fin (m + 1) → ℝ} (hν : ∀ k, 0 < ν k) :
    ∃ k₀ : Fin (m + 1), ∃ β : Fin m → K,
      (∀ j : Fin m, a k₀ j.castSucc = ∑ i, β i * a (k₀.succAbove i) j.castSucc) ∧
      (∀ i, v (β i) * ν (k₀.succAbove i) ≤ ν k₀) ∧
      LinearIndependent K fun i (j : Fin m) ↦ a (k₀.succAbove i) j.castSucc := by
  set ρ : (Fin (m + 1) → K) →ₗ[K] (Fin m → K) := LinearMap.funLeft K K Fin.castSucc with hρ
  set r : Fin (m + 1) → Fin m → K := fun k j ↦ a k j.castSucc with hr
  have hr' : r = ρ ∘ a := rfl
  have hnot : ¬ LinearIndependent K r := fun h ↦ by
    have := h.fintype_card_le_finrank
    simp at this
  obtain ⟨α, hα, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hnot
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k ↦ v (α k) * ν k)
    Finset.univ_nonempty
  have hα₀ : α k₀ ≠ 0 := by
    intro h0
    have h1 := hk₀ i₀ (Finset.mem_univ _)
    rw [h0, map_zero, zero_mul] at h1
    have : 0 < v (α i₀) * ν i₀ := mul_pos (v.pos hi₀) (hν i₀)
    linarith
  have hv₀ : 0 < v (α k₀) := v.pos hα₀
  have hrel : ∀ j : Fin m, a k₀ j.castSucc =
      ∑ i, -α (k₀.succAbove i) / α k₀ * a (k₀.succAbove i) j.castSucc := by
    intro j
    have hj := congrFun hα j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hr] at hj
    rw [Fin.sum_univ_succAbove _ k₀] at hj
    have : ∑ i, -α (k₀.succAbove i) / α k₀ * a (k₀.succAbove i) j.castSucc =
        -(∑ i, α (k₀.succAbove i) * a (k₀.succAbove i) j.castSucc) / α k₀ := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [this, eq_div_iff hα₀]
    linear_combination hj
  refine ⟨k₀, fun i ↦ -α (k₀.succAbove i) / α k₀, hrel, fun i ↦ ?_, ?_⟩
  · simp only
    rw [map_div₀, v.map_neg, div_mul_eq_mul_div, div_le_iff₀ hv₀]
    have := hk₀ (k₀.succAbove i) (Finset.mem_univ _)
    linarith
  · refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
    have htop : Submodule.span K (Set.range r) = ⊤ := by
      rw [hr', Set.range_comp, Submodule.span_image,
        ha.span_eq_top_of_card_eq_finrank (by simp), Submodule.map_top,
        LinearMap.range_eq_top]
      exact LinearMap.funLeft_surjective_of_injective K K _ (Fin.castSucc_injective m)
    rw [← htop]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    rcases Fin.eq_self_or_eq_succAbove k₀ k with rfl | ⟨i, rfl⟩
    · have : r k = ∑ i, (-α (k.succAbove i) / α k) • r (k.succAbove i) := by
        funext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hr]
        exact hrel j
      rw [this]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · exact Submodule.subset_span ⟨i, rfl⟩

private theorem exists_solve_STV99 {m : ℕ} (L : Fin m → E →ₗ[K] K) {x y : Fin m → E}
    (hxy : ∀ j, x j ∈ Submodule.span K (Set.range y))
    (hL : LinearIndependent K fun i j ↦ L i (x j)) (x₀ : E) :
    ∃ γ : Fin m → K, ∀ i, L i x₀ = ∑ j, γ j * L i (y j) := by
  classical
  set M : Matrix (Fin m) (Fin m) K := Matrix.of fun i j ↦ L i (x j)
  have hM : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.1 hL
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hM fun i ↦ L i x₀
  have hu : ∑ j, c j • x j ∈ Submodule.span K (Set.range y) :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hxy j)
  obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hu
  refine ⟨γ, fun i ↦ ?_⟩
  have h1 := congrFun hc i
  simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply] at h1
  have h2 := congrArg (L i) hγ
  simp only [map_sum, map_smul, smul_eq_mul] at h2
  rw [← h1, h2]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem step_bounds_STV99 (v : AbsoluteValue K ℝ) (τ : ℕ → ℝ) (hτ0 : ∀ n, 0 ≤ τ n)
    (hτ : ∀ (n : ℕ) (f : Fin n → K) (b : ℝ), 0 ≤ b → (∀ i, v (f i) ≤ b) → v (∑ i, f i) ≤ τ n * b)
    {m : ℕ} {Av Cv : ℝ} (hAv : 0 ≤ Av) (hCv : 0 ≤ Cv)
    {L₀ : E →ₗ[K] K} {L' : Fin m → E →ₗ[K] K} {β : Fin m → K} {V : Submodule K E}
    (hrel : ∀ u ∈ V, L₀ u = ∑ i, β i * L' i u)
    {y' : Fin m → E} (hy'V : ∀ j, y' j ∈ V) {x₀ : E} {γ ξ : Fin m → K}
    (hγ : ∀ i, L' i x₀ = ∑ j, γ j * L' i (y' j)) (hξ : ∀ j, v (ξ j + γ j) ≤ Av)
    {ν₀ μ₀ : ℝ} {ν' μ' : Fin m → ℝ} (hν₀ : 0 < ν₀) (hν' : ∀ i, 0 < ν' i)
    (hμ' : ∀ j, 0 ≤ μ' j) (hμ₀ : ∀ j, μ' j ≤ μ₀)
    (hβ : ∀ i, v (β i) * ν' i ≤ ν₀)
    (hL'y' : ∀ i j, v (L' i (y' j)) ≤ Cv * ν' i * min (μ' i) (μ' j))
    (hL₀x₀ : v (L₀ x₀) ≤ ν₀ * μ₀) (hL'x₀ : ∀ i, v (L' i x₀) ≤ ν' i * μ₀) :
    (∀ j, v (L₀ (y' j)) ≤ τ m * Cv * ν₀ * μ' j) ∧
    (∀ i, v (L' i (x₀ + ∑ j, ξ j • y' j)) ≤ τ m * Av * Cv * ν' i * μ' i) ∧
    v (L₀ (x₀ + ∑ j, ξ j • y' j)) ≤
      τ 2 * max 1 (τ m * (τ 2 * max (τ m * Av * Cv) 1)) * ν₀ * μ₀ := by
  have hμ₀0 : 0 ≤ μ₀ := by
    rcases eq_or_ne m 0 with rfl | hm
    · exact (mul_nonneg_iff_of_pos_left hν₀).1 ((v.nonneg _).trans hL₀x₀)
    · exact (hμ' ⟨0, Nat.pos_of_ne_zero hm⟩).trans (hμ₀ _)

  have ha : ∀ j, v (L₀ (y' j)) ≤ τ m * Cv * ν₀ * μ' j := by
    intro j
    rw [hrel _ (hy'V j), mul_assoc, mul_assoc]
    refine hτ m _ _ (mul_nonneg hCv (mul_nonneg hν₀.le (hμ' j))) fun i ↦ ?_
    rw [map_mul]
    calc v (β i) * v (L' i (y' j)) ≤ v (β i) * (Cv * ν' i * μ' j) :=
          mul_le_mul_of_nonneg_left ((hL'y' i j).trans (mul_le_mul_of_nonneg_left
            (min_le_right _ _) (mul_nonneg hCv (hν' i).le))) (v.nonneg _)
      _ = Cv * (v (β i) * ν' i) * μ' j := by ring
      _ ≤ Cv * ν₀ * μ' j :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hβ i) hCv) (hμ' j)
      _ = Cv * (ν₀ * μ' j) := by ring

  have hsum : ∀ i, L' i (x₀ + ∑ j, ξ j • y' j) = ∑ j, (ξ j + γ j) * L' i (y' j) := by
    intro i
    simp only [map_add, map_sum, map_smul, smul_eq_mul, hγ i, add_mul, Finset.sum_add_distrib]
    ring
  have hb : ∀ i, v (L' i (x₀ + ∑ j, ξ j • y' j)) ≤ τ m * Av * Cv * ν' i * μ' i := by
    intro i
    rw [hsum i, mul_assoc, mul_assoc, mul_assoc]
    refine hτ m _ _ (by have := hν' i; have := hμ' i; positivity) fun j ↦ ?_
    rw [map_mul]
    calc v (ξ j + γ j) * v (L' i (y' j)) ≤ Av * (Cv * ν' i * μ' i) :=
          mul_le_mul (hξ j) ((hL'y' i j).trans (mul_le_mul_of_nonneg_left
            (min_le_left _ _) (mul_nonneg hCv (hν' i).le))) (v.nonneg _) hAv
      _ = Av * (Cv * (ν' i * μ' i)) := by ring

  refine ⟨ha, hb, ?_⟩
  set y₀ := x₀ + ∑ j, ξ j • y' j with hy₀
  have hV : y₀ - x₀ ∈ V := by
    rw [hy₀, add_sub_cancel_left]
    exact V.sum_mem fun j _ ↦ V.smul_mem _ (hy'V j)
  set D := max (τ m * Av * Cv) 1 with hD
  have hD0 : 0 ≤ D := le_max_of_le_right zero_le_one
  have hdiff : ∀ i, v (L' i y₀ - L' i x₀) ≤ τ 2 * D * ν' i * μ₀ := by
    intro i
    have h2 : L' i y₀ - L' i x₀ = ∑ k : Fin 2, ![L' i y₀, -L' i x₀] k := by
      simp [sub_eq_add_neg]
    rw [h2, mul_assoc, mul_assoc]
    refine hτ 2 _ _ (by have := hν' i; positivity) fun k ↦ ?_
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      calc v (L' i y₀) ≤ τ m * Av * Cv * ν' i * μ' i := hb i
        _ ≤ D * ν' i * μ₀ :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (hν' i).le) (hμ₀ i)
              (hμ' i) (mul_nonneg hD0 (hν' i).le)
        _ = D * (ν' i * μ₀) := by ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        v.map_neg]
      calc v (L' i x₀) ≤ ν' i * μ₀ := hL'x₀ i
        _ ≤ D * (ν' i * μ₀) := by
            have := hν' i
            exact le_mul_of_one_le_left (by positivity) (le_max_right _ _)
  have hlast : L₀ y₀ = ∑ k : Fin 2, ![L₀ x₀, ∑ i, β i * (L' i y₀ - L' i x₀)] k := by
    have := hrel _ hV
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib] at this
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_sub, Finset.sum_sub_distrib]
    linear_combination this
  rw [hlast, mul_assoc, mul_assoc]
  refine hτ 2 _ _ (by positivity) fun k ↦ ?_
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    calc v (L₀ x₀) ≤ ν₀ * μ₀ := hL₀x₀
      _ ≤ max 1 (τ m * (τ 2 * D)) * (ν₀ * μ₀) :=
          le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc v (∑ i, β i * (L' i y₀ - L' i x₀)) ≤ τ m * (τ 2 * D * (ν₀ * μ₀)) := by
          refine hτ m _ _ (mul_nonneg (mul_nonneg (hτ0 2) hD0) (mul_nonneg hν₀.le hμ₀0))
            fun i ↦ ?_
          rw [map_mul]
          calc v (β i) * v (L' i y₀ - L' i x₀) ≤ v (β i) * (τ 2 * D * ν' i * μ₀) :=
                mul_le_mul_of_nonneg_left (hdiff i) (v.nonneg _)
            _ = τ 2 * D * (v (β i) * ν' i) * μ₀ := by ring
            _ ≤ τ 2 * D * ν₀ * μ₀ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hβ i)
                  (mul_nonneg (hτ0 2) hD0)) hμ₀0
            _ = τ 2 * D * (ν₀ * μ₀) := by ring
      _ = τ m * (τ 2 * D) * (ν₀ * μ₀) := by ring
      _ ≤ max 1 (τ m * (τ 2 * D)) * (ν₀ * μ₀) := by
          gcongr
          exact le_max_right _ _

theorem exists_evertse_of_approx {A : ℝ} (hA : 0 ≤ A) (m : ℕ) : ∃ C : ℝ, 0 < C ∧
    C = evertseConst A m ∧ ∀ (R : Subring K) (P N : Set (AbsoluteValue K ℝ)),
    (∀ v ∈ N, IsNonarchimedean v) →
    (∀ γ : AbsoluteValue K ℝ → K, ∃ ξ ∈ R, (∀ v ∈ P, v (ξ + γ v) ≤ A) ∧
      ∀ v ∈ N, v (ξ + γ v) ≤ 1) →
    ∀ (x : Fin m → E) (L : AbsoluteValue K ℝ → Fin m → E →ₗ[K] K)
      (μ ν : AbsoluteValue K ℝ → Fin m → ℝ),
    (∀ v ∈ P ∪ N, LinearIndependent K fun k j ↦ L v k (x j)) → (∀ v, Monotone (μ v)) →
    (∀ v k, 0 < ν v k) → (∀ v ∈ P ∪ N, ∀ k j, v (L v k (x j)) ≤ ν v k * μ v j) →
    ∃ y : Fin m → E, (∀ j, y j - x j ∈ Submodule.span R (x '' Set.Iio j)) ∧
      (∀ j, x j ∈ Submodule.span K (Set.range y)) ∧
      ∃ π : AbsoluteValue K ℝ → Equiv.Perm (Fin m),
        (∀ v ∈ P, ∀ i j, v (L v (π v i) (y j)) ≤ C * ν v (π v i) * min (μ v i) (μ v j)) ∧
        ∀ v ∈ N, ∀ i j, v (L v (π v i) (y j)) ≤ ν v (π v i) * min (μ v i) (μ v j) := by
  induction m with
  | zero =>
    exact ⟨1, one_pos, rfl, fun R P N _ _ x L μ ν _ _ _ _ ↦
      ⟨x, fun j ↦ j.elim0, fun j ↦ j.elim0, fun _ ↦ 1, fun _ _ i ↦ i.elim0,
        fun _ _ i ↦ i.elim0⟩⟩
  | succ m ih =>
    obtain ⟨C, hC, hCeq, ih⟩ := ih
    set C' : ℝ := max C (max (m * C) (max (m * A * C)
      (2 * max 1 (m * (2 * max (m * A * C) 1))))) with hC'
    refine ⟨C', lt_max_of_lt_left hC, by rw [hC', hCeq, evertseConst], ?_⟩
    intro R P N hN happrox x L μ ν hL hμ hν hLx
    classical
    have hμ0 : ∀ v ∈ P ∪ N, ∀ j, 0 ≤ μ v j := fun v hv j ↦
      (mul_nonneg_iff_of_pos_left (hν v 0)).1 ((v.nonneg _).trans (hLx v hv 0 j))
    have hred : ∀ v : AbsoluteValue K ℝ, ∃ k₀ : Fin (m + 1), ∃ β : Fin m → K, v ∈ P ∪ N →
        (∀ j : Fin m, L v k₀ (x j.castSucc) =
          ∑ i, β i * L v (k₀.succAbove i) (x j.castSucc)) ∧
        (∀ i, v (β i) * ν v (k₀.succAbove i) ≤ ν v k₀) ∧
        LinearIndependent K fun i (j : Fin m) ↦ L v (k₀.succAbove i) (x j.castSucc) := by
      intro v
      by_cases hv : v ∈ P ∪ N
      · obtain ⟨k₀, β, h⟩ := exists_reduction_STV99 v (hL v hv) (hν v)
        exact ⟨k₀, β, fun _ ↦ h⟩
      · exact ⟨0, 0, fun h ↦ (hv h).elim⟩
    choose k₀ β hred using hred
    set x' : Fin m → E := fun j ↦ x j.castSucc with hx'
    set L' : AbsoluteValue K ℝ → Fin m → E →ₗ[K] K := fun v i ↦ L v ((k₀ v).succAbove i)
      with hL'
    obtain ⟨y', hy'x, hxy', π', hπ'P, hπ'N⟩ := ih R P N hN happrox x' L'
      (fun v j ↦ μ v j.castSucc) (fun v i ↦ ν v ((k₀ v).succAbove i))
      (fun v hv ↦ (hred v hv).2.2) (fun v ↦ (hμ v).comp Fin.strictMono_castSucc.monotone)
      (fun v i ↦ hν v _) (fun v hv i j ↦ hLx v hv _ _)

    set V := Submodule.span K (Set.range x') with hV
    have hy'V : ∀ j, y' j ∈ V := by
      intro j
      have h1 : y' j - x' j ∈ V :=
        Submodule.span_mono (Set.image_subset_range _ _)
          (Submodule.span_le_restrictScalars R K (x' '' Set.Iio j) (hy'x j))
      have h2 : x' j ∈ V := Submodule.subset_span ⟨j, rfl⟩
      simpa using V.add_mem h1 h2
    have hrelV : ∀ v ∈ P ∪ N, ∀ u ∈ V, L v (k₀ v) u = ∑ i, β v i * L' v i u := by
      intro v hv u hu
      induction hu using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨j, rfl⟩ := hz
        exact (hred v hv).1 j
      | zero => simp
      | add a b _ _ ha hb => simp only [map_add, ha, hb, mul_add, Finset.sum_add_distrib]
      | smul c a _ ha =>
        simp only [map_smul, smul_eq_mul, ha, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

    have hsolve : ∀ v : AbsoluteValue K ℝ, ∃ γ : Fin m → K, v ∈ P ∪ N →
        ∀ i, L' v (π' v i) (x (Fin.last m)) = ∑ j, γ j * L' v (π' v i) (y' j) := by
      intro v
      by_cases hv : v ∈ P ∪ N
      · obtain ⟨γ, h⟩ := exists_solve_STV99 (fun i ↦ L' v (π' v i)) hxy'
          ((hred v hv).2.2.comp _ (π' v).injective) (x (Fin.last m))
        exact ⟨γ, fun _ ↦ h⟩
      · exact ⟨0, fun h ↦ (hv h).elim⟩
    choose γ hγ using hsolve
    choose ξ hξR hξP hξN using fun j : Fin m ↦ happrox fun v ↦ γ v j

    set y : Fin (m + 1) → E :=
      Fin.snoc (α := fun _ ↦ E) y' (x (Fin.last m) + ∑ j, ξ j • y' j) with hy
    set π : AbsoluteValue K ℝ → Equiv.Perm (Fin (m + 1)) := fun v ↦
      finSuccEquivLast.trans ((Equiv.optionCongr (π' v)).trans (finSuccEquiv' (k₀ v)).symm)
      with hπ
    have hπc : ∀ v i, π v i.castSucc = (k₀ v).succAbove (π' v i) := by
      intro v i; simp [hπ]
    have hπl : ∀ v, π v (Fin.last m) = k₀ v := by
      intro v; simp [hπ]
    have hyc : ∀ j, y j.castSucc = y' j := fun j ↦ by simp [hy]
    have hyl : y (Fin.last m) = x (Fin.last m) + ∑ j, ξ j • y' j := by simp [hy]
    have hrelπ : ∀ v ∈ P ∪ N, ∀ u ∈ V,
        L v (k₀ v) u = ∑ i, β v (π' v i) * L' v (π' v i) u := fun v hv u hu ↦ by
      rw [hrelV v hv u hu]
      exact (Equiv.sum_comp (π' v) fun i ↦ β v i * L' v i u).symm
    refine ⟨y, ?_, ?_, π, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · rw [hyl, add_sub_cancel_left]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        have hmem : y' j ∈ Submodule.span R (x '' Set.Iio (Fin.last m)) := by
          have h1 : y' j - x' j ∈ Submodule.span R (x '' Set.Iio (Fin.last m)) := by
            refine Submodule.span_mono ?_ (hy'x j)
            rintro _ ⟨l, -, rfl⟩
            exact ⟨l.castSucc, Fin.castSucc_lt_last l, rfl⟩
          have h2 : x' j ∈ Submodule.span R (x '' Set.Iio (Fin.last m)) :=
            Submodule.subset_span ⟨j.castSucc, Fin.castSucc_lt_last j, rfl⟩
          simpa using Submodule.add_mem _ h1 h2
        exact Submodule.smul_mem _ (⟨ξ j, hξR j⟩ : R) hmem
      · rw [hyc]
        refine Submodule.span_mono ?_ (hy'x j)
        rintro _ ⟨l, hl, rfl⟩
        exact ⟨l.castSucc, Fin.castSucc_lt_castSucc_iff.2 hl, rfl⟩
    · have hsub : Submodule.span K (Set.range y') ≤ Submodule.span K (Set.range y) := by
        refine Submodule.span_mono ?_
        rintro _ ⟨j, rfl⟩
        exact ⟨j.castSucc, hyc j⟩
      intro j
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · have : x (Fin.last m) = y (Fin.last m) - ∑ j, ξ j • y' j := by rw [hyl]; abel
        rw [this]
        refine Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) ?_
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (hsub (Submodule.subset_span ⟨j, rfl⟩))
      · exact hsub (hxy' j)
    · intro v hvP i j
      have hv : v ∈ P ∪ N := Or.inl hvP
      obtain ⟨ha, hb, hc⟩ := step_bounds_STV99 v (fun n ↦ n) (fun n ↦ Nat.cast_nonneg n)
        (fun n f b _ h ↦ apply_sum_fin_le_mul_STV99 v f h) hA hC.le
        (L₀ := L v (k₀ v)) (L' := fun i ↦ L' v (π' v i)) (β := fun i ↦ β v (π' v i))
        (hrelπ v hv) hy'V (hγ v hv) (fun j ↦ hξP j v hvP)
        (ν' := fun i ↦ ν v ((k₀ v).succAbove (π' v i))) (μ' := fun j ↦ μ v j.castSucc)
        (hν v _) (fun i ↦ hν v _) (fun j ↦ hμ0 v hv _) (fun j ↦ hμ v (Fin.le_last _))
        (fun i ↦ (hred v hv).2.1 (π' v i)) (fun i j ↦ hπ'P v hvP i j)
        (hLx v hv _ _) (fun i ↦ hLx v hv _ _)
      have hνk : 0 ≤ ν v (k₀ v) := (hν v _).le
      refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · rw [hπl, hyl, min_self]
        refine hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hνk)
          (hμ0 v hv _))
        push_cast
        exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
      · rw [hπl, hyc, min_eq_right (hμ v (Fin.le_last _))]
        refine (ha j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hνk)
          (hμ0 v hv _))
        exact le_max_of_le_right (le_max_left _ _)
      · rw [hπc, hyl, min_eq_left (hμ v (Fin.le_last _))]
        refine (hb i).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
          (hν v _).le) (hμ0 v hv _))
        exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
      · rw [hπc, hyc]
        refine (hπ'P v hvP i j).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hν v _).le)
          (le_min (hμ0 v hv _) (hμ0 v hv _)))
    · intro v hvN i j
      have hv : v ∈ P ∪ N := Or.inr hvN
      obtain ⟨ha, hb, hc⟩ := step_bounds_STV99 v (fun _ ↦ 1) (fun _ ↦ zero_le_one)
        (fun n f b hb h ↦ by
          rw [one_mul]; exact apply_sum_fin_le_of_isNonarchimedean_STV99 (hN v hvN) f hb h)
        zero_le_one zero_le_one
        (L₀ := L v (k₀ v)) (L' := fun i ↦ L' v (π' v i)) (β := fun i ↦ β v (π' v i))
        (hrelπ v hv) hy'V (hγ v hv) (fun j ↦ hξN j v hvN)
        (ν' := fun i ↦ ν v ((k₀ v).succAbove (π' v i))) (μ' := fun j ↦ μ v j.castSucc)
        (hν v _) (fun i ↦ hν v _) (fun j ↦ hμ0 v hv _) (fun j ↦ hμ v (Fin.le_last _))
        (fun i ↦ (hred v hv).2.1 (π' v i)) (fun i j ↦ by rw [one_mul]; exact hπ'N v hvN i j)
        (hLx v hv _ _) (fun i ↦ hLx v hv _ _)
      simp only [one_mul, max_self] at ha hb hc
      refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · rw [hπl, hyl, min_self]
        exact hc
      · rw [hπl, hyc, min_eq_right (hμ v (Fin.le_last _))]
        exact ha j
      · rw [hπc, hyl, min_eq_left (hμ v (Fin.le_last _))]
        exact hb i
      · rw [hπc, hyc]
        exact hπ'N v hvN i j

end AbsoluteValue

end Core

theorem LinearIndependent.apply_of_span_eq_top {K V κ : Type*} [Field K] [AddCommGroup V]
    [Module K V] {l : κ → Dual K V} (hl : LinearIndependent K l) {n : ℕ} {x : Fin n → V}
    (hx : Submodule.span K (Set.range x) = ⊤) : LinearIndependent K fun k j ↦ l k (x j) := by
  set Φ : Dual K V →ₗ[K] (Fin n → K) := LinearMap.pi fun j ↦ Dual.eval K V (x j) with hΦ
  have hker : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro φ hφ
    exact LinearMap.ext_on_range hx fun j ↦ by simpa [hΦ] using congrFun hφ j
  exact hl.map' Φ hker

namespace NumberField

variable (K : Type*) [Field K] [NumberField K] (ι : Type*) [Fintype ι]

theorem exists_evertse : ∃ C : ℝ, 0 < C ∧
    C = evertseConst (finrank ℚ K * reducedBasisBound K) (Fintype.card ι) ∧
    ∀ (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)),
    (∀ w : InfinitePlace K, LinearIndependent K (L w.1)) →
    (∀ v ∈ Sfin, LinearIndependent K (L v.1)) →
    ∀ (x : Fin (Fintype.card ι) → ι → K), LinearIndependent K x →
    ∀ (μ : AbsoluteValue K ℝ → Fin (Fintype.card ι) → ℝ) (ν : AbsoluteValue K ℝ → ι → ℝ),
    (∀ v, Monotone (μ v)) → (∀ v i, 0 < ν v i) →
    (∀ (w : InfinitePlace K) i j, w (L w.1 i (x j)) ≤ ν w.1 i * μ w.1 j) →
    (∀ v ∈ Sfin, ∀ i j, v (L v.1 i (x j)) ≤ ν v.1 i * μ v.1 j) →
    ∃ ξ : Fin (Fintype.card ι) → Fin (Fintype.card ι) → K,
      (∀ i j, ∀ v : FinitePlace K, v ∉ Sfin → v (ξ i j) ≤ 1) ∧
      ∃ π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι,
        (∀ (w : InfinitePlace K) i j,
          w (L w.1 (π w.1 i) (x j + ∑ l ∈ Finset.Iio j, ξ j l • x l)) ≤
            C * ν w.1 (π w.1 i) * min (μ w.1 i) (μ w.1 j)) ∧
        ∀ v ∈ Sfin, ∀ i j,
          v (L v.1 (π v.1 i) (x j + ∑ l ∈ Finset.Iio j, ξ j l • x l)) ≤
            ν v.1 (π v.1 i) * min (μ v.1 i) (μ v.1 j) := by
  classical
  set A : ℝ := finrank ℚ K * reducedBasisBound K with hAdef
  have hA : 0 ≤ A := by rw [hAdef, reducedBasisBound]; positivity
  have happ := exists_forall_apply_add_le (K := K)
  obtain ⟨C, hC, hCeq, hcore⟩ :=
    AbsoluteValue.exists_evertse_of_approx (K := K) (E := ι → K) hA (Fintype.card ι)
  refine ⟨C, hC, hCeq, fun Sfin L hLInf hLFin x hx μ ν hμ hν hInf hFin ↦ ?_⟩
  set e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm with he

  let R : Subring K :=
    { carrier := {z | ∀ v : FinitePlace K, v ∉ Sfin → v z ≤ 1}
      mul_mem' := fun {a b} ha hb v hv ↦ by
        rw [map_mul]
        calc v a * v b ≤ 1 * 1 := mul_le_mul (ha v hv) (hb v hv) (apply_nonneg _ _) zero_le_one
          _ = 1 := one_mul 1
      one_mem' := fun v _ ↦ by rw [map_one]
      add_mem' := fun {a b} ha hb v hv ↦ (v.add_le a b).trans (max_le (ha v hv) (hb v hv))
      zero_mem' := fun v _ ↦ by rw [map_zero]; exact zero_le_one
      neg_mem' := fun {a} ha v hv ↦ by
        rw [FinitePlace.coe_apply, AbsoluteValue.map_neg, ← FinitePlace.coe_apply]
        exact ha v hv }
  set P : Set (AbsoluteValue K ℝ) := Set.range fun w : InfinitePlace K ↦ w.1 with hP
  set N : Set (AbsoluteValue K ℝ) := (fun v : FinitePlace K ↦ v.1) '' (Sfin : Set _) with hN
  have hNna : ∀ v ∈ N, IsNonarchimedean v := by
    rintro _ ⟨u, -, rfl⟩ a b
    exact u.add_le a b
  have happrox : ∀ γ : AbsoluteValue K ℝ → K, ∃ ξ ∈ R, (∀ v ∈ P, v (ξ + γ v) ≤ A) ∧
      ∀ v ∈ N, v (ξ + γ v) ≤ 1 := by
    intro γ
    obtain ⟨ξ, h1, h2, h3⟩ := happ Sfin γ
    refine ⟨ξ, h1, ?_, ?_⟩
    · rintro _ ⟨w, rfl⟩
      exact h3 w
    · rintro _ ⟨u, hu, rfl⟩
      exact h2 u hu
  have hspan : Submodule.span K (Set.range x) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hx]; simp)
  have hrows : ∀ v ∈ P ∪ N, LinearIndependent K fun k j ↦ L v (e k) (x j) := by
    rintro _ (⟨w, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ((hLInf w).comp e e.injective).apply_of_span_eq_top hspan
    · exact ((hLFin u hu).comp e e.injective).apply_of_span_eq_top hspan
  have hbd : ∀ v ∈ P ∪ N, ∀ k j, v (L v (e k) (x j)) ≤ ν v (e k) * μ v j := by
    rintro _ (⟨w, rfl⟩ | ⟨u, hu, rfl⟩) k j
    · exact hInf w (e k) j
    · exact hFin u hu (e k) j
  obtain ⟨y, hyx, -, π, hπP, hπN⟩ := hcore R P N hNna happrox x (fun v k ↦ L v (e k)) μ
    (fun v k ↦ ν v (e k)) hrows hμ (fun v k ↦ hν v _) hbd

  have hcoef : ∀ j, ∃ c : Fin (Fintype.card ι) → K,
      (∀ l, ∀ v : FinitePlace K, v ∉ Sfin → v (c l) ≤ 1) ∧
        y j = x j + ∑ l ∈ Finset.Iio j, c l • x l := by
    intro j
    obtain ⟨f, hf, hfx⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 (hyx j)
    refine ⟨fun l ↦ (f l : K), fun l ↦ (f l).2, ?_⟩
    have hsum : ∑ l ∈ Finset.Iio j, (f l : K) • x l = ∑ l, (f l : K) • x l :=
      Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ by
        rw [(Finsupp.mem_supported' R f).1 hf l (by simpa using hl)]
        simp
    rw [hsum, ← sub_eq_iff_eq_add', ← hfx, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ _ (by simp)]
    rfl
  choose ξ hξ hyξ using hcoef
  refine ⟨ξ, fun i j v hv ↦ hξ i j v hv, fun v ↦ (π v).trans e, fun w i j ↦ ?_,
    fun v hv i j ↦ ?_⟩
  · rw [← hyξ j]
    exact hπP w.1 ⟨w, rfl⟩ i j
  · rw [← hyξ j]
    exact hπN v.1 ⟨v, hv, rfl⟩ i j

end NumberField

section Tests

open NumberField

private def form2_STV99 (a b : ℚ) : Dual ℚ (Fin 2 → ℚ) := a • LinearMap.proj 0 + b • LinearMap.proj 1

private def basis2_STV99 : Fin (Fintype.card (Fin 2)) → Fin 2 → ℚ := ![![1, 0], ![0, 1]]

private theorem basis2_zero_STV99 : basis2_STV99 0 = ![1, 0] := rfl

private theorem basis2_one_STV99 : basis2_STV99 1 = ![0, 1] := rfl

end Tests

end

end SubspaceVendoredSource99

/- Upstream proof source: DiophantineApproximation.WedgeDomain; private names suffixed STV100. -/
section SubspaceVendoredSource100

@[expose] public section

open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace exteriorPower

open scoped Pointwise

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [NumberField K] in

theorem InfinitePlace.not_isNonarchimedean (w : InfinitePlace K) : ¬ IsNonarchimedean w.1 := by
  intro h
  have h2 := h 1 1
  have : w.1 (1 + 1) = 2 := by
    have := w.map_natCast 2
    rw [Nat.cast_ofNat, Nat.cast_ofNat] at this
    rw [one_add_one_eq_two]
    exact this
  rw [this, map_one, max_self] at h2
  norm_num at h2

omit [NumberField K] [LinearOrder ι] in

theorem linearIndependent_add_sum_smul {x : Fin (Fintype.card ι) → ι → K}
    (hx : LinearIndependent K x) (ξ : Fin (Fintype.card ι) → Fin (Fintype.card ι) → K) :
    LinearIndependent K fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l := by
  set y := fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l
  have hmem : ∀ n, ∀ j : Fin (Fintype.card ι), (j : ℕ) < n →
      x j ∈ Submodule.span K (Set.range y) := by
    intro n
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      intro j hj
      have hxj : x j = y j - ∑ l ∈ Finset.Iio j, ξ j l • x l := by simp [y]
      rw [hxj]
      refine Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩)
        (Submodule.sum_mem _ fun l hl ↦ ?_)
      exact Submodule.smul_mem _ _ (ih l (by rw [Finset.mem_Iio] at hl; omega))
  have hsp : Submodule.span K (Set.range x) = ⊤ :=
    hx.span_eq_top_of_card_eq_finrank' (by simp)
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
  rw [← hsp, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact hmem _ j (Nat.lt_succ_self _)

open scoped Classical in

noncomputable def wedgeExponent (c : AbsoluteValue K ℝ → ι → ℝ)
    (π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι) (μ : ℕ → ℝ) (C Q : ℝ) (k p : ℕ)
    (v : AbsoluteValue K ℝ) (T : Set.powersetCard ι p) : ℝ :=
  ∑ t ∈ (T : Finset ι), c v t + if IsNonarchimedean v then 0 else Real.logb Q
    (C * (∏ t ∈ (T : Finset ι), μ ((π v).symm t)) *
      if ∀ t ∈ (T : Finset ι), k ≤ ((π v).symm t : ℕ) then μ (k - 1) / μ k else 1)

section Exponent

variable {c : AbsoluteValue K ℝ → ι → ℝ} {π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι}
  {μ : ℕ → ℝ} {C Q : ℝ} {k p : ℕ}

end Exponent

private theorem prod_min_le_STV100 {N k p : ℕ} {μ : ℕ → ℝ} (hμm : MonotoneOn μ (Set.Iio N))
    (hμp : ∀ j < N, 0 < μ j) {i j : Fin p → ℕ} (hi : ∀ b, i b < N) (hj : ∀ b, j b < N)
    (hk : ∃ b, j b < k) (P : Prop) [Decidable P] (hP : P → ∀ b, k ≤ i b) :
    ∏ b, min (μ (i b)) (μ (j b)) ≤ (if P then μ (k - 1) / μ k else 1) * ∏ b, μ (i b) := by
  have hm0 : ∀ b, 0 ≤ min (μ (i b)) (μ (j b)) := fun b ↦
    le_min (hμp _ (hi b)).le (hμp _ (hj b)).le
  split_ifs with hPt
  · have htop := hP hPt
    obtain ⟨b₀, hb₀⟩ := hk
    have hkN : k < N := (htop b₀).trans_lt (hi b₀)
    have hk0 : 0 < μ k := hμp k hkN
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b₀),
      ← Finset.mul_prod_erase _ (fun b ↦ μ (i b)) (Finset.mem_univ b₀), ← mul_assoc]
    refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun b _ ↦ hm0 b) fun b _ ↦ min_le_left _ _)
      (Finset.prod_nonneg fun b _ ↦ hm0 b) ?_
    · calc min (μ (i b₀)) (μ (j b₀)) ≤ μ (j b₀) := min_le_right _ _
        _ ≤ μ (k - 1) := hμm (hj b₀) (by simp only [Set.mem_Iio]; omega) (by omega)
        _ = μ (k - 1) / μ k * μ k := by field_simp
        _ ≤ μ (k - 1) / μ k * μ (i b₀) := by
          refine mul_le_mul_of_nonneg_left (hμm hkN (hi b₀) (htop b₀)) ?_
          exact div_nonneg (hμp _ (by omega)).le hk0.le
    · exact mul_nonneg (div_nonneg (hμp _ (by omega)).le hk0.le) (hμp _ (hi b₀)).le
  · rw [one_mul]
    exact Finset.prod_le_prod₀ (fun b _ ↦ hm0 b) fun b _ ↦ min_le_left _ _

omit [NumberField K] in
open scoped Classical in

theorem apply_wedgeForms_plucker_le (v : AbsoluteValue K ℝ) (l : ι → Dual K (ι → K))
    (σ : Fin (Fintype.card ι) ≃ ι) {μ : ℕ → ℝ} (hμm : MonotoneOn μ (Set.Iio (Fintype.card ι)))
    (hμp : ∀ j < Fintype.card ι, 0 < μ j) {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i) {CE : ℝ} (hCE : 0 < CE)
    {y : Fin (Fintype.card ι) → ι → K}
    (hy : ∀ i j, v (l (σ i) (y j)) ≤ CE * ν (σ i) * min (μ i) (μ j)) {k p : ℕ}
    (J : Set.powersetCard (Fin (Fintype.card ι)) p) (hJ : ∃ j ∈ J, (j : ℕ) < k)
    (T : Set.powersetCard ι p) :
    v (wedgeForms l p T (plucker p (y ∘ Set.powersetCard.ofFinEmbEquiv.symm J))) ≤
      (Fintype.card ι).factorial * max 1 CE ^ Fintype.card ι * ((∏ t ∈ (T : Finset ι), ν t) *
        ((if ∀ t ∈ (T : Finset ι), k ≤ (σ.symm t : ℕ) then μ (k - 1) / μ k else 1) *
          ∏ t ∈ (T : Finset ι), μ (σ.symm t))) := by
  set eJ := Set.powersetCard.ofFinEmbEquiv.symm J with heJ
  set eT := Set.powersetCard.ofFinEmbEquiv.symm T with heT
  obtain ⟨j₀, hj₀J, hj₀k⟩ := hJ
  obtain ⟨b₀, hb₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J j₀).2 hj₀J
  have hbJ : ∃ b, ((eJ b : Fin (Fintype.card ι)) : ℕ) < k := ⟨b₀, by rw [heJ, hb₀]; exact hj₀k⟩
  have hpN : p ≤ Fintype.card ι := by
    have := Finset.card_le_univ (J : Finset (Fin (Fintype.card ι)))
    rwa [Set.powersetCard.card_eq, Fintype.card_fin] at this

  have hperm : ∀ (τ : Equiv.Perm (Fin p)) (g : ι → ℝ),
      ∏ b, g (eT (τ b)) = ∏ t ∈ (T : Finset ι), g t :=
    fun τ g ↦ (Equiv.prod_comp τ fun a ↦ g (eT a)).trans
      (Set.powersetCard.prod_comp_ofFinEmbEquiv_symm T g)
  set P : Prop := ∀ t ∈ (T : Finset ι), k ≤ (σ.symm t : ℕ) with hPdef
  have hρ : 0 ≤ if P then μ (k - 1) / μ k else 1 := by
    split_ifs with hP
    · obtain ⟨a, -⟩ : ∃ a : Fin p, True := ⟨⟨0, by have := b₀.2; omega⟩, trivial⟩
      have hk := hP (eT a) ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T _).1
        ⟨a, rfl⟩)
      have hkN := (σ.symm (eT a)).2
      exact (div_pos (hμp _ (by omega)) (hμp _ (by omega))).le
    · exact zero_le_one
  have hμT : 0 ≤ ∏ t ∈ (T : Finset ι), μ (σ.symm t) :=
    Finset.prod_nonneg fun t _ ↦ (hμp _ (σ.symm t).2).le
  have hνT : 0 ≤ ∏ t ∈ (T : Finset ι), ν t := Finset.prod_nonneg fun t _ ↦ hν t
  rw [wedgeForms_plucker]
  have hterm : ∀ τ : Equiv.Perm (Fin p),
      ∏ b, v ((Matrix.of fun a b ↦ l (eT a) ((y ∘ eJ) b)) (τ b) b) ≤
        max 1 CE ^ p * ((∏ t ∈ (T : Finset ι), ν t) *
          ((if P then μ (k - 1) / μ k else 1) * ∏ t ∈ (T : Finset ι), μ (σ.symm t))) := by
    intro τ
    have hb : ∀ b, v ((Matrix.of fun a b ↦ l (eT a) ((y ∘ eJ) b)) (τ b) b) ≤
        CE * ν (eT (τ b)) * min (μ (σ.symm (eT (τ b)))) (μ (eJ b)) := by
      intro b
      have h := hy (σ.symm (eT (τ b))) (eJ b)
      rw [Equiv.apply_symm_apply] at h
      exact h
    refine (Finset.prod_le_prod₀ (fun b _ ↦ v.nonneg _) fun b _ ↦ hb b).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hperm τ ν, ← hperm τ fun t ↦ μ (σ.symm t)]
    have hmin := prod_min_le_STV100 (N := Fintype.card ι) hμm hμp
      (i := fun b ↦ ((σ.symm (eT (τ b)) : Fin (Fintype.card ι)) : ℕ))
      (j := fun b ↦ ((eJ b : Fin (Fintype.card ι)) : ℕ)) (fun b ↦ Fin.is_lt _)
      (fun b ↦ Fin.is_lt _) hbJ P fun hP b ↦
        hP _ ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T _).1 ⟨τ b, rfl⟩)
    calc CE ^ p * (∏ t ∈ (T : Finset ι), ν t) * ∏ b, min (μ (σ.symm (eT (τ b)))) (μ (eJ b))
        ≤ CE ^ p * (∏ t ∈ (T : Finset ι), ν t) * ((if P then μ (k - 1) / μ k else 1) *
            ∏ b, μ (σ.symm (eT (τ b)))) :=
          mul_le_mul_of_nonneg_left hmin (mul_nonneg (by positivity) hνT)
      _ ≤ max 1 CE ^ p * ((∏ t ∈ (T : Finset ι), ν t) *
            ((if P then μ (k - 1) / μ k else 1) * ∏ b, μ (σ.symm (eT (τ b))))) := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hCE.le (le_max_right _ _) _) ?_
          rw [hperm τ fun t ↦ μ (σ.symm t)]
          positivity
  refine (v.apply_det_le _ hterm).trans ?_
  have hfac : ((p.factorial : ℕ) : ℝ) * max 1 CE ^ p ≤
      (Fintype.card ι).factorial * max 1 CE ^ Fintype.card ι := by
    gcongr
    · exact le_max_left _ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hfac (by positivity)

variable (K) in

noncomputable def pluckerConst (N : ℕ) : ℝ :=
  N.factorial * max 1 (evertseConst (finrank ℚ K * reducedBasisBound K) N) ^ N

open scoped Classical in

theorem prod_ite_topBlock (σ : Fin (Fintype.card ι) ≃ ι) {k p : ℕ}
    (h : k + p = Fintype.card ι) (r : ℝ) :
    ∏ T : Set.powersetCard ι p,
      (if ∀ t ∈ (T : Finset ι), k ≤ (σ.symm t : ℕ) then r else 1) = r := by
  set T₀ := Set.powersetCard.map p σ.toEmbedding (topBlock h) with hT₀
  have hT : ∀ T : Set.powersetCard ι p, (∀ t ∈ (T : Finset ι), k ≤ (σ.symm t : ℕ)) ↔ T = T₀ := by
    intro T
    constructor
    · intro hT
      refine Set.powersetCard.eq_iff_subset.2 fun t ht ↦ ?_
      exact (Set.powersetCard.mem_map_iff_mem_range p σ.toEmbedding (topBlock h) t).2
        ⟨σ.symm t, (mem_topBlock h).2 (hT t ht), by simp⟩
    · rintro rfl t ht
      obtain ⟨j, hj, rfl⟩ := (Set.powersetCard.mem_map_iff_mem_range p σ.toEmbedding _ t).1 ht
      simpa using (mem_topBlock h).1 hj
  simp [hT]

omit [LinearOrder ι] in

theorem prod_symm_eq_prod_range (σ : Fin (Fintype.card ι) ≃ ι) (μ : ℕ → ℝ) :
    ∏ t, μ (σ.symm t) = ∏ j ∈ Finset.range (Fintype.card ι), μ j := by
  rw [Equiv.prod_comp σ.symm (fun j ↦ μ j), Fin.prod_univ_eq_prod_range]

omit [LinearOrder ι] in
open scoped Classical in

theorem rpow_approxWeight_le_of_eq {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ)
    {C Q : ℝ} {k p : ℕ} (hQ : 1 < Q) (hC : 0 < C) (h : k + p = Fintype.card ι) (hp : 0 < p)
    {c' : AbsoluteValue K ℝ → Set.powersetCard ι p → ℝ}
    (hwt : Q ^ approxWeight Sfin c' =
      Q ^ ((Fintype.card ι - 1).choose (p - 1) * approxWeight Sfin c) *
        (C ^ Fintype.card (Set.powersetCard ι p) *
          (∏ j ∈ Finset.range (Fintype.card ι),
            successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) j) ^
              (Fintype.card ι - 1).choose (p - 1) *
            (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (k - 1) /
              successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k)) ^
          finrank ℚ K) :
    Q ^ approxWeight Sfin c' ≤
      C ^ (Fintype.card (Set.powersetCard ι p) * finrank ℚ K) *
        (2 ^ (finrank ℚ K * Fintype.card ι) *
          (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι) /
            approxConst Sfin L) ^ (Fintype.card ι - 1).choose (p - 1) *
        (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (k - 1) /
          successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k) ^ finrank ℚ K := by
  have hQ0 : 0 < Q := by linarith
  set M := Fintype.card (Set.powersetCard ι p) with hM
  set e := (Fintype.card ι - 1).choose (p - 1) with he
  set d := finrank ℚ K with hd
  set a₂ : ℝ := 2 ^ (d * Fintype.card ι) *
    (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι) /
      approxConst Sfin L with ha₂
  set lam := successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) with hlam
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  have hB₂ : (interior (approxBody L c Q)).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
  have hlampos : ∀ j < Fintype.card ι, 0 < lam j := fun j hj ↦
    successiveMinimum_pos _ (convex_approxBody L c Q) (fun x hx ↦ neg_mem_approxBody hx) hB₂
      (isBounded_approxBody hLInf c Q) hj
  have hup := prod_successiveMinimum_approx_le hLInf hLFin c hQ0
  set Pr := ∏ j ∈ Finset.range (Fintype.card ι), lam j with hPr
  set r := lam (k - 1) / lam k with hr
  have hr0 : 0 < r := div_pos (hlampos _ (by omega)) (hlampos _ (by omega))
  have hPr0 : 0 < Pr := Finset.prod_pos fun j hj ↦ hlampos j (Finset.mem_range.1 hj)
  have hQw : Q ^ ((e : ℝ) * approxWeight Sfin c) * (Q ^ (-approxWeight Sfin c)) ^ e = 1 := by
    rw [← Real.rpow_mul_natCast hQ0.le, ← Real.rpow_add hQ0]
    ring_nf
    exact Real.rpow_zero Q
  have hPre : (Pr ^ d) ^ e ≤ (a₂ * Q ^ (-approxWeight Sfin c)) ^ e :=
    pow_le_pow_left₀ (by positivity) hup e
  rw [hwt, mul_pow, mul_pow, pow_right_comm Pr e d, pow_mul C M d]
  calc Q ^ ((e : ℝ) * approxWeight Sfin c) * ((C ^ M) ^ d * (Pr ^ d) ^ e * r ^ d)
      ≤ Q ^ ((e : ℝ) * approxWeight Sfin c) * ((C ^ M) ^ d *
          (a₂ * Q ^ (-approxWeight Sfin c)) ^ e * r ^ d) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPre (by positivity)) (by positivity)) (by positivity)
    _ = (C ^ M) ^ d * a₂ ^ e * r ^ d *
          (Q ^ ((e : ℝ) * approxWeight Sfin c) * (Q ^ (-approxWeight Sfin c)) ^ e) := by ring
    _ = (C ^ M) ^ d * a₂ ^ e * r ^ d := by rw [hQw, mul_one]

omit [NumberField K] [Fintype ι] [LinearOrder ι] in

private theorem prod_Ico_div_STV100 {μ : ℕ → ℝ} {R N : ℕ} (hR : 0 < R) (hμ : ∀ j < N, 0 < μ j) :
    ∀ n, R + n ≤ N → ∏ k ∈ Finset.Ico R (R + n), μ (k - 1) / μ k = μ (R - 1) / μ (R + n - 1) := by
  intro n
  induction n with
  | zero =>
    intro h
    rw [add_zero, Finset.Ico_self, Finset.prod_empty, div_self (hμ _ (by omega)).ne']
  | succ n ih =>
    intro h
    rw [← add_assoc, Finset.prod_Ico_succ_top (by omega), ih (by omega),
      show R + n + 1 - 1 = R + n by omega]
    have h1 := hμ (R + n - 1) (by omega)
    have h2 := hμ (R + n) (by omega)
    field_simp

omit [NumberField K] [Fintype ι] [LinearOrder ι] in

theorem exists_div_pow_le_inv {μ : ℕ → ℝ} {R N : ℕ} (hR : 0 < R) (hRN : R < N)
    (hμ : ∀ j < N, 0 < μ j) (hR1 : μ (R - 1) ≤ 1) :
    ∃ k, R ≤ k ∧ k < N ∧ (μ (k - 1) / μ k) ^ (N - R) ≤ (μ (N - 1))⁻¹ := by
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.Ico R N) (fun k ↦ μ (k - 1) / μ k)
    ⟨R, Finset.mem_Ico.2 ⟨le_rfl, hRN⟩⟩
  obtain ⟨hRk, hkN⟩ := Finset.mem_Ico.1 hk
  refine ⟨k, hRk, hkN, ?_⟩
  have hpos : ∀ j ∈ Finset.Ico R N, 0 < μ (j - 1) / μ j := fun j hj ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
    exact div_pos (hμ _ (by omega)) (hμ _ h2)
  calc (μ (k - 1) / μ k) ^ (N - R) = ∏ _j ∈ Finset.Ico R N, μ (k - 1) / μ k := by
        rw [Finset.prod_const, Nat.card_Ico]
    _ ≤ ∏ j ∈ Finset.Ico R N, μ (j - 1) / μ j :=
        Finset.prod_le_prod₀ (fun _ _ ↦ (hpos k hk).le) fun j hj ↦ hmin j hj
    _ = μ (R - 1) / μ (N - 1) := by
        have := prod_Ico_div_STV100 hR hμ (N - R) (by omega)
        rwa [show R + (N - R) = N by omega] at this
    _ ≤ (μ (N - 1))⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_pos.2 (hμ _ (by omega))).le hR1

end NumberField

section Tests

private noncomputable def minima4_STV100 (j : ℕ) : ℝ := if j = 0 then 1 / 2 else if j = 3 then 8 else 2

private noncomputable def minima2_STV100 (j : ℕ) : ℝ := if j = 0 then 4 else 8

end Tests

end

end SubspaceVendoredSource100

/- Upstream proof source: DiophantineApproximation.SubspaceNormal; private names suffixed STV101. -/
section SubspaceVendoredSource101

@[expose] public section

noncomputable section

open Finset Module exteriorPower Matrix

namespace Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem exists_linearIndependent_fin {s : Set V} {n : ℕ} (hs : finrank K (span K s) = n) :
    ∃ y : Fin n → V, (∀ j, y j ∈ s) ∧ LinearIndependent K y ∧
      span K (Set.range y) = span K s := by
  classical
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent K s
  have hrange : Set.range ((↑) : b → V) = b := Subtype.range_coe
  have hfin : Fintype b := by
    have : FiniteDimensional K (span K (Set.range ((↑) : b → V))) := inferInstance
    exact (hbli.setFinite).fintype
  have hcard : Fintype.card b = n := by
    have hbas : Basis b K (span K (Set.range ((↑) : b → V))) := Basis.span hbli
    have hfr := finrank_eq_card_basis hbas
    rw [hrange] at hfr
    rw [← hs, ← hbspan, hfr]
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hcard
  have hr : Set.range (fun j ↦ ((e.symm j : b) : V)) = b := by
    rw [show (fun j ↦ ((e.symm j : b) : V)) = Subtype.val ∘ e.symm from rfl,
      Set.range_comp, e.symm.range_eq_univ, Set.image_univ, hrange]
  exact ⟨fun j ↦ ((e.symm j : b) : V), fun j ↦ hbsub (e.symm j).2,
    hbli.comp _ e.symm.injective, by rw [hr]; exact hbspan⟩

end Submodule

namespace Set.powersetCard

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

def omitOne (hlk : 1 + n = Fintype.card ι) (k : ι) : Set.powersetCard ι n :=
  (Set.powersetCard.compl hlk).symm (Set.powersetCard.ofSingleton k)

theorem compl_omitOne (hlk : 1 + n = Fintype.card ι) (k : ι) :
    Set.powersetCard.compl hlk (omitOne hlk k) = Set.powersetCard.ofSingleton k :=
  Equiv.apply_symm_apply _ _

@[simp]
theorem coe_omitOne (hlk : 1 + n = Fintype.card ι) (k : ι) :
    ((omitOne hlk k : Set.powersetCard ι n) : Finset ι) = ({k}ᶜ : Finset ι) := rfl

end Set.powersetCard

namespace exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ}

theorem plucker_pi_apply (l : ι → Dual K (ι → K)) (y : Fin n → ι → K)
    (s : Set.powersetCard ι n) :
    plucker n (fun j i ↦ l i (y j)) s = wedgeForms l n s (plucker n y) := by
  rw [plucker_apply, wedgeForms_plucker, ← Matrix.det_transpose]
  rfl

def wedgeFormCoeff (l : ι → Dual K (ι → K)) (n : ℕ) (s : Set.powersetCard ι n) :
    Set.powersetCard ι n → K :=
  plucker n fun a j ↦ l (Set.powersetCard.ofFinEmbEquiv.symm s a) (Pi.basisFun K ι j)

theorem wedgeForms_eq_sum (l : ι → Dual K (ι → K)) (n : ℕ) (s : Set.powersetCard ι n)
    (z : Set.powersetCard ι n → K) :
    wedgeForms l n s z = ∑ t, wedgeFormCoeff l n s t * z t :=
  wedgeForm_apply n _ z

theorem wedgeCoeff_ne_zero {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l)
    (s : Set.powersetCard ι n) : wedgeFormCoeff l n s ≠ 0 := by
  intro h
  refine (linearIndependent_wedgeForms hl n).ne_zero s (LinearMap.ext fun z ↦ ?_)
  rw [wedgeForms_eq_sum]
  simp [show ∀ t, wedgeFormCoeff l n s t = 0 from fun t ↦ congrFun h t]

theorem apply_plucker_pi_le (v : AbsoluteValue K ℝ) (l : ι → Dual K (ι → K))
    (y : Fin n → ι → K) {b : ι → ℝ} (hb : ∀ i j, v (l i (y j)) ≤ b i)
    (s : Set.powersetCard ι n) :
    v (plucker n (fun j i ↦ l i (y j)) s)
      ≤ n.factorial * ∏ i ∈ (s : Finset ι), b i := by
  rw [plucker_apply]
  refine AbsoluteValue.apply_det_le v _ fun σ ↦ ?_
  rw [← Set.powersetCard.prod_comp_ofFinEmbEquiv_symm s b]
  exact Finset.prod_le_prod₀ (fun a _ ↦ v.nonneg _) fun a _ ↦ hb _ _

theorem apply_plucker_le (v : AbsoluteValue K ℝ) (y : Fin n → ι → K) {b : ι → ℝ}
    (hb : ∀ i j, v (y j i) ≤ b i) (s : Set.powersetCard ι n) :
    v (plucker n y s) ≤ n.factorial * ∏ i ∈ (s : Finset ι), b i := by
  rw [plucker_apply]
  refine AbsoluteValue.apply_det_le v _ fun σ ↦ ?_
  rw [← Set.powersetCard.prod_comp_ofFinEmbEquiv_symm s b]
  exact Finset.prod_le_prod₀ (fun a _ ↦ v.nonneg _) fun a _ ↦ hb _ _

theorem apply_plucker_pi_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (l : ι → Dual K (ι → K)) (y : Fin n → ι → K) {b : ι → ℝ} (hb0 : ∀ i, 0 ≤ b i)
    (hb : ∀ i j, v (l i (y j)) ≤ b i) (s : Set.powersetCard ι n) :
    v (plucker n (fun j i ↦ l i (y j)) s) ≤ ∏ i ∈ (s : Finset ι), b i := by
  rw [plucker_apply]
  refine AbsoluteValue.apply_det_le_of_isNonarchimedean hv _
    (Finset.prod_nonneg fun i _ ↦ hb0 i) fun σ ↦ ?_
  rw [← Set.powersetCard.prod_comp_ofFinEmbEquiv_symm s b]
  exact Finset.prod_le_prod₀ (fun a _ ↦ v.nonneg _) fun a _ ↦ hb _ _

end exteriorPower

namespace Submodule

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ}

theorem exists_normal {V : Submodule K (ι → K)} {y : Fin n → ι → K}
    (hy : LinearIndependent K y) (hVy : span K (Set.range y) = V)
    (hlk : 1 + n = Fintype.card ι) :
    ∃ ζ : ι → K, ζ ≠ 0 ∧ (∀ x, x ∈ V ↔ ζ ⬝ᵥ x = 0) ∧
      ∀ k : ι, (plucker n y (Set.powersetCard.omitOne hlk k) = 0 ↔ ζ k = 0) := by
  have hV : finrank K V = n := by
    rw [← hVy]
    exact (finrank_span_eq_card hy).trans (Fintype.card_fin n)
  obtain ⟨v, w, c, hc, hv, hw, hspanv, hspanw, hpl⟩ :=
    exists_plucker_eq_plucker_compl V hV hlk
  refine ⟨w 0, hw.ne_zero 0, ?_, ?_⟩
  · 
    have hmem : ∀ x ∈ V, w 0 ⬝ᵥ x = 0 := by
      intro x hx
      have hz : w 0 ∈ V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap := by
        rw [← hspanw]; exact subset_span ⟨0, rfl⟩
      rw [mem_comap_piEquiv_dualAnnihilator] at hz
      rw [dotProduct_comm]
      exact hz x hx
    have hf0 : Module.piEquiv ι K K (w 0) ≠ 0 := by
      simpa using (Module.piEquiv ι K K).map_eq_zero_iff.not.mpr (hw.ne_zero 0)
    have hle : V ≤ LinearMap.ker (Module.piEquiv ι K K (w 0)) := by
      intro x hx
      simp only [LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul]
      have := hmem x hx
      rw [dotProduct_comm] at this
      simpa [dotProduct] using this
    have hlt : finrank K (LinearMap.ker (Module.piEquiv ι K K (w 0))) < Fintype.card ι := by
      have := Submodule.finrank_lt (K := K) (V := ι → K)
        (s := LinearMap.ker (Module.piEquiv ι K K (w 0))) (by rwa [Ne, LinearMap.ker_eq_top])
      rwa [finrank_fintype_fun_eq_card] at this
    have heq : V = LinearMap.ker (Module.piEquiv ι K K (w 0)) :=
      Submodule.eq_of_le_of_finrank_le hle (by rw [hV]; omega)
    intro x
    rw [heq]
    simp only [LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul]
    rw [dotProduct_comm]
    simp [dotProduct]
  · intro k
    have h1 : finrank K (span K (Set.range y)) = n := by rw [hVy]; exact hV
    have h2 : finrank K (span K (Set.range v)) = n := by rw [hspanv]; exact hV
    have hpt : Projectivization.mk K (plucker n y) (plucker_ne_zero hy)
        = Projectivization.mk K (plucker n v) (plucker_ne_zero hv) := by
      rw [← pluckerPoint_span_range hy h1, ← pluckerPoint_span_range hv h2]
      exact pluckerPoint_congr (hVy.trans hspanv.symm) h1 h2
    obtain ⟨lam, hlam⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 hpt
    have hlam0 : lam ≠ 0 := by
      rintro rfl
      exact plucker_ne_zero hy (by simpa using hlam.symm)
    have hw' : w = ![w 0] := by
      funext i
      fin_cases i
      rfl
    have hpw : plucker 1 w (Set.powersetCard.ofSingleton k) = w 0 k := by
      rw [hw']
      exact plucker_one_ofSingleton (w 0) k
    have hvk := hpl (Set.powersetCard.omitOne hlk k)
    rw [Set.powersetCard.compl_omitOne, hpw] at hvk
    have hyk : plucker n y (Set.powersetCard.omitOne hlk k)
        = lam * plucker n v (Set.powersetCard.omitOne hlk k) := by
      rw [← hlam]
      rfl
    rw [hyk]
    rcases hvk with h | h <;> rw [h] <;>
      simp [hlam0, hc]

end Submodule

end

end

end SubspaceVendoredSource101

/- Upstream proof source: DiophantineApproximation.LinearFormValue; private names suffixed STV102. -/
section SubspaceVendoredSource102

@[expose] public section

noncomputable section

open Finset Real Height

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

section FiniteSupport

variable {ι : Type*} [Finite ι]

theorem prod_le_finprod_of_one_le {α : Type*} {f : α → ℝ} (s : Finset α) (hf : ∀ a, 1 ≤ f a)
    (hfin : Function.HasFiniteMulSupport f) : ∏ a ∈ s, f a ≤ ∏ᶠ a, f a := by
  have h1 : Function.HasFiniteMulSupport ((s : Set α).mulIndicator f) := by
    refine Set.Finite.subset s.finite_toSet fun a ha ↦ ?_
    simp only [Function.mem_mulSupport, Set.mulIndicator_apply_ne_one] at ha
    exact ha.1
  have h2 : (∏ᶠ a, (s : Set α).mulIndicator f a) = ∏ a ∈ s, f a := by
    rw [← finprod_mem_def, finprod_mem_coe_finset]
  rw [← h2]
  exact finprod_le_finprod₀ h1
    (fun a ↦ le_trans zero_le_one (Set.one_le_mulIndicator (fun b _ ↦ hf b) a)) hfin
    (Set.mulIndicator_le_self' fun b _ ↦ hf b)

theorem finprod_le_prod_of_le_one_outside {α : Type*} {f : α → ℝ} (s : Finset α)
    (hf0 : ∀ a, 0 ≤ f a) (hf : ∀ a ∉ s, f a ≤ 1) (hfin : Function.HasFiniteMulSupport f) :
    ∏ᶠ a, f a ≤ ∏ a ∈ s, f a := by
  have h1 : Function.HasFiniteMulSupport ((s : Set α).mulIndicator f) := by
    refine Set.Finite.subset s.finite_toSet fun a ha ↦ ?_
    simp only [Function.mem_mulSupport, Set.mulIndicator_apply_ne_one] at ha
    exact ha.1
  have h2 : (∏ᶠ a, (s : Set α).mulIndicator f a) = ∏ a ∈ s, f a := by
    rw [← finprod_mem_def, finprod_mem_coe_finset]
  rw [← h2]
  refine finprod_le_finprod₀ hfin hf0 h1 fun a ↦ ?_
  by_cases ha : a ∈ s
  · rw [Set.mulIndicator_of_mem (by exact_mod_cast ha)]
  · rw [Set.mulIndicator_of_notMem (by exact_mod_cast ha)]
    exact hf a ha

end FiniteSupport

section LinearForm

variable {ρ : Type*} [Finite ρ] [Nonempty ρ]

omit [Nonempty ρ] in

private theorem inv_card_le_iSup_infinite_STV102 (w : InfinitePlace K) {b : ρ → K} {t : Finset ρ}
    (ht : ∑ p ∈ t, b p = 1) : ((#t : ℝ))⁻¹ ≤ ⨆ p, w (b p) := by
  have hb : ∀ p, w (b p) ≤ ⨆ q, w (b q) := fun p ↦ Finite.le_ciSup_of_le p le_rfl
  have h1 : (1 : ℝ) ≤ ∑ p ∈ t, w (b p) := by
    calc (1 : ℝ) = w (∑ p ∈ t, b p) := by rw [ht, map_one]
      _ ≤ ∑ p ∈ t, w (b p) := w.1.sum_le _ _
  have h2 : ∑ p ∈ t, w (b p) ≤ (#t : ℝ) * ⨆ q, w (b q) := by
    calc ∑ p ∈ t, w (b p) ≤ ∑ _p ∈ t, ⨆ q, w (b q) := Finset.sum_le_sum fun p _ ↦ hb p
      _ = (#t : ℝ) * ⨆ q, w (b q) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : 0 < (#t : ℝ) := by
    rcases Finset.eq_empty_or_nonempty t with rfl | hne
    · simp at ht
    · exact_mod_cast Finset.card_pos.mpr hne
  rw [inv_le_iff_one_le_mul₀ hcard]
  linarith

private theorem one_le_iSup_finite_STV102 (w : FinitePlace K) {b : ρ → K} {t : Finset ρ}
    (ht : ∑ p ∈ t, b p = 1) : (1 : ℝ) ≤ ⨆ p, w (b p) := by
  have hb : ∀ p, w (b p) ≤ ⨆ q, w (b q) := fun p ↦ Finite.le_ciSup_of_le p le_rfl
  have key : w (∑ p ∈ t, b p) ≤ ⨆ q, w (b q) := by
    refine Finset.sum_induction b (fun y ↦ w y ≤ ⨆ q, w (b q))
      (fun a c ha hc ↦ (w.add_le a c).trans (max_le ha hc)) ?_ (fun p _ ↦ hb p)
    have : (0 : ℝ) ≤ ⨆ q, w (b q) := le_trans (w.1.nonneg _) (hb Classical.ofNonempty)
    simpa using this
  rw [ht, map_one] at key
  exact key

private theorem normalization_STV102 {b : ρ → K} {t : Finset ρ} (hD : ∑ p ∈ t, b p ≠ 0) :
    (1 : ℝ) ≤ (#t : ℝ) ∧ ((∑ p ∈ t, b p)⁻¹ • b) ≠ 0 ∧
      (∑ p ∈ t, ((∑ p ∈ t, b p)⁻¹ • b) p) = 1 ∧
      Height.mulHeight ((∑ p ∈ t, b p)⁻¹ • b) = Height.mulHeight b ∧
      (∀ u : InfinitePlace K, ((#t : ℝ))⁻¹ ≤ ⨆ p, u (((∑ p ∈ t, b p)⁻¹ • b) p)) ∧
      (∀ u : FinitePlace K, (1 : ℝ) ≤ ⨆ p, u (((∑ p ∈ t, b p)⁻¹ • b) p)) ∧
      (∀ u : InfinitePlace K, (⨆ p, u (((∑ p ∈ t, b p)⁻¹ • b) p))
        = (u (∑ p ∈ t, b p))⁻¹ * ⨆ p, u (b p)) ∧
      ∀ u : FinitePlace K, (⨆ p, u (((∑ p ∈ t, b p)⁻¹ • b) p))
        = (u (∑ p ∈ t, b p))⁻¹ * ⨆ p, u (b p) := by
  have hb : b ≠ 0 := fun h ↦ hD (by simp [h])
  have hz : ((∑ p ∈ t, b p)⁻¹ • b) ≠ 0 := smul_ne_zero (inv_ne_zero hD) hb
  have hsum : (∑ p ∈ t, ((∑ p ∈ t, b p)⁻¹ • b) p) = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hD
  have hcard : (1 : ℝ) ≤ (#t : ℝ) := by
    rcases Finset.eq_empty_or_nonempty t with rfl | hne
    · simp at hsum
    · exact_mod_cast Finset.card_pos.mpr hne
  refine ⟨hcard, hz, hsum, Height.mulHeight_smul_eq_mulHeight b (inv_ne_zero hD),
    fun u ↦ inv_card_le_iSup_infinite_STV102 u hsum, fun u ↦ one_le_iSup_finite_STV102 u hsum,
    fun u ↦ ?_, fun u ↦ ?_⟩
  · have hp : ∀ p, u (((∑ p ∈ t, b p)⁻¹ • b) p) = (u (∑ p ∈ t, b p))⁻¹ * u (b p) := fun p ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    simp only [hp]
    exact (Real.mul_iSup_of_nonneg (by positivity) _).symm
  · have hp : ∀ p, u (((∑ p ∈ t, b p)⁻¹ • b) p) = (u (∑ p ∈ t, b p))⁻¹ * u (b p) := fun p ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    simp only [hp]
    exact (Real.mul_iSup_of_nonneg (by positivity) _).symm

omit [Nonempty ρ] in

private theorem bound_of_local_lower_STV102 {z : ρ → K} (hz : z ≠ 0) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hinf : ∀ u : InfinitePlace K, c ≤ ⨆ p, u (z p))
    (hfin : ∀ u : FinitePlace K, (1 : ℝ) ≤ ⨆ p, u (z p)) :
    (∀ w : InfinitePlace K,
        (⨆ p, w (z p)) ^ w.mult ≤ (c⁻¹) ^ Height.totalWeight K * Height.mulHeight z) ∧
      ∀ w : FinitePlace K,
        (⨆ p, w (z p)) ≤ (c⁻¹) ^ Height.totalWeight K * Height.mulHeight z := by
  classical
  have hHeq : Height.mulHeight z
      = (∏ u : InfinitePlace K, (⨆ p, u (z p)) ^ u.mult) * ∏ᶠ u : FinitePlace K, ⨆ p, u (z p) :=
    NumberField.mulHeight_eq hz
  have hfinC : Function.HasFiniteMulSupport (fun u : FinitePlace K ↦ ⨆ p, u (z p)) :=
    FinitePlace.hasFiniteMulSupport_iSup hz
  have hcpow : (0 : ℝ) < c ^ Height.totalWeight K := pow_pos hc0 _
  have hprodC : (1 : ℝ) ≤ ∏ᶠ u : FinitePlace K, ⨆ p, u (z p) := one_le_finprod hfin
  have hsum : ∀ s : Finset (InfinitePlace K),
      c ^ (∑ u ∈ s, u.mult) ≤ ∏ u ∈ s, (⨆ p, u (z p)) ^ u.mult := by
    intro s
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun u _ ↦ pow_nonneg hc0.le _)
      fun u _ ↦ pow_le_pow_left₀ hc0.le (hinf u) _
  have htw : Height.totalWeight K = ∑ u : InfinitePlace K, u.mult :=
    NumberField.totalWeight_eq_sum_mult K
  constructor
  · intro w
    have herase : ∑ u ∈ univ.erase w, u.mult ≤ Height.totalWeight K := by
      rw [htw]
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    have hsplit : (∏ u : InfinitePlace K, (⨆ p, u (z p)) ^ u.mult)
        = (⨆ p, w (z p)) ^ w.mult * ∏ u ∈ univ.erase w, (⨆ p, u (z p)) ^ u.mult :=
      (Finset.mul_prod_erase _ _ (mem_univ w)).symm
    have hlow : c ^ Height.totalWeight K * (⨆ p, w (z p)) ^ w.mult
        ≤ ∏ u : InfinitePlace K, (⨆ p, u (z p)) ^ u.mult := by
      rw [hsplit]
      have h1 : c ^ Height.totalWeight K ≤ c ^ (∑ u ∈ univ.erase w, u.mult) :=
        pow_le_pow_of_le_one hc0.le hc1 herase
      have h2 := hsum (univ.erase w)
      have h3 : (0 : ℝ) ≤ (⨆ p, w (z p)) ^ w.mult :=
        pow_nonneg (le_trans hc0.le (hinf w)) _
      nlinarith [hcpow, h1.trans h2]
    have hfinal : c ^ Height.totalWeight K * (⨆ p, w (z p)) ^ w.mult ≤ Height.mulHeight z := by
      rw [hHeq]
      have hnn := Finset.prod_nonneg
        (fun u (_ : u ∈ (univ : Finset (InfinitePlace K))) ↦
          pow_nonneg (le_trans hc0.le (hinf u)) u.mult)
      nlinarith [hlow, hprodC, hnn]
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ hcpow, mul_comm]
    exact hfinal
  · intro w
    have hlow : c ^ Height.totalWeight K ≤ ∏ u : InfinitePlace K, (⨆ p, u (z p)) ^ u.mult := by
      have := hsum univ
      rwa [← htw] at this
    have hCw : (⨆ p, w (z p)) ≤ ∏ᶠ u : FinitePlace K, ⨆ p, u (z p) := by
      have := prod_le_finprod_of_one_le (f := fun u : FinitePlace K ↦ ⨆ p, u (z p)) {w} hfin hfinC
      simpa using this
    have hfinal : c ^ Height.totalWeight K * (⨆ p, w (z p)) ≤ Height.mulHeight z := by
      rw [hHeq]
      nlinarith [hlow, hCw, hcpow, le_trans zero_le_one (hfin w)]
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ hcpow, mul_comm]
    exact hfinal

theorem InfinitePlace.iSup_pow_mult_le_of_sum_ne_zero (w : InfinitePlace K) (b : ρ → K)
    (t : Finset ρ) (hD : ∑ p ∈ t, b p ≠ 0) :
    (⨆ p, w (b p)) ^ w.mult
      ≤ (#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b * w (∑ p ∈ t, b p) ^ w.mult := by
  obtain ⟨hcard, hz, hsum, hHeq, hinf, hfin, hscaleI, hscaleF⟩ := normalization_STV102 hD
  obtain ⟨key, -⟩ := bound_of_local_lower_STV102 hz (c := ((#t : ℝ))⁻¹)
    (by positivity) ((inv_le_one₀ (lt_of_lt_of_le zero_lt_one hcard)).mpr hcard) hinf hfin
  have hw : (0 : ℝ) < w (∑ p ∈ t, b p) := by
    simpa using (InfinitePlace.pos_iff (w := w)).mpr hD
  have hk := key w
  rw [hscaleI w, hHeq, inv_inv, mul_pow] at hk
  calc (⨆ p, w (b p)) ^ w.mult
      = ((w (∑ p ∈ t, b p))⁻¹ ^ w.mult * (⨆ p, w (b p)) ^ w.mult)
          * w (∑ p ∈ t, b p) ^ w.mult := by
        rw [mul_comm _ ((⨆ p, w (b p)) ^ w.mult), mul_assoc, ← mul_pow,
          inv_mul_cancel₀ hw.ne', one_pow, mul_one]
    _ ≤ ((#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b) * w (∑ p ∈ t, b p) ^ w.mult :=
        mul_le_mul_of_nonneg_right hk (pow_nonneg hw.le _)
    _ = (#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b * w (∑ p ∈ t, b p) ^ w.mult := rfl

theorem FinitePlace.iSup_le_of_sum_ne_zero (w : FinitePlace K) (b : ρ → K)
    (t : Finset ρ) (hD : ∑ p ∈ t, b p ≠ 0) :
    (⨆ p, w (b p)) ≤ (#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b * w (∑ p ∈ t, b p) := by
  obtain ⟨hcard, hz, hsum, hHeq, hinf, hfin, hscaleI, hscaleF⟩ := normalization_STV102 hD
  obtain ⟨-, key⟩ := bound_of_local_lower_STV102 hz (c := ((#t : ℝ))⁻¹)
    (by positivity) ((inv_le_one₀ (lt_of_lt_of_le zero_lt_one hcard)).mpr hcard) hinf hfin
  have hw : (0 : ℝ) < w (∑ p ∈ t, b p) := FinitePlace.pos_iff.mpr hD
  have hk := key w
  rw [hscaleF w, hHeq, inv_inv] at hk
  calc (⨆ p, w (b p))
      = ((w (∑ p ∈ t, b p))⁻¹ * ⨆ p, w (b p)) * w (∑ p ∈ t, b p) := by
        rw [mul_comm _ (⨆ p, w (b p)), mul_assoc, inv_mul_cancel₀ hw.ne', mul_one]
    _ ≤ ((#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b) * w (∑ p ∈ t, b p) :=
        mul_le_mul_of_nonneg_right hk hw.le
    _ = (#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b * w (∑ p ∈ t, b p) := rfl

section DotProduct

variable {σ : Type*} [Fintype σ] [Nonempty σ]

omit [Nonempty σ] in

private theorem diagonal_data_STV102 (a z : σ → K) (hD : ∑ s, a s * z s ≠ 0) :
    ∃ t : Finset (σ × σ), #t = Fintype.card σ ∧
      (∑ p ∈ t, (fun p : σ × σ ↦ a p.1 * z p.2) p) = ∑ s, a s * z s ∧
      Height.mulHeight (fun p : σ × σ ↦ a p.1 * z p.2)
        = Height.mulHeight a * Height.mulHeight z := by
  classical
  have ha : a ≠ 0 := fun h ↦ hD (by simp [h])
  have hz : z ≠ 0 := fun h ↦ hD (by simp [h])
  refine ⟨Finset.univ.image fun s ↦ (s, s), ?_, ?_, Height.mulHeight_fun_mul_eq ha hz⟩
  · rw [Finset.card_image_of_injective _ (fun s t h ↦ (Prod.mk.injEq .. ▸ h).1),
      Finset.card_univ]
  · rw [Finset.sum_image (fun s _ t _ h ↦ (Prod.mk.injEq .. ▸ h).1)]

theorem InfinitePlace.iSup_mul_iSup_pow_mult_le (w : InfinitePlace K) (a z : σ → K)
    (hD : ∑ s, a s * z s ≠ 0) :
    ((⨆ s, w (a s)) * ⨆ s, w (z s)) ^ w.mult
      ≤ (Fintype.card σ : ℝ) ^ Height.totalWeight K
        * (Height.mulHeight a * Height.mulHeight z) * w (∑ s, a s * z s) ^ w.mult := by
  obtain ⟨t, hcard, hsum, hH⟩ := diagonal_data_STV102 a z hD
  have key := InfinitePlace.iSup_pow_mult_le_of_sum_ne_zero w
    (fun p : σ × σ ↦ a p.1 * z p.2) t (by rw [hsum]; exact hD)
  rwa [hsum, hcard, hH, Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg w a z] at key

theorem FinitePlace.iSup_mul_iSup_le (w : FinitePlace K) (a z : σ → K)
    (hD : ∑ s, a s * z s ≠ 0) :
    ((⨆ s, w (a s)) * ⨆ s, w (z s))
      ≤ (Fintype.card σ : ℝ) ^ Height.totalWeight K
        * (Height.mulHeight a * Height.mulHeight z) * w (∑ s, a s * z s) := by
  obtain ⟨t, hcard, hsum, hH⟩ := diagonal_data_STV102 a z hD
  have key := FinitePlace.iSup_le_of_sum_ne_zero w
    (fun p : σ × σ ↦ a p.1 * z p.2) t (by rw [hsum]; exact hD)
  rwa [hsum, hcard, hH, Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg w a z] at key

end DotProduct

end LinearForm

end NumberField

end

end

end SubspaceVendoredSource102

/- Upstream proof source: DiophantineApproximation.SubspaceHeightBounds; private names suffixed STV103. -/
section SubspaceVendoredSource103

@[expose] public section

noncomputable section

open Finset Module exteriorPower Matrix Real NumberField Height

namespace Finset

theorem exists_pos_forall_le {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ a ∈ s, 0 < f a) :
    ∃ κ : ℝ, 0 < κ ∧ κ = ∏ a ∈ s, min 1 (f a) ∧ ∀ a ∈ s, κ ≤ f a := by
  classical
  refine ⟨∏ a ∈ s, min 1 (f a), Finset.prod_pos fun a ha ↦ lt_min zero_lt_one (hf a ha), rfl,
    fun a ha ↦ ?_⟩
  have h1 : ∏ b ∈ s.erase a, min 1 (f b) ≤ 1 :=
    Finset.prod_le_one₀ (fun b hb ↦ le_min zero_le_one (hf b (Finset.mem_of_mem_erase hb)).le)
      fun b _ ↦ min_le_left _ _
  have h2 : (0 : ℝ) < min 1 (f a) := lt_min zero_lt_one (hf a ha)
  calc ∏ b ∈ s, min 1 (f b) = (∏ b ∈ s.erase a, min 1 (f b)) * min 1 (f a) :=
        (Finset.prod_erase_mul s _ ha).symm
    _ ≤ 1 * min 1 (f a) := mul_le_mul_of_nonneg_right h1 h2.le
    _ ≤ f a := by rw [one_mul]; exact min_le_right _ _

theorem exists_one_le_forall_le {α : Type*} (s : Finset α) (f : α → ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a ∈ s, f a ≤ C := by
  classical
  have hnn : (0 : ℝ) ≤ ∑ a ∈ s, |f a| := Finset.sum_nonneg fun a _ ↦ abs_nonneg _
  refine ⟨1 + ∑ a ∈ s, |f a|, by linarith, fun a ha ↦ ?_⟩
  have h1 : |f a| ≤ ∑ b ∈ s, |f b| :=
    Finset.single_le_sum (f := fun b ↦ |f b|) (fun b _ ↦ abs_nonneg _) ha
  have := le_abs_self (f a)
  linarith

end Finset

namespace LinearMap

variable {K : Type*} [Field K] {ι : Type*} [Finite ι]

theorem exists_inverse_forms {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l) :
    ∃ e : ι → Dual K (ι → K), ∀ (x : ι → K) (i : ι), e i (fun k ↦ l k x) = x i := by
  obtain ⟨u, hu⟩ : IsUnit (LinearMap.pi l : Module.End K (ι → K)) :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (LinearMap.det_pi_ne_zero hl))
  refine ⟨fun i ↦ (Pi.basisFun K ι).coord i ∘ₗ (↑u⁻¹ : Module.End K (ι → K)), fun x i ↦ ?_⟩
  have hx : (fun k ↦ l k x) = (u : Module.End K (ι → K)) x := by rw [hu]; rfl
  have h1 : (↑u⁻¹ : Module.End K (ι → K)) ((u : Module.End K (ι → K)) x) = x := by
    calc (↑u⁻¹ : Module.End K (ι → K)) ((u : Module.End K (ι → K)) x)
        = ((↑u⁻¹ * ↑u : Module.End K (ι → K))) x := rfl
      _ = x := by rw [u.inv_mul]; rfl
  simp [hx, h1]

end LinearMap

namespace AbsoluteValue

variable {K : Type*} [Field K] {ρ : Type*} [Fintype ρ] [Nonempty ρ]

omit [Nonempty ρ] in

theorem apply_sum_mul_le (v : AbsoluteValue K ℝ) (a z : ρ → K) :
    v (∑ s, a s * z s) ≤ (Fintype.card ρ : ℝ) * ((⨆ s, v (a s)) * ⨆ s, v (z s)) := by
  have hb : ∀ s, v (a s) * v (z s) ≤ (⨆ t, v (a t)) * ⨆ t, v (z t) := fun s ↦
    mul_le_mul (Finite.le_ciSup_of_le s le_rfl) (Finite.le_ciSup_of_le s le_rfl) (v.nonneg _)
      (le_trans (v.nonneg (a s)) (Finite.le_ciSup_of_le s le_rfl))
  calc v (∑ s, a s * z s) ≤ ∑ s, v (a s * z s) := v.sum_le _ _
    _ = ∑ s, v (a s) * v (z s) := by simp [map_mul]
    _ ≤ ∑ _s : ρ, (⨆ t, v (a t)) * ⨆ t, v (z t) := Finset.sum_le_sum fun s _ ↦ hb s
    _ = (Fintype.card ρ : ℝ) * ((⨆ s, v (a s)) * ⨆ s, v (z s)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end AbsoluteValue

theorem Module.Dual.apply_eq_sum {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Dual K (ι → K)) (x : ι → K) : f x = ∑ k, x k * f (Pi.single k 1) := by
  conv_lhs => rw [← (Pi.basisFun K ι).sum_repr x]
  simp [map_sum]

open scoped Classical in

noncomputable def NumberField.invFormBound {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (v : AbsoluteValue K ℝ) (l : ι → Dual K (ι → K)) : ℝ :=
  Fintype.card ι * (1 + ∑ p : ι × ι, v ((LinearMap.toMatrix' (LinearMap.pi l))⁻¹ p.1 p.2))

open scoped Classical in

theorem NumberField.sum_inv_toMatrix'_pi_mul {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l) (x : ι → K) (i : ι) :
    ∑ k, (LinearMap.toMatrix' (LinearMap.pi l))⁻¹ i k * l k x = x i := by
  set M := LinearMap.toMatrix' (LinearMap.pi l)
  have hdet : IsUnit M.det := by
    rw [LinearMap.det_toMatrix']
    exact isUnit_iff_ne_zero.mpr (LinearMap.det_pi_ne_zero hl)
  have hM : M *ᵥ x = fun k ↦ l k x := by
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have h := congrFun (congrArg (fun y ↦ M⁻¹ *ᵥ y) hM) i
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec] at h
  rw [h]
  rfl

open scoped Classical in

theorem NumberField.apply_dotProduct_le_of_forall_eq_sum {K : Type*} [Field K] {ι : Type*}
    [Fintype ι] (v : AbsoluteValue K ℝ) {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l)
    {T : Finset ι} {ζ : ι → K} {β : ι → K} (hβT : ∀ i ∉ T, β i = 0)
    (hβ : ∀ x : ι → K, ζ ⬝ᵥ x = ∑ i, β i * l i x) (x : ι → K) {b : ℝ} (hb : 0 ≤ b)
    (hx : ∀ i ∈ T, v (l i x) ≤ b) :
    v (ζ ⬝ᵥ x) ≤ Fintype.card ι * invFormBound v l * (⨆ k, v (ζ k)) * b := by
  set M := LinearMap.toMatrix' (LinearMap.pi l) with hMdef
  have hdet : IsUnit M.det := by
    rw [hMdef, LinearMap.det_toMatrix']
    exact isUnit_iff_ne_zero.mpr (LinearMap.det_pi_ne_zero hl)
  set a : ℝ := ⨆ k, v (ζ k) with ha
  have hak : ∀ k, v (ζ k) ≤ a := fun k ↦ Finite.le_ciSup_of_le k le_rfl
  have ha0 : ∀ k, 0 ≤ a := fun k ↦ (v.nonneg _).trans (hak k)
  have hsum0 : (0 : ℝ) ≤ ∑ p : ι × ι, v (M⁻¹ p.1 p.2) := Finset.sum_nonneg fun p _ ↦ v.nonneg _
  have hIFB : invFormBound v l = Fintype.card ι * (1 + ∑ p : ι × ι, v (M⁻¹ p.1 p.2)) := rfl

  have hIFB0 : 0 ≤ invFormBound v l := by rw [hIFB]; positivity
  have hβj : ∀ j, v (β j) ≤ invFormBound v l * a := by
    intro j
    set y : ι → K := M⁻¹ *ᵥ Pi.single j 1 with hy
    have hly : ∀ i, l i y = (Pi.single j (1 : K) : ι → K) i := by
      intro i
      have h1 : M *ᵥ y = Pi.single j 1 := by
        rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
      have h2 : M *ᵥ y = fun k ↦ l k y := by
        rw [hMdef, LinearMap.toMatrix'_mulVec]
        rfl
      rw [← h1, h2]
    have hβy : β j = ζ ⬝ᵥ y := by
      rw [hβ y]
      simp only [hly, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    have hyk : ∀ k, y k = M⁻¹ k j := fun k ↦ by
      rw [hy, Matrix.mulVec_single_one]
      rfl
    have hcol : ∑ k, v (M⁻¹ k j) ≤ ∑ p : ι × ι, v (M⁻¹ p.1 p.2) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_le_sum fun k _ ↦
        Finset.single_le_sum (f := fun j' ↦ v (M⁻¹ k j')) (fun _ _ ↦ v.nonneg _)
          (Finset.mem_univ j)
    have : Nonempty ι := ⟨j⟩
    have hN : (1 : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α := ι))
    rw [hβy, dotProduct]
    calc v (∑ k, ζ k * y k) ≤ ∑ k, v (ζ k * y k) := v.sum_le _ _
      _ ≤ ∑ k, a * v (M⁻¹ k j) := Finset.sum_le_sum fun k _ ↦ by
          rw [map_mul, hyk]
          exact mul_le_mul_of_nonneg_right (hak k) (v.nonneg _)
      _ = a * ∑ k, v (M⁻¹ k j) := (Finset.mul_sum _ _ _).symm
      _ ≤ a * (Fintype.card ι * (1 + ∑ p : ι × ι, v (M⁻¹ p.1 p.2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (ha0 j)
          nlinarith
      _ = invFormBound v l * a := by rw [hIFB, mul_comm]
  rw [hβ x]
  calc v (∑ i, β i * l i x) ≤ ∑ i, v (β i * l i x) := v.sum_le _ _
    _ ≤ ∑ _i : ι, invFormBound v l * a * b := Finset.sum_le_sum fun i _ ↦ by
        rw [map_mul]
        by_cases hi : i ∈ T
        · exact mul_le_mul (hβj i) (hx i hi) (v.nonneg _) (mul_nonneg hIFB0 (ha0 i))
        · rw [hβT i hi, map_zero, zero_mul]
          exact mul_nonneg (mul_nonneg hIFB0 (ha0 i)) hb
    _ = Fintype.card ι * invFormBound v l * (⨆ k, v (ζ k)) * b := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ha]
        ring

theorem NumberField.exists_one_le_forall_apply_le {K : Type*} [Field K] {ι : Type*} [Finite ι]
    [Nonempty ι] (v : AbsoluteValue K ℝ) {l : ι → Dual K (ι → K)}
    (hl : LinearIndependent K l) :
    ∃ B : ℝ, 1 ≤ B ∧ (∀ _ : Fintype ι, B = invFormBound v l) ∧
      ∀ (x : ι → K) (b : ℝ), 0 ≤ b → (∀ k, v (l k x) ≤ b) → ∀ i, v (x i) ≤ B * b := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set M := LinearMap.toMatrix' (LinearMap.pi l) with hMdef
  set B₀ : ℝ := 1 + ∑ p : ι × ι, v (M⁻¹ p.1 p.2) with hB₀def
  have hB₀ : 1 ≤ B₀ := by
    have : (0 : ℝ) ≤ ∑ p : ι × ι, v (M⁻¹ p.1 p.2) := Finset.sum_nonneg fun p _ ↦ v.nonneg _
    linarith
  have hB : ∀ i k, v (M⁻¹ i k) ≤ B₀ := fun i k ↦ by
    have := Finset.single_le_sum (f := fun p : ι × ι ↦ v (M⁻¹ p.1 p.2))
      (fun p _ ↦ v.nonneg _) (mem_univ (i, k))
    simp only at this
    linarith
  refine ⟨(Fintype.card ι : ℝ) * B₀, ?_, fun inst ↦ ?_, fun x b hb hx i ↦ ?_⟩
  · have : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
    nlinarith
  · rw [Subsingleton.elim inst this]
    rfl
  · have hxi : x i = ∑ k, (l k x) * M⁻¹ i k := by
      rw [← sum_inv_toMatrix'_pi_mul hl x i]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hxi]
    refine (AbsoluteValue.apply_sum_mul_le v (fun k ↦ l k x) (fun k ↦ M⁻¹ i k)).trans ?_
    have h1 : (⨆ k, v (l k x)) ≤ b := Real.iSup_le hx hb
    have h2 : (⨆ k, v (M⁻¹ i k)) ≤ B₀ :=
      Real.iSup_le (fun k ↦ hB i k) (le_trans zero_le_one hB₀)
    have h3 : (0 : ℝ) ≤ ⨆ k, v (l k x) :=
      le_trans (v.nonneg (l (Classical.ofNonempty) x)) (Finite.le_ciSup_of_le _ le_rfl)
    have h5 : (0 : ℝ) ≤ ⨆ k, v (M⁻¹ i k) :=
      le_trans (v.nonneg (M⁻¹ i Classical.ofNonempty)) (Finite.le_ciSup_of_le _ le_rfl)
    have hkey : (⨆ s, v (l s x)) * (⨆ s, v (M⁻¹ i s)) ≤ b * B₀ :=
      mul_le_mul h1 h2 h5 hb
    have h4 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    calc (Fintype.card ι : ℝ) * ((⨆ s, v (l s x)) * ⨆ s, v (M⁻¹ i s))
        ≤ (Fintype.card ι : ℝ) * (b * B₀) := by nlinarith
      _ = (Fintype.card ι : ℝ) * B₀ * b := by ring

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]
  [Nonempty ι] {n : ℕ} {S₀ : Finset (FinitePlace K)}
  {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {c : AbsoluteValue K ℝ → ι → ℝ}

omit [NumberField K] in

theorem exists_one_le_forall_apply_plucker_le (v : AbsoluteValue K ℝ) {l : ι → Dual K (ι → K)}
    (hl : LinearIndependent K l) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (y : Fin n → ι → K) (b : ℝ), 0 ≤ b → (∀ j k, v (l k (y j)) ≤ b) →
      ∀ t : Set.powersetCard ι n, v (plucker n y t) ≤ A * b ^ n := by
  obtain ⟨B, hB1, -, hB⟩ := exists_one_le_forall_apply_le v hl
  have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  have h2 : (1 : ℝ) ≤ B ^ n := one_le_pow₀ hB1
  refine ⟨n.factorial * B ^ n, by nlinarith, fun y b hb hy t ↦ ?_⟩
  have hcoord : ∀ j i, v (y j i) ≤ B * b := fun j i ↦ hB (y j) b hb (fun k ↦ hy j k) i
  have key := apply_plucker_le v y (b := fun _ ↦ B * b) (fun i j ↦ hcoord j i) t
  rw [Finset.prod_const, Set.powersetCard.card_eq] at key
  calc v (plucker n y t) ≤ n.factorial * (B * b) ^ n := key
    _ = n.factorial * B ^ n * b ^ n := by rw [mul_pow]; ring

def cMax (c : AbsoluteValue K ℝ → ι → ℝ) (v : AbsoluteValue K ℝ) : ℝ := ⨆ i, c v i

theorem exists_one_le_forall_iSup_apply_plucker_le
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ S₀, LinearIndependent K (L w.1)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (Q : ℝ), 1 ≤ Q → ∀ y : Fin n → ι → K,
      (∀ j, y j ∈ approxDomain S₀ L c Q) →
        (∀ (w : InfinitePlace K) (t : Set.powersetCard ι n),
            w (plucker n y t) ≤ A * Q ^ ((n : ℝ) * cMax c w.1)) ∧
        (∀ w ∈ S₀, ∀ t : Set.powersetCard ι n,
            w (plucker n y t) ≤ A * Q ^ ((n : ℝ) * cMax c w.1)) ∧
        ∀ w : FinitePlace K, w ∉ S₀ → ∀ t : Set.powersetCard ι n, w (plucker n y t) ≤ 1 := by
  classical
  choose AI hAI1 hAI using fun w : InfinitePlace K ↦
    exists_one_le_forall_apply_plucker_le (n := n) w.1 (hLinf w)
  choose AF hAF1 hAF using fun w : {w : FinitePlace K // w ∈ S₀} ↦
    exists_one_le_forall_apply_plucker_le (n := n) w.1.1 (hLfin w.1 w.2)
  obtain ⟨A₁, hA₁, hA₁le⟩ := Finset.exists_one_le_forall_le (univ : Finset (InfinitePlace K)) AI
  obtain ⟨A₂, hA₂, hA₂le⟩ :=
    Finset.exists_one_le_forall_le (univ : Finset {w : FinitePlace K // w ∈ S₀}) AF
  have hA : (1 : ℝ) ≤ A₁ * A₂ := by
    simpa using mul_le_mul hA₁ hA₂ zero_le_one (by linarith : (0 : ℝ) ≤ A₁)
  refine ⟨A₁ * A₂, hA, fun Q hQ y hy ↦ ⟨?_, ?_, ?_⟩⟩
  · intro w t
    have hb : ∀ j k, w (L w.1 k (y j)) ≤ Q ^ cMax c w.1 := fun j k ↦
      le_trans ((hy j).1 w k)
        (Real.rpow_le_rpow_of_exponent_le hQ (Finite.le_ciSup_of_le k le_rfl))
    have := hAI w y (Q ^ cMax c w.1) (Real.rpow_nonneg (by linarith) _) hb t
    rw [← Real.rpow_natCast (Q ^ cMax c w.1) n, ← Real.rpow_mul (by linarith),
      mul_comm (cMax c w.1)] at this
    refine this.trans ?_
    have h0 : (0 : ℝ) ≤ Q ^ ((n : ℝ) * cMax c w.1) := Real.rpow_nonneg (by linarith) _
    have hle : AI w ≤ A₁ * A₂ :=
      le_trans (hA₁le w (mem_univ w)) (le_mul_of_one_le_right (by linarith) hA₂)
    exact mul_le_mul_of_nonneg_right hle h0
  · intro w hw t
    have hb : ∀ j k, w (L w.1 k (y j)) ≤ Q ^ cMax c w.1 := fun j k ↦
      le_trans ((hy j).2.1 w hw k)
        (Real.rpow_le_rpow_of_exponent_le hQ (Finite.le_ciSup_of_le k le_rfl))
    have := hAF ⟨w, hw⟩ y (Q ^ cMax c w.1) (Real.rpow_nonneg (by linarith) _) hb t
    rw [← Real.rpow_natCast (Q ^ cMax c w.1) n, ← Real.rpow_mul (by linarith),
      mul_comm (cMax c w.1)] at this
    refine this.trans ?_
    have h0 : (0 : ℝ) ≤ Q ^ ((n : ℝ) * cMax c w.1) := Real.rpow_nonneg (by linarith) _
    have hle : AF ⟨w, hw⟩ ≤ A₁ * A₂ :=
      le_trans (hA₂le ⟨w, hw⟩ (mem_univ _)) (le_mul_of_one_le_left (by linarith) hA₁)
    exact mul_le_mul_of_nonneg_right hle h0
  · intro w hw t
    exact apply_plucker_le_one (fun a b ↦ w.add_le a b) (fun b i ↦ (hy b).2.2 w hw i) t

theorem prod_mul_rpow_pow {A Q : ℝ} (hQ : 0 < Q) {α : Type*} (s : Finset α) (f : α → ℝ)
    (m : α → ℕ) :
    ∏ a ∈ s, (A * Q ^ f a) ^ m a = A ^ (∑ a ∈ s, m a) * Q ^ (∑ a ∈ s, f a * m a) := by
  rw [Real.rpow_sum_of_pos hQ, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [mul_pow, ← Real.rpow_natCast (Q ^ f a) (m a), ← Real.rpow_mul hQ.le]

theorem exists_one_le_forall_mulHeight_plucker_le
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ S₀, LinearIndependent K (L w.1)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : ℝ), 1 ≤ Q → ∀ y : Fin n → ι → K, LinearIndependent K y →
      (∀ j, y j ∈ approxDomain S₀ L c Q) →
        Height.mulHeight (plucker n y)
          ≤ C * Q ^ ((n : ℝ) * (∑ w : InfinitePlace K, (w.mult : ℝ) * cMax c w.1
              + ∑ w ∈ S₀, cMax c w.1)) := by
  obtain ⟨A, hA1, hA⟩ := exists_one_le_forall_iSup_apply_plucker_le (c := c) hLinf hLfin
  have hA0 : (0 : ℝ) ≤ A := by linarith
  refine ⟨A ^ (Height.totalWeight K + #S₀), one_le_pow₀ hA1, fun Q hQ y hyli hy ↦ ?_⟩
  have hQ0 : (0 : ℝ) < Q := by linarith
  obtain ⟨hinf, hfin, hout⟩ := hA Q hQ y hy
  have hz : plucker n y ≠ 0 := plucker_ne_zero hyli
  have hnn : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ⨆ t, v (plucker n y t) :=
    fun v ↦ Real.iSup_nonneg fun t ↦ v.nonneg _
  have hIsup : ∀ w : InfinitePlace K,
      (⨆ t, w (plucker n y t)) ≤ A * Q ^ ((n : ℝ) * cMax c w.1) := fun w ↦
    Real.iSup_le (hinf w) (by positivity)
  have hFsup : ∀ w ∈ S₀, (⨆ t, w (plucker n y t)) ≤ A * Q ^ ((n : ℝ) * cMax c w.1) :=
    fun w hw ↦ Real.iSup_le (hfin w hw) (by positivity)
  have hOsup : ∀ w : FinitePlace K, w ∉ S₀ → (⨆ t, w (plucker n y t)) ≤ 1 :=
    fun w hw ↦ Real.iSup_le (hout w hw) zero_le_one
  rw [NumberField.mulHeight_eq hz]
  have h1 : (∏ w : InfinitePlace K, (⨆ t, w (plucker n y t)) ^ w.mult)
      ≤ ∏ w : InfinitePlace K, (A * Q ^ ((n : ℝ) * cMax c w.1)) ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (hnn w.1) _)
      fun w _ ↦ pow_le_pow_left₀ (hnn w.1) (hIsup w) _
  have h2 : (∏ᶠ w : FinitePlace K, ⨆ t, w (plucker n y t))
      ≤ ∏ w ∈ S₀, A * Q ^ ((n : ℝ) * cMax c w.1) := by
    refine le_trans (finprod_le_prod_of_le_one_outside S₀ (fun w ↦ hnn w.1) hOsup
      (FinitePlace.hasFiniteMulSupport_iSup hz)) ?_
    exact Finset.prod_le_prod₀ (fun w _ ↦ hnn w.1) fun w hw ↦ hFsup w hw
  have h3 : (0 : ℝ) ≤ ∏ᶠ w : FinitePlace K, ⨆ t, w (plucker n y t) :=
    finprod_nonneg fun w ↦ hnn w.1
  have h4 : (0 : ℝ) ≤ ∏ w : InfinitePlace K, (A * Q ^ ((n : ℝ) * cMax c w.1)) ^ w.mult :=
    Finset.prod_nonneg fun w _ ↦ pow_nonneg (by positivity) _
  refine le_trans (mul_le_mul h1 h2 h3 h4) ?_
  rw [prod_mul_rpow_pow hQ0 univ (fun w : InfinitePlace K ↦ (n : ℝ) * cMax c w.1)
      (fun w ↦ w.mult),
    show (∏ w ∈ S₀, A * Q ^ ((n : ℝ) * cMax c w.1))
        = ∏ w ∈ S₀, (A * Q ^ ((n : ℝ) * cMax c w.1)) ^ (fun _ : FinitePlace K ↦ 1) w from
      by simp,
    prod_mul_rpow_pow hQ0 S₀ (fun w : FinitePlace K ↦ (n : ℝ) * cMax c w.1) (fun _ ↦ 1)]
  rw [mul_mul_mul_comm, ← pow_add, ← Real.rpow_add hQ0]
  refine le_of_eq (congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_))
  · rw [← NumberField.totalWeight_eq_sum_mult K, Finset.sum_const, smul_eq_mul, mul_one]
  · rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    exact congrArg₂ _ (Finset.sum_congr rfl fun w _ ↦ by ring)
      (Finset.sum_congr rfl fun w _ ↦ by push_cast; ring)

omit [NumberField K] in

private theorem iSup_pos_STV103 {ρ : Type*} [Finite ρ] {v : AbsoluteValue K ℝ} {a : ρ → K}
    (ha : a ≠ 0) : 0 < ⨆ t, v (a t) := by
  obtain ⟨t, ht⟩ := Function.ne_iff.mp ha
  exact lt_of_lt_of_le (v.pos ht) (Finite.le_ciSup_of_le t le_rfl)

variable (S₀ L n) in
open scoped Classical in

noncomputable def normalKappa : ℝ :=
  min (∏ p : InfinitePlace K × Set.powersetCard ι n,
      min 1 ((⨆ t, p.1 (wedgeFormCoeff (L p.1.1) n p.2 t)) ^ p.1.mult
        / ((Fintype.card (Set.powersetCard ι n) : ℝ) ^ Height.totalWeight K
          * Height.mulHeight (wedgeFormCoeff (L p.1.1) n p.2))))
    (∏ p ∈ S₀ ×ˢ (univ : Finset (Set.powersetCard ι n)),
      min 1 ((⨆ t, p.1 (wedgeFormCoeff (L p.1.1) n p.2 t))
        / ((Fintype.card (Set.powersetCard ι n) : ℝ) ^ Height.totalWeight K
          * Height.mulHeight (wedgeFormCoeff (L p.1.1) n p.2))))

theorem exists_pos_forall_mul_iSup_le (hlk : 1 + n = Fintype.card ι)
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ S₀, LinearIndependent K (L w.1)) :
    ∃ κ : ℝ, 0 < κ ∧ κ = normalKappa n S₀ L ∧ ∀ y : Fin n → ι → K,
      (∀ (w : InfinitePlace K) (s : Set.powersetCard ι n),
          plucker n (fun j i ↦ L w.1 i (y j)) s ≠ 0 →
          κ * (⨆ t, w (plucker n y t)) ^ w.mult
            ≤ Height.mulHeight (plucker n y)
                * w (plucker n (fun j i ↦ L w.1 i (y j)) s) ^ w.mult) ∧
      ∀ w ∈ S₀, ∀ s : Set.powersetCard ι n,
          plucker n (fun j i ↦ L w.1 i (y j)) s ≠ 0 →
          κ * (⨆ t, w (plucker n y t))
            ≤ Height.mulHeight (plucker n y)
                * w (plucker n (fun j i ↦ L w.1 i (y j)) s) := by
  classical
  have hne : Nonempty (Set.powersetCard ι n) :=
    ⟨Set.powersetCard.omitOne hlk Classical.ofNonempty⟩
  set N : ℝ := (Fintype.card (Set.powersetCard ι n) : ℝ) ^ Height.totalWeight K with hNdef
  have hN0 : 0 < N := pow_pos (by exact_mod_cast Fintype.card_pos) _
  set κI : InfinitePlace K × Set.powersetCard ι n → ℝ := fun p ↦
    (⨆ t, p.1 (wedgeFormCoeff (L p.1.1) n p.2 t)) ^ p.1.mult
      / (N * Height.mulHeight (wedgeFormCoeff (L p.1.1) n p.2)) with hκIdef
  set κF : FinitePlace K × Set.powersetCard ι n → ℝ := fun p ↦
    (⨆ t, p.1 (wedgeFormCoeff (L p.1.1) n p.2 t))
      / (N * Height.mulHeight (wedgeFormCoeff (L p.1.1) n p.2)) with hκFdef
  have hposI : ∀ p : InfinitePlace K × Set.powersetCard ι n, 0 < κI p := fun p ↦
    div_pos (pow_pos (iSup_pos_STV103 (wedgeCoeff_ne_zero (hLinf p.1) p.2)) _)
      (mul_pos hN0 (Height.mulHeight_pos _))
  have hposF : ∀ p ∈ S₀ ×ˢ (univ : Finset (Set.powersetCard ι n)), 0 < κF p := by
    intro p hp
    rw [Finset.mem_product] at hp
    exact div_pos (iSup_pos_STV103 (wedgeCoeff_ne_zero (hLfin p.1 hp.1) p.2))
      (mul_pos hN0 (Height.mulHeight_pos _))
  obtain ⟨κ₁, hκ₁, hκ₁eq, hκ₁le⟩ := Finset.exists_pos_forall_le univ κI fun p _ ↦ hposI p
  obtain ⟨κ₂, hκ₂, hκ₂eq, hκ₂le⟩ := Finset.exists_pos_forall_le (S₀ ×ˢ univ) κF hposF
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, by rw [hκ₁eq, hκ₂eq, normalKappa],
    fun y ↦ ⟨fun w s hD ↦ ?_, fun w hw s hD ↦ ?_⟩⟩
  · set a := wedgeFormCoeff (L w.1) n s with hadef
    have hDz : (∑ t, a t * plucker n y t) = plucker n (fun j i ↦ L w.1 i (y j)) s := by
      rw [plucker_pi_apply, wedgeForms_eq_sum]
    have key := InfinitePlace.iSup_mul_iSup_pow_mult_le w a (plucker n y) (by rw [hDz]; exact hD)
    rw [mul_pow, hDz] at key
    have hHa : 0 < Height.mulHeight a := Height.mulHeight_pos _
    have hzn : (0 : ℝ) ≤ (⨆ t, w (plucker n y t)) ^ w.mult :=
      pow_nonneg (Real.iSup_nonneg fun t ↦ w.1.nonneg _) _
    calc min κ₁ κ₂ * (⨆ t, w (plucker n y t)) ^ w.mult
        ≤ ((⨆ t, w (a t)) ^ w.mult / (N * Height.mulHeight a))
            * (⨆ t, w (plucker n y t)) ^ w.mult :=
          mul_le_mul_of_nonneg_right
            (le_trans (min_le_left _ _) (hκ₁le (w, s) (mem_univ _))) hzn
      _ ≤ Height.mulHeight (plucker n y)
            * w (plucker n (fun j i ↦ L w.1 i (y j)) s) ^ w.mult := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hN0 hHa)]
          exact le_trans key (le_of_eq (by ring))
  · set a := wedgeFormCoeff (L w.1) n s with hadef
    have hDz : (∑ t, a t * plucker n y t) = plucker n (fun j i ↦ L w.1 i (y j)) s := by
      rw [plucker_pi_apply, wedgeForms_eq_sum]
    have key := FinitePlace.iSup_mul_iSup_le w a (plucker n y) (by rw [hDz]; exact hD)
    rw [hDz] at key
    have hHa : 0 < Height.mulHeight a := Height.mulHeight_pos _
    have hzn : (0 : ℝ) ≤ ⨆ t, w (plucker n y t) := Real.iSup_nonneg fun t ↦ w.1.nonneg _
    calc min κ₁ κ₂ * (⨆ t, w (plucker n y t))
        ≤ ((⨆ t, w (a t)) / (N * Height.mulHeight a)) * (⨆ t, w (plucker n y t)) :=
          mul_le_mul_of_nonneg_right
            (le_trans (min_le_right _ _)
              (hκ₂le (w, s) (Finset.mem_product.mpr ⟨hw, mem_univ _⟩))) hzn
      _ ≤ Height.mulHeight (plucker n y)
            * w (plucker n (fun j i ↦ L w.1 i (y j)) s) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hN0 hHa)]
          exact le_trans key (le_of_eq (by ring))

def weightAt (S₀ : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → ι → ℝ)
    (k : AbsoluteValue K ℝ → ι) : ℝ :=
  ∑ v : InfinitePlace K, (v.mult : ℝ) * c v.1 (k v.1) + ∑ v ∈ S₀, c v.1 (k v.1)

omit [Nonempty ι] in

theorem prod_apply_plucker_pi_le (hlk : 1 + n = Fintype.card ι) {Q : ℝ} (hQ : 1 ≤ Q)
    {y : Fin n → ι → K} (hy : ∀ j, y j ∈ approxDomain S₀ L c Q)
    (k : AbsoluteValue K ℝ → ι) :
    (∏ w : InfinitePlace K, w (plucker n (fun j i ↦ L w.1 i (y j))
          (Set.powersetCard.omitOne hlk (k w.1))) ^ w.mult)
        * ∏ w ∈ S₀, w (plucker n (fun j i ↦ L w.1 i (y j))
          (Set.powersetCard.omitOne hlk (k w.1)))
      ≤ ((n.factorial : ℝ) ^ Height.totalWeight K)
          * Q ^ (approxWeight S₀ c - weightAt S₀ c k) := by
  classical
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hsum : ∀ (v : AbsoluteValue K ℝ) (i₀ : ι),
      ∑ i ∈ ((Set.powersetCard.omitOne hlk i₀ : Set.powersetCard ι n) : Finset ι), c v i
        = (∑ i, c v i) - c v i₀ := by
    intro v i₀
    rw [Set.powersetCard.coe_omitOne]
    have := Finset.sum_compl_add_sum ({i₀} : Finset ι) (fun i ↦ c v i)
    simp only [Finset.sum_singleton] at this
    linarith
  have hI : ∀ w : InfinitePlace K,
      w (plucker n (fun j i ↦ L w.1 i (y j)) (Set.powersetCard.omitOne hlk (k w.1)))
        ≤ (n.factorial : ℝ) * Q ^ ((∑ i, c w.1 i) - c w.1 (k w.1)) := by
    intro w
    rw [← hsum w.1 (k w.1), Real.rpow_sum_of_pos hQ0]
    exact apply_plucker_pi_le w.1 (L w.1) y (fun i j ↦ (hy j).1 w i) _
  have hF : ∀ w ∈ S₀,
      w (plucker n (fun j i ↦ L w.1 i (y j)) (Set.powersetCard.omitOne hlk (k w.1)))
        ≤ (1 : ℝ) * Q ^ ((∑ i, c w.1 i) - c w.1 (k w.1)) := by
    intro w hw
    rw [← hsum w.1 (k w.1), Real.rpow_sum_of_pos hQ0, one_mul]
    exact apply_plucker_pi_le_of_isNonarchimedean (fun a b ↦ w.add_le a b) (L w.1) y
      (fun i ↦ Real.rpow_nonneg hQ0.le _) (fun i j ↦ (hy j).2.1 w hw i) _
  have h1 : (∏ w : InfinitePlace K, w (plucker n (fun j i ↦ L w.1 i (y j))
          (Set.powersetCard.omitOne hlk (k w.1))) ^ w.mult)
      ≤ ∏ w : InfinitePlace K,
          ((n.factorial : ℝ) * Q ^ ((∑ i, c w.1 i) - c w.1 (k w.1))) ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (w.1.nonneg _) _)
      fun w _ ↦ pow_le_pow_left₀ (w.1.nonneg _) (hI w) _
  have h2 : (∏ w ∈ S₀, w (plucker n (fun j i ↦ L w.1 i (y j))
          (Set.powersetCard.omitOne hlk (k w.1))))
      ≤ ∏ w ∈ S₀,
          ((1 : ℝ) * Q ^ ((∑ i, c w.1 i) - c w.1 (k w.1))) ^ (fun _ ↦ 1 : FinitePlace K → ℕ) w := by
    simp only [pow_one]
    exact Finset.prod_le_prod₀ (fun w _ ↦ w.1.nonneg _) fun w hw ↦ hF w hw
  refine le_trans (mul_le_mul h1 h2 (Finset.prod_nonneg fun w _ ↦ w.1.nonneg _)
    (Finset.prod_nonneg fun w _ ↦ pow_nonneg (by positivity) _)) (le_of_eq ?_)
  rw [prod_mul_rpow_pow hQ0 univ (fun w : InfinitePlace K ↦ (∑ i, c w.1 i) - c w.1 (k w.1))
      (fun w ↦ w.mult),
    prod_mul_rpow_pow hQ0 S₀ (fun w : FinitePlace K ↦ (∑ i, c w.1 i) - c w.1 (k w.1))
      (fun _ ↦ 1),
    one_pow, one_mul, mul_assoc, ← Real.rpow_add hQ0]
  refine congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_)
  · rw [← NumberField.totalWeight_eq_sum_mult K]
  · rw [approxWeight, weightAt]
    simp only [Nat.cast_one, mul_one]
    rw [show (∑ w : InfinitePlace K, ((∑ i, c w.1 i) - c w.1 (k w.1)) * (w.mult : ℝ))
          = (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, c w.1 i)
            - ∑ w : InfinitePlace K, (w.mult : ℝ) * c w.1 (k w.1) from by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun w _ ↦ by ring,
      show (∑ w ∈ S₀, ((∑ i, c w.1 i) - c w.1 (k w.1)))
          = (∑ w ∈ S₀, ∑ i, c w.1 i) - ∑ w ∈ S₀, c w.1 (k w.1) from
        Finset.sum_sub_distrib (fun w : FinitePlace K ↦ ∑ i, c w.1 i)
          (fun w : FinitePlace K ↦ c w.1 (k w.1))]
    ring

omit [Nonempty ι] in

theorem mulHeight_plucker_le_prod {Q : ℝ} {y : Fin n → ι → K} (hyli : LinearIndependent K y)
    (hy : ∀ j, y j ∈ approxDomain S₀ L c Q) :
    Height.mulHeight (plucker n y)
      ≤ (∏ w : InfinitePlace K, (⨆ t, w (plucker n y t)) ^ w.mult)
          * ∏ w ∈ S₀, ⨆ t, w (plucker n y t) := by
  have hz : plucker n y ≠ 0 := plucker_ne_zero hyli
  have hnn : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ⨆ t, v (plucker n y t) :=
    fun v ↦ Real.iSup_nonneg fun t ↦ v.nonneg _
  rw [NumberField.mulHeight_eq hz]
  refine mul_le_mul_of_nonneg_left ?_
    (Finset.prod_nonneg fun w _ ↦ pow_nonneg (hnn w.1) _)
  refine finprod_le_prod_of_le_one_outside S₀ (fun w ↦ hnn w.1) (fun w hw ↦ ?_)
    (FinitePlace.hasFiniteMulSupport_iSup hz)
  exact Real.iSup_le
    (fun t ↦ apply_plucker_le_one (fun a b ↦ w.add_le a b) (fun b i ↦ (hy b).2.2 w hw i) t)
    zero_le_one

theorem exists_pos_forall_prod_le (hlk : 1 + n = Fintype.card ι)
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ S₀, LinearIndependent K (L w.1)) :
    ∃ κ : ℝ, 0 < κ ∧ κ = normalKappa n S₀ L ∧
      ∀ {Q : ℝ} (y : Fin n → ι → K), LinearIndependent K y →
      (∀ j, y j ∈ approxDomain S₀ L c Q) →
      ∀ s : AbsoluteValue K ℝ → Set.powersetCard ι n,
        (∀ w : InfinitePlace K, plucker n (fun j i ↦ L w.1 i (y j)) (s w.1) ≠ 0) →
        (∀ w ∈ S₀, plucker n (fun j i ↦ L w.1 i (y j)) (s w.1) ≠ 0) →
        κ ^ (Fintype.card (InfinitePlace K) + #S₀) * Height.mulHeight (plucker n y)
          ≤ Height.mulHeight (plucker n y) ^ (Fintype.card (InfinitePlace K) + #S₀)
            * ((∏ w : InfinitePlace K,
                  w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1)) ^ w.mult)
                * ∏ w ∈ S₀, w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1))) := by
  obtain ⟨κ, hκ0, hκeq, hκ⟩ := exists_pos_forall_mul_iSup_le hlk hLinf hLfin
  refine ⟨κ, hκ0, hκeq, fun {Q} y hyli hy s hsI hsF ↦ ?_⟩
  obtain ⟨hI, hF⟩ := hκ y
  set H := Height.mulHeight (plucker n y) with hHdef
  have hH0 : 0 < H := Height.mulHeight_pos _
  have hnn : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ⨆ t, v (plucker n y t) :=
    fun v ↦ Real.iSup_nonneg fun t ↦ v.nonneg _
  have h1 : (∏ w : InfinitePlace K, κ * (⨆ t, w (plucker n y t)) ^ w.mult)
      ≤ ∏ w : InfinitePlace K,
          H * w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1)) ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ ↦ mul_nonneg hκ0.le (pow_nonneg (hnn w.1) _))
      fun w _ ↦ hI w (s w.1) (hsI w)
  have h2 : (∏ w ∈ S₀, κ * ⨆ t, w (plucker n y t))
      ≤ ∏ w ∈ S₀, H * w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1)) :=
    Finset.prod_le_prod₀ (fun w _ ↦ mul_nonneg hκ0.le (hnn w.1))
      fun w hw ↦ hF w hw (s w.1) (hsF w hw)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ] at h1
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_const] at h2
  have hmul := mul_le_mul h1 h2
    (mul_nonneg (pow_nonneg hκ0.le _) (Finset.prod_nonneg fun w _ ↦ hnn w.1))
    (mul_nonneg (pow_nonneg hH0.le _)
      (Finset.prod_nonneg fun w _ ↦ pow_nonneg (w.1.nonneg _) _))
  have hHle := mulHeight_plucker_le_prod (c := c) hyli hy
  calc κ ^ (Fintype.card (InfinitePlace K) + #S₀) * H
      ≤ κ ^ (Fintype.card (InfinitePlace K) + #S₀)
          * ((∏ w : InfinitePlace K, (⨆ t, w (plucker n y t)) ^ w.mult)
              * ∏ w ∈ S₀, ⨆ t, w (plucker n y t)) :=
        mul_le_mul_of_nonneg_left hHle (pow_nonneg hκ0.le _)
    _ = (κ ^ Fintype.card (InfinitePlace K)
            * ∏ w : InfinitePlace K, (⨆ t, w (plucker n y t)) ^ w.mult)
          * (κ ^ #S₀ * ∏ w ∈ S₀, ⨆ t, w (plucker n y t)) := by rw [pow_add]; ring
    _ ≤ (H ^ Fintype.card (InfinitePlace K)
            * ∏ w : InfinitePlace K,
                w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1)) ^ w.mult)
          * (H ^ #S₀ * ∏ w ∈ S₀, w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1))) := hmul
    _ = H ^ (Fintype.card (InfinitePlace K) + #S₀)
          * ((∏ w : InfinitePlace K,
                w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1)) ^ w.mult)
              * ∏ w ∈ S₀, w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1))) := by
        rw [pow_add]; ring

end NumberField

end

end

end SubspaceVendoredSource103
