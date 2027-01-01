import Mathlib

/-!
# Chunk-domination invariance and the CVaR supremum over dominated laws (abstract, finite)

Part `lean-4702aaf8ce28` (thinking-d, n-ce56e9e819 / n-396a23a454, audit n-ba2cf2c8ac).
Purely abstract: finite cells `ι`, nothing about Collatz dynamics.

(1) `chunk_domination`: laws `μ b` (`b ∈ β`, finite), shares `p b ≥ 0` with `p b > 0` for the chunk
considered, `ν = ∑ p_b μ_b`, a nonnegative matrix `T` (possibly sub-Markov). If
`|T μ_b| > 0` and `|T ν| > 0`, then pointwise
`(T μ_b)/|T μ_b| ≤ ((T ν)/|T ν|) / p_{b,T}` with `p_{b,T} = p_b |T μ_b| / |T ν|`.

(2) For a probability vector `ν`, `p ∈ (0,1]`, `f : ι → ℝ`, over probability vectors `μ ≤ ν/p`:
* `dominated_le`: `E_μ f ≤ t + E_ν (f - t)_+ / p` for every `t` (Rockafellar–Uryasev form);
* `dominated_attain`: some threshold `t*` (a value of `f`) and some dominated `μ*` (top cells of
  `ν` plus a split threshold atom) give equality;
* `cvar_isGreatest`: hence `sup_{μ ≤ ν/p} E_μ f = CVaR_p(f) := inf_t (t + E_ν (f-t)_+/p)`, attained;
* `tv_le`: `TV(μ, ν) = ∑ (μ - ν)_+ ≤ 1 - p`, and `½ ∑ |μ - ν| ≤ 1 - p`.
This is the class bound only, not a defect bound for reachable laws.
-/

namespace CollatzConjecture.ChunkCVaR


open Finset

variable {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι]

/-! ## (1) chunk domination -/

theorem chunk_domination (T : Matrix ι ι ℝ) (hT : ∀ i j, 0 ≤ T i j)
    (μ : β → ι → ℝ) (hμ : ∀ b i, 0 ≤ μ b i) (p : β → ℝ) (hp : ∀ b, 0 ≤ p b)
    (b : β) (hpb : 0 < p b)
    (hmb : 0 < ∑ i, (T.mulVec (μ b)) i)
    (hmν : 0 < ∑ i, (T.mulVec (∑ c, p c • μ c)) i) (i : ι) :
    (T.mulVec (μ b)) i / ∑ k, (T.mulVec (μ b)) k ≤
      ((T.mulVec (∑ c, p c • μ c)) i / ∑ k, (T.mulVec (∑ c, p c • μ c)) k) /
        (p b * (∑ k, (T.mulVec (μ b)) k) / ∑ k, (T.mulVec (∑ c, p c • μ c)) k) := by
  set m := ∑ k, (T.mulVec (μ b)) k
  set M := ∑ k, (T.mulVec (∑ c, p c • μ c)) k
  have hnn : ∀ c j, 0 ≤ (T.mulVec (μ c)) j := fun c j => by
    simp only [Matrix.mulVec, dotProduct]
    exact sum_nonneg fun k _ => mul_nonneg (hT j k) (hμ c k)
  have hlin : (T.mulVec (∑ c, p c • μ c)) i = ∑ c, p c * (T.mulVec (μ c)) i := by
    rw [Matrix.mulVec_sum, Finset.sum_apply]
    refine sum_congr rfl fun c _ => ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hle : p b * (T.mulVec (μ b)) i ≤ (T.mulVec (∑ c, p c • μ c)) i := by
    rw [hlin]
    exact single_le_sum (f := fun c => p c * (T.mulVec (μ c)) i)
      (fun c _ => mul_nonneg (hp c) (hnn c i)) (mem_univ b)
  have key : ((T.mulVec (∑ c, p c • μ c)) i / M) / (p b * m / M) =
      (T.mulVec (∑ c, p c • μ c)) i / (p b * m) := by
    have h1 : M ≠ 0 := hmν.ne'
    have h2 : p b ≠ 0 := hpb.ne'
    have h3 : m ≠ 0 := hmb.ne'
    field_simp
  rw [key, div_le_div_iff₀ hmb (by positivity)]
  calc (T.mulVec (μ b)) i * (p b * m) = (p b * (T.mulVec (μ b)) i) * m := by ring
    _ ≤ (T.mulVec (∑ c, p c • μ c)) i * m := mul_le_mul_of_nonneg_right hle hmb.le

/-! ## (2) CVaR over dominated laws -/

/-- `μ` is a probability vector dominated by `ν / p`. -/
def Dominated (ν : ι → ℝ) (p : ℝ) (μ : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧ ∀ i, μ i ≤ ν i / p

/-- Rockafellar–Uryasev objective. -/
noncomputable def ru (ν f : ι → ℝ) (p t : ℝ) : ℝ := t + (∑ i, ν i * max (f i - t) 0) / p

theorem dominated_le (ν f : ι → ℝ) (hν : ∀ i, 0 ≤ ν i) {p : ℝ} (hp : 0 < p)
    {μ : ι → ℝ} (hμ : Dominated ν p μ) (t : ℝ) : ∑ i, μ i * f i ≤ ru ν f p t := by
  obtain ⟨h0, h1, hd⟩ := hμ
  have e : ∑ i, μ i * f i = t + ∑ i, μ i * (f i - t) := by
    have : ∑ i, μ i * (f i - t) = ∑ i, μ i * f i - t * ∑ i, μ i := by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [this, h1]; ring
  rw [e, ru, add_le_add_iff_left, sum_div]
  refine sum_le_sum fun i _ => ?_
  calc μ i * (f i - t) ≤ μ i * max (f i - t) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (h0 i)
    _ ≤ (ν i / p) * max (f i - t) 0 := mul_le_mul_of_nonneg_right (hd i) (le_max_right _ _)
    _ = ν i * max (f i - t) 0 / p := by ring

theorem tv_le (ν : ι → ℝ) (hν1 : ∑ i, ν i = 1) {p : ℝ} (hp : 0 < p) {μ : ι → ℝ}
    (hμ : Dominated ν p μ) :
    ∑ i, max (μ i - ν i) 0 ≤ 1 - p ∧ (∑ i, |μ i - ν i|) / 2 ≤ 1 - p := by
  obtain ⟨h0, h1, hd⟩ := hμ
  have hpos : ∑ i, max (μ i - ν i) 0 ≤ 1 - p := by
    calc ∑ i, max (μ i - ν i) 0 ≤ ∑ i, (1 - p) * μ i := by
          refine sum_le_sum fun i _ => max_le ?_ (mul_nonneg ?_ (h0 i))
          · have := hd i
            rw [le_div_iff₀ hp] at this
            nlinarith [h0 i]
          · -- 1 - p ≥ 0 : from μ ≤ ν/p summed
            have hs : ∑ i, μ i ≤ ∑ i, ν i / p := sum_le_sum fun i _ => hd i
            rw [← sum_div, h1, hν1, le_div_iff₀ hp] at hs
            linarith
      _ = 1 - p := by rw [← mul_sum, h1, mul_one]
  refine ⟨hpos, ?_⟩
  have habs : ∀ i, |μ i - ν i| = 2 * max (μ i - ν i) 0 - (μ i - ν i) := by
    intro i
    rcases le_total 0 (μ i - ν i) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  have : ∑ i, |μ i - ν i| = 2 * ∑ i, max (μ i - ν i) 0 := by
    rw [sum_congr rfl fun i _ => habs i, sum_sub_distrib, ← mul_sum, sum_sub_distrib, h1, hν1]
    ring
  rw [this]
  linarith

/-- Existence of a `p`-quantile threshold among the values of `f`. -/
theorem exists_threshold [Nonempty ι] (ν f : ι → ℝ) (hν : ∀ i, 0 ≤ ν i)
    (hν1 : ∑ i, ν i = 1) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ t : ℝ, (∑ i ∈ univ.filter (fun i => t < f i), ν i) ≤ p ∧
      p ≤ ∑ i ∈ univ.filter (fun i => t ≤ f i), ν i ∧ ∃ j, f j = t := by
  classical
  set S := univ.filter (fun j => p ≤ ∑ i ∈ univ.filter (fun i => f j ≤ f i), ν i)
  obtain ⟨j0, -, hj0⟩ := exists_min_image univ f univ_nonempty
  have hS : S.Nonempty := by
    refine ⟨j0, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have : univ.filter (fun i => f j0 ≤ f i) = univ :=
      filter_true_of_mem fun i _ => hj0 i (mem_univ i)
    rw [this, hν1]; exact hp1
  obtain ⟨js, hjs, hmax⟩ := exists_max_image S f hS
  refine ⟨f js, ?_, (mem_filter.mp hjs).2, js, rfl⟩
  by_contra hc
  push_neg at hc
  have hne : (univ.filter (fun i => f js < f i)).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    rw [he, sum_empty] at hc
    linarith
  obtain ⟨k, hk, hkmin⟩ := exists_min_image _ f hne
  have hkgt : f js < f k := (mem_filter.mp hk).2
  have hset : univ.filter (fun i => f k ≤ f i) = univ.filter (fun i => f js < f i) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; linarith
    · intro h; exact hkmin i (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hkS : k ∈ S := mem_filter.mpr ⟨mem_univ _, by
    show p ≤ ∑ i ∈ univ.filter (fun i => f k ≤ f i), ν i
    rw [hset]; exact hc.le⟩
  linarith [hmax k hkS]

theorem dominated_attain [Nonempty ι] (ν f : ι → ℝ) (hν : ∀ i, 0 ≤ ν i)
    (hν1 : ∑ i, ν i = 1) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ t : ℝ, ∃ μ : ι → ℝ, Dominated ν p μ ∧ ∑ i, μ i * f i = ru ν f p t := by
  classical
  obtain ⟨t, hgt, hge, -⟩ := exists_threshold ν f hν hν1 hp.le hp1
  set A := ∑ i ∈ univ.filter (fun i => t < f i), ν i with hA
  set B := ∑ i ∈ univ.filter (fun i => f i = t), ν i with hB
  have hAB : ∑ i ∈ univ.filter (fun i => t ≤ f i), ν i = A + B := by
    rw [hA, hB, ← sum_union]
    · congr 1; ext i; simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro h; rcases lt_or_eq_of_le h with h | h
        · exact Or.inl h
        · exact Or.inr h.symm
      · rintro (h | h) <;> linarith
    · rw [disjoint_filter]; intro i _ h1 h2; linarith
  have hB0 : 0 ≤ B := sum_nonneg fun i _ => hν i
  have hge' : p ≤ A + B := by rw [← hAB]; exact hge
  set θ : ℝ := if B = 0 then 0 else (p - A) / B with hθ
  have hθB : θ * B = p - A := by
    by_cases h : B = 0
    · rw [hθ, if_pos h, zero_mul]; linarith [hge', h]
    · rw [hθ, if_neg h, div_mul_cancel₀ _ h]
  have hθ0 : 0 ≤ θ := by
    by_cases h : B = 0
    · rw [hθ, if_pos h]
    · rw [hθ, if_neg h]; exact div_nonneg (by linarith) hB0
  have hθ1 : θ ≤ 1 := by
    by_cases h : B = 0
    · rw [hθ, if_pos h]; norm_num
    · rw [hθ, if_neg h, div_le_one (lt_of_le_of_ne hB0 (Ne.symm h))]; linarith [hge']
  let w : ι → ℝ := fun i => if t < f i then 1 else if f i = t then θ else 0
  have hw0 : ∀ i, 0 ≤ w i := fun i => by
    simp only [w]; split_ifs <;> linarith
  have hw1 : ∀ i, w i ≤ 1 := fun i => by
    simp only [w]; split_ifs <;> linarith
  have hsplit : ∀ g : ι → ℝ, ∑ i, w i * g i =
      ∑ i ∈ univ.filter (fun i => t < f i), g i + θ * ∑ i ∈ univ.filter (fun i => f i = t), g i := by
    intro g
    rw [mul_sum, ← sum_filter_add_sum_filter_not univ (fun i => t < f i)]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      simp only [w, if_pos (mem_filter.mp hi).2, one_mul]
    · rw [← sum_filter_add_sum_filter_not (univ.filter (fun i => ¬ t < f i)) (fun i => f i = t),
        filter_filter]
      have e1 : univ.filter (fun i => ¬ t < f i ∧ f i = t) = univ.filter (fun i => f i = t) := by
        ext i; simp only [mem_filter, mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨by linarith, h⟩
      rw [e1]
      have e2 : ∑ i ∈ (univ.filter (fun i => ¬ t < f i)).filter (fun i => ¬ f i = t),
          w i * g i = 0 := sum_eq_zero fun i hi => by
        simp only [mem_filter, mem_univ, true_and] at hi
        simp only [w, if_neg hi.1, if_neg hi.2, zero_mul]
      rw [e2, add_zero]
      refine sum_congr rfl fun i hi => ?_
      have hi' := (mem_filter.mp hi).2
      simp only [w, if_neg (show ¬ t < f i by linarith), if_pos hi']
  refine ⟨t, fun i => w i * ν i / p,
    ⟨fun i => div_nonneg (mul_nonneg (hw0 i) (hν i)) hp.le, ?_, ?_⟩, ?_⟩
  · show ∑ i, w i * ν i / p = 1
    rw [← sum_div, div_eq_one_iff_eq hp.ne', hsplit ν, ← hA, ← hB, hθB]; ring
  · intro i
    show w i * ν i / p ≤ ν i / p
    rw [div_le_div_iff_of_pos_right hp]
    nlinarith [hw1 i, hν i, hw0 i]
  · -- E_μ f = (∑_{>} ν f + θ t B)/p ; ru = t + (∑_{>} ν f - t A)/p
    have lhs : ∑ i, w i * ν i / p * f i = (∑ i, w i * (ν i * f i)) / p := by
      rw [sum_div]; exact sum_congr rfl fun i _ => by ring
    show ∑ i, w i * ν i / p * f i = ru ν f p t
    have hs2 := hsplit (fun i => ν i * f i)
    rw [lhs, hs2]
    have heq : ∑ i ∈ univ.filter (fun i => f i = t), ν i * f i = t * B := by
      rw [hB, mul_sum]; exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]; ring
    have hpos : ∑ i, ν i * max (f i - t) 0 =
        ∑ i ∈ univ.filter (fun i => t < f i), ν i * f i - t * A := by
      rw [← sum_filter_add_sum_filter_not univ (fun i => t < f i)]
      have z : ∑ i ∈ univ.filter (fun i => ¬ t < f i), ν i * max (f i - t) 0 = 0 :=
        sum_eq_zero fun i hi => by
          have : f i - t ≤ 0 := by have := (mem_filter.mp hi).2; linarith
          rw [max_eq_right this, mul_zero]
      rw [z, add_zero, hA, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [max_eq_left (by have := (mem_filter.mp hi).2; linarith)]; ring
    rw [heq, ru, hpos]
    field_simp
    have : θ * (t * B) = t * (p - A) := by rw [← hθB]; ring
    linarith

theorem cvar_isGreatest [Nonempty ι] (ν f : ι → ℝ) (hν : ∀ i, 0 ≤ ν i)
    (hν1 : ∑ i, ν i = 1) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    IsGreatest {E | ∃ μ, Dominated ν p μ ∧ E = ∑ i, μ i * f i} (⨅ t, ru ν f p t) := by
  obtain ⟨t0, μ0, hd0, he0⟩ := dominated_attain ν f hν hν1 hp hp1
  have hbdd : BddBelow (Set.range (ru ν f p)) :=
    ⟨∑ i, μ0 i * f i, by rintro _ ⟨t, rfl⟩; exact dominated_le ν f hν hp hd0 t⟩
  have hinf : (⨅ t, ru ν f p t) = ∑ i, μ0 i * f i := by
    apply le_antisymm
    · rw [he0]; exact ciInf_le hbdd t0
    · exact le_ciInf fun t => dominated_le ν f hν hp hd0 t
  refine ⟨⟨μ0, hd0, hinf⟩, ?_⟩
  rintro E ⟨μ, hμ, rfl⟩
  exact le_ciInf fun t => dominated_le ν f hν hp hμ t

end CollatzConjecture.ChunkCVaR
