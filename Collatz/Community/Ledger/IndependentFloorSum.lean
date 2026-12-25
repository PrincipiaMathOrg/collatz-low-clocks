import Mathlib
import Collatz.Community.Ledger.RoundedGaussianLaw

/-! # `stepsLaw` is the law of a sum of independent rounded Gaussians

In `RoundedGaussianLaw` (n-a0588468af) the law of the summed displacements of W's schedule was
*represented* by the convolution `stepsLaw ρ qs = ρ q₁ ⋆ ⋯ ⋆ ρ q_r`. Here this becomes a theorem on
an actual probability space.

* `law_add`, `law_add_symm`: for independent `ℤ`-valued `X, Y`,
  `P(X + Y = j) = ∑' k, P(X = k) · P(Y = j - k)` (a countable disjoint union and independence).
* `law_sum_range`: for an independent family `X : ℕ → Ω → ℤ` with `P(X k = j) = ρ (qf k) j`,
  `P(∑_{k<n} X k = j) = stepsLaw ρ ((List.range n).reverse.map qf) j`
  (the newest draw is the head of the list).
* `law_sum_list`: the same for any list `qs`, with the `k`-th draw having law `ρ (qs.reverse.getD k 0)`.
* `floor_law`: if `G` has law `N(μ, v)` then `P(⌊G⌋ = j) = rg μ v j`.
* `stepsLaw_eq_law_floor_sum` (W's discretisation, a sum of floors): for independent `G_k` with laws
  `N(0, q_k/2)`, `qs = [q₁, …, q_r]` (draw `k` has variance `qs.reverse.getD k 0 / 2`),
  `P(∑_{k<r} ⌊G_k⌋ = j) = stepsLaw stepLaw qs j`.

W's index is `J = i + ∑_t ⌊G_t⌋` (W §16: each smoothing step "adds the floor of a centered normal of
variance q/2"), a sum of floors, which is the discretisation used here.
Collatz is not proved; `noNontrivialCycle`, `noDivergentOrbit` are not discharged. -/

namespace CollatzConjecture.IndependentFloorSum
open MeasureTheory ProbabilityTheory CollatzConjecture.IteratedSmoothing
  CollatzConjecture.RoundedGaussianLaw
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Law of a sum of two independent integer variables.** -/
theorem law_add {X Y : Ω → ℤ} (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P)
    (j : ℤ) : P.real {ω | X ω + Y ω = j} =
      conv (fun k => P.real (X ⁻¹' {k})) (fun k => P.real (Y ⁻¹' {k})) j := by
  set E : ℤ → Set Ω := fun k => X ⁻¹' {k} ∩ Y ⁻¹' {j - k} with hE
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro a b hab
    show Disjoint (E a) (E b)
    refine Set.disjoint_left.mpr fun ω ha hb => hab ?_
    simp only [hE, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at ha hb
    rw [← ha.1, ← hb.1]
  have hmeas : ∀ k, MeasurableSet (E k) := fun k =>
    (hX (measurableSet_singleton k)).inter (hY (measurableSet_singleton _))
  have hunion : {ω | X ω + Y ω = j} = ⋃ k, E k := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, hE, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨X ω, rfl, by omega⟩
    · rintro ⟨k, h1, h2⟩
      omega
  have hmul : ∀ k, P (E k) = P (X ⁻¹' {k}) * P (Y ⁻¹' {j - k}) := fun k =>
    hXY.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton k) (measurableSet_singleton _)
  have hne : ∀ k, P (E k) ≠ ⊤ := fun k => measure_ne_top _ _
  rw [measureReal_def, hunion, measure_iUnion hdisj hmeas, ENNReal.tsum_toReal_eq hne]
  unfold conv
  congr 1
  funext k
  rw [hmul, ENNReal.toReal_mul]
  rfl

/-- The same with the second variable as the first factor. -/
theorem law_add_symm {X Y : Ω → ℤ} (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y P) (j : ℤ) : P.real {ω | X ω + Y ω = j} =
      conv (fun k => P.real (Y ⁻¹' {k})) (fun k => P.real (X ⁻¹' {k})) j := by
  have h := law_add hY hX hXY.symm j
  have e : {ω | X ω + Y ω = j} = {ω | Y ω + X ω = j} := by
    ext ω
    simp only [Set.mem_setOf_eq, add_comm]
  rw [e]
  exact h

/-- **The law of `∑_{k<n} X k` is `stepsLaw`** (newest draw first). -/
theorem law_sum_range {X : ℕ → Ω → ℤ} (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    {ρ : ℕ → ℤ → ℝ} (qf : ℕ → ℕ) (hlaw : ∀ k j, P.real (X k ⁻¹' {j}) = ρ (qf k) j) :
    ∀ (n : ℕ) (j : ℤ), P.real {ω | ∑ k ∈ Finset.range n, X k ω = j} =
      stepsLaw ρ ((List.range n).reverse.map qf) j
  | 0, j => by
    simp only [Finset.range_zero, Finset.sum_empty, List.range_zero, List.reverse_nil,
      List.map_nil, stepsLaw, delta0]
    by_cases hj : j = 0
    · subst hj
      simp
    · have hne : (0 : ℤ) ≠ j := Ne.symm hj
      simp [hj, hne]
  | n + 1, j => by
    have hsum : {ω | ∑ k ∈ Finset.range (n + 1), X k ω = j} =
        {ω | (∑ k ∈ Finset.range n, X k ω) + X n ω = j} := by
      ext ω
      simp only [Set.mem_setOf_eq, Finset.sum_range_succ]
    have hind' : IndepFun (fun ω => ∑ k ∈ Finset.range n, X k ω) (X n) P := by
      have h := hind.indepFun_sum_range_succ hX n
      have e : (∑ k ∈ Finset.range n, X k) = fun ω => ∑ k ∈ Finset.range n, X k ω := by
        funext ω
        simp only [Finset.sum_apply]
      rw [e] at h
      exact h
    have hSm : Measurable fun ω => ∑ k ∈ Finset.range n, X k ω :=
      Finset.measurable_sum _ (fun k _ => hX k)
    have hlist : (List.range (n + 1)).reverse.map qf = qf n :: (List.range n).reverse.map qf := by
      simp [List.range_succ]
    rw [hsum, law_add_symm hSm (hX n) hind' j, hlist]
    have h1 : (fun k => P.real (X n ⁻¹' {k})) = ρ (qf n) := funext fun k => hlaw n k
    have h2 : (fun k => P.real ((fun ω => ∑ i ∈ Finset.range n, X i ω) ⁻¹' {k})) =
        stepsLaw ρ ((List.range n).reverse.map qf) :=
      funext fun k => law_sum_range hX hind qf hlaw n k
    rw [h1, h2]
    rfl

/-- `(List.range qs.length).reverse.map (qs.reverse.getD · 0) = qs`. -/
theorem range_reverse_map_getD (qs : List ℕ) :
    (List.range qs.length).reverse.map (fun k => qs.reverse.getD k 0) = qs := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hk : qs.length - 1 - i < qs.reverse.length := by
      rw [List.length_reverse]
      omega
    have e : ((List.range qs.length).reverse)[i]'(by simp; omega) = qs.length - 1 - i := by
      simp [List.getElem_reverse]
    rw [List.getElem_map, e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
      Option.getD_some, List.getElem_reverse]
    congr 1
    omega

/-- **The law of the summed draws of any schedule `qs` is `stepsLaw ρ qs`.** -/
theorem law_sum_list {X : ℕ → Ω → ℤ} (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    {ρ : ℕ → ℤ → ℝ} (qs : List ℕ)
    (hlaw : ∀ k j, P.real (X k ⁻¹' {j}) = ρ (qs.reverse.getD k 0) j) (j : ℤ) :
    P.real {ω | ∑ k ∈ Finset.range qs.length, X k ω = j} = stepsLaw ρ qs j := by
  have h := law_sum_range hX hind (fun k => qs.reverse.getD k 0) hlaw qs.length j
  rw [range_reverse_map_getD] at h
  exact h

/-- If `G` has law `N(μ, v)`, then `P(⌊G⌋ = j) = rg μ v j`. -/
theorem floor_law {G : Ω → ℝ} (hG : Measurable G) {μ : ℝ} {v : ℝ≥0}
    (hlaw : P.map G = gaussianReal μ v) (j : ℤ) :
    P.real ((fun ω => ⌊G ω⌋) ⁻¹' {j}) = rg μ v j := by
  have hs : MeasurableSet {x : ℝ | ⌊x⌋ = j} := by
    rw [floor_set_eq]
    exact measurableSet_Ico
  have e : (fun ω => ⌊G ω⌋) ⁻¹' {j} = G ⁻¹' {x : ℝ | ⌊x⌋ = j} := by
    ext ω
    simp
  rw [e, measureReal_def, ← Measure.map_apply hG hs, hlaw]
  rfl

/-- **W's displacement law is the law of a sum of independent rounded Gaussians.** For a schedule
`qs` and independent measurable `G_k` with `G_k ~ N(0, q_k/2)`, where draw `k` has step
`q_k = qs.reverse.getD k 0`: `P(∑_{k < length qs} ⌊G_k⌋ = j) = stepsLaw stepLaw qs j`. -/
theorem stepsLaw_eq_law_floor_sum {G : ℕ → Ω → ℝ} (hG : ∀ k, Measurable (G k))
    (hind : iIndepFun G P) (qs : List ℕ)
    (hlaw : ∀ k, P.map (G k) = gaussianReal 0 (((qs.reverse.getD k 0 : ℕ) : ℝ≥0) / 2)) (j : ℤ) :
    P.real {ω | ∑ k ∈ Finset.range qs.length, ⌊G k ω⌋ = j} = stepsLaw stepLaw qs j := by
  have hindF : iIndepFun (fun k => fun ω => ⌊G k ω⌋) P :=
    hind.comp (fun _ => Int.floor) (fun _ => Int.measurable_floor)
  have hmF : ∀ k, Measurable fun ω => ⌊G k ω⌋ := fun k => Int.measurable_floor.comp (hG k)
  exact law_sum_list (X := fun k ω => ⌊G k ω⌋) hmF hindF qs
    (fun k j => floor_law (hG k) (hlaw k) j) j

/-- **General means and variances.** For independent `G_k ~ N(μ_k, v_k)`, the law of
`∑_{k<n} ⌊G_k⌋` is the convolution of the rounded laws, newest draw first. -/
theorem law_floor_sum_general {G : ℕ → Ω → ℝ} (hG : ∀ k, Measurable (G k))
    (hind : iIndepFun G P) (μ : ℕ → ℝ) (v : ℕ → ℝ≥0)
    (hlaw : ∀ k, P.map (G k) = gaussianReal (μ k) (v k)) (n : ℕ) (j : ℤ) :
    P.real {ω | ∑ k ∈ Finset.range n, ⌊G k ω⌋ = j} =
      stepsLaw (fun k => rg (μ k) (v k)) ((List.range n).reverse.map id) j := by
  have hindF : iIndepFun (fun k => fun ω => ⌊G k ω⌋) P :=
    hind.comp (fun _ => Int.floor) (fun _ => Int.measurable_floor)
  have hmF : ∀ k, Measurable fun ω => ⌊G k ω⌋ := fun k => Int.measurable_floor.comp (hG k)
  exact law_sum_range (X := fun k ω => ⌊G k ω⌋) hmF hindF (ρ := fun k => rg (μ k) (v k)) id
    (fun k j => floor_law (hG k) (hlaw k) j) n j

end CollatzConjecture.IndependentFloorSum
