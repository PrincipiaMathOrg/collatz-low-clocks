import Mathlib

/-!
Capped-interval (greedy cheapest-first) lemma, abstract core.

For a finite index type and `vl ≤ vh` pointwise, the feasible set
`{v | vl ≤ v ≤ vh pointwise, ulo ≤ ∑ v ≤ uhi}` is nonempty under the
feasibility hypotheses `ulo ≤ uhi`, `∑ vl ≤ uhi`, `ulo ≤ ∑ vh`
(segment from `vl` to `vh`), compact (closed subset of the product of
intervals), and therefore every linear objective `∑ cf i * v i` attains
both a minimum (cheapest-first minimizer) and a maximum on it.  No
algorithm is formalized; existence is by compactness.

The pin16 YCAP row application and every link to
`noDivergentOrbit`/`noNontrivialCycle` remain unproved here.
-/

namespace CappedInterval

open Finset

variable {ι : Type*} [Fintype ι] {vl vh cf : ι → ℝ} {ulo uhi : ℝ}

/-- Feasible capped vector: in the box, with sum in the window. -/
def Feasible (vl vh : ι → ℝ) (ulo uhi : ℝ) (v : ι → ℝ) : Prop :=
  (∀ i, vl i ≤ v i ∧ v i ≤ vh i) ∧ ulo ≤ ∑ i, v i ∧ ∑ i, v i ≤ uhi

theorem feasible_nonempty (hvlvh : ∀ i, vl i ≤ vh i)
    (hwin : ulo ≤ uhi) (h1 : ∑ i, vl i ≤ uhi) (h2 : ulo ≤ ∑ i, vh i) :
    ∃ v, Feasible vl vh ulo uhi v := by
  have hsum : ∑ i, vl i ≤ ∑ i, vh i :=
    Finset.sum_le_sum fun i _ => hvlvh i
  set T := max ulo (∑ i, vl i) with hT
  have hTlo : ulo ≤ T := le_max_left _ _
  have hTvl : ∑ i, vl i ≤ T := le_max_right _ _
  have hThi : T ≤ uhi := max_le hwin h1
  have hTvh : T ≤ ∑ i, vh i := max_le h2 hsum
  by_cases hdeg : ∑ i, vh i = ∑ i, vl i
  · refine ⟨vl, fun i => ⟨le_rfl, hvlvh i⟩, ?_, h1⟩
    have hTeq : T = ∑ i, vl i := le_antisymm (by rw [← hdeg]; exact hTvh) hTvl
    linarith [hTlo, hTeq]
  · set t := (T - ∑ i, vl i) / (∑ i, vh i - ∑ i, vl i) with ht
    have hpos : 0 < ∑ i, vh i - ∑ i, vl i := by
      have : ∑ i, vl i < ∑ i, vh i := lt_of_le_of_ne hsum (Ne.symm hdeg)
      linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one hpos]
      linarith
    refine ⟨fun i => vl i + t * (vh i - vl i), fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · have : 0 ≤ t * (vh i - vl i) :=
        mul_nonneg ht0 (by linarith [hvlvh i])
      linarith
    · have : t * (vh i - vl i) ≤ vh i - vl i := by
        have h := mul_le_mul_of_nonneg_right ht1 (by linarith [hvlvh i] : (0:ℝ) ≤ vh i - vl i)
        simpa using h
      linarith
    · have hsumv : ∑ i, (vl i + t * (vh i - vl i)) = T := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hdiff : ∑ i, (vh i - vl i) = ∑ i, vh i - ∑ i, vl i :=
          Finset.sum_sub_distrib _ _
        rw [hdiff, ht, div_mul_cancel₀ _ (ne_of_gt hpos)]
        ring
      rw [hsumv]; exact hTlo
    · have hsumv : ∑ i, (vl i + t * (vh i - vl i)) = T := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hdiff : ∑ i, (vh i - vl i) = ∑ i, vh i - ∑ i, vl i :=
          Finset.sum_sub_distrib _ _
        rw [hdiff, ht, div_mul_cancel₀ _ (ne_of_gt hpos)]
        ring
      rw [hsumv]; exact hThi

private theorem feasible_set_eq :
    {v : ι → ℝ | Feasible vl vh ulo uhi v} =
      (Set.univ.pi fun i => Set.Icc (vl i) (vh i)) ∩
        {v | ulo ≤ ∑ i, v i} ∩ {v | ∑ i, v i ≤ uhi} := by
  ext v
  simp [Feasible, Set.mem_pi, Pi.le_def, and_assoc, forall_and]

private theorem isCompact_feasible :
    IsCompact {v : ι → ℝ | Feasible vl vh ulo uhi v} := by
  rw [feasible_set_eq]
  have hpi : IsCompact (Set.univ.pi fun i => Set.Icc (vl i) (vh i)) :=
    isCompact_univ_pi fun i => isCompact_Icc
  have hcont : Continuous fun v : ι → ℝ => ∑ i, v i := by fun_prop
  have hclosed1 : IsClosed {v : ι → ℝ | ulo ≤ ∑ i, v i} :=
    isClosed_le continuous_const hcont
  have hclosed2 : IsClosed {v : ι → ℝ | ∑ i, v i ≤ uhi} :=
    isClosed_le hcont continuous_const
  exact (hpi.inter_right hclosed1).inter_right hclosed2

private theorem continuous_objective :
    Continuous fun v : ι → ℝ => ∑ i, cf i * v i := by fun_prop

/-- Cheapest-first minimizer exists (by compactness, no algorithm). -/
theorem exists_minimizer (hvlvh : ∀ i, vl i ≤ vh i)
    (hwin : ulo ≤ uhi) (h1 : ∑ i, vl i ≤ uhi) (h2 : ulo ≤ ∑ i, vh i) :
    ∃ v, Feasible vl vh ulo uhi v ∧
      ∀ w, Feasible vl vh ulo uhi w →
        ∑ i, cf i * v i ≤ ∑ i, cf i * w i := by
  obtain ⟨v₀, hv₀⟩ := feasible_nonempty hvlvh hwin h1 h2
  obtain ⟨v, hv, hmin⟩ := isCompact_feasible.exists_isMinOn
    ⟨v₀, hv₀⟩ continuous_objective.continuousOn
  exact ⟨v, hv, fun w hw => hmin hw⟩

/-- Symmetric maximizer exists. -/
theorem exists_maximizer (hvlvh : ∀ i, vl i ≤ vh i)
    (hwin : ulo ≤ uhi) (h1 : ∑ i, vl i ≤ uhi) (h2 : ulo ≤ ∑ i, vh i) :
    ∃ v, Feasible vl vh ulo uhi v ∧
      ∀ w, Feasible vl vh ulo uhi w →
        ∑ i, cf i * w i ≤ ∑ i, cf i * v i := by
  obtain ⟨v₀, hv₀⟩ := feasible_nonempty hvlvh hwin h1 h2
  obtain ⟨v, hv, hmax⟩ := isCompact_feasible.exists_isMaxOn
    ⟨v₀, hv₀⟩ continuous_objective.continuousOn
  exact ⟨v, hv, fun w hw => hmax hw⟩

/-- Corollary: every feasible objective value lies between attained
minimum and maximum values. -/
theorem objective_mem_Icc (hvlvh : ∀ i, vl i ≤ vh i)
    (hwin : ulo ≤ uhi) (h1 : ∑ i, vl i ≤ uhi) (h2 : ulo ≤ ∑ i, vh i) :
    ∃ lo hi : ℝ,
      (∃ v, Feasible vl vh ulo uhi v ∧ ∑ i, cf i * v i = lo) ∧
      (∃ v, Feasible vl vh ulo uhi v ∧ ∑ i, cf i * v i = hi) ∧
      ∀ w, Feasible vl vh ulo uhi w →
        lo ≤ ∑ i, cf i * w i ∧ ∑ i, cf i * w i ≤ hi := by
  obtain ⟨vmin, hvmin, hmin⟩ := exists_minimizer hvlvh hwin h1 h2
  obtain ⟨vmax, hvmax, hmax⟩ := exists_maximizer hvlvh hwin h1 h2
  exact ⟨∑ i, cf i * vmin i, ∑ i, cf i * vmax i,
    ⟨vmin, hvmin, rfl⟩, ⟨vmax, hvmax, rfl⟩,
    fun w hw => ⟨hmin w hw, hmax w hw⟩⟩

end CappedInterval
