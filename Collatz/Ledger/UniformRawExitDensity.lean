import Collatz.Ledger.BeforeLowInverseMass
import Collatz.Ledger.RawExitAncestorCount

/-! # Uniform raw ancestry from the actual first odd low landings -/

namespace CollatzConjecture

open Finset Filter Function
open scoped Classical Topology

def reachesTargetAfterLow (R z n : ℕ) : Prop :=
  ∃ a, firstOddLanding R n = some a ∧ reachesTarget z a

theorem reachesTarget_iff_before_or_afterLow (R z n : ℕ) :
    reachesTarget z n ↔ reachesTargetBeforeLow R z n ∨ reachesTargetAfterLow R z n := by
  constructor
  · rintro ⟨t, ht⟩
    by_cases h : ∃ j, collatzStep^[j] n ≤ R ∧ Odd (collatzStep^[j] n)
    · by_cases hk : Nat.find h ≤ t
      · right
        refine ⟨collatzStep^[Nat.find h] n, by simp [firstOddLanding,h], t - Nat.find h, ?_⟩
        rwa [← iterate_add_apply, Nat.sub_add_cancel hk]
      · left
        exact ⟨t, ht, fun j hj hlow => hk ((Nat.find_min' h hlow).trans hj)⟩
    · exact Or.inl ⟨t, ht, fun j _ hj => h ⟨j,hj⟩⟩
  · rintro (⟨t, ht, _⟩ | ⟨a, ha, hza⟩)
    · exact ⟨t, ht⟩
    · exact reachesTarget_of_firstOddLanding ha hza

theorem not_before_and_afterLow_of_unbounded {R z n : ℕ} (hz : HasUnboundedOrbit z) :
    ¬ (reachesTargetBeforeLow R z n ∧ reachesTargetAfterLow R z n) := by
  rintro ⟨⟨t, ht, hprior⟩, a, ha, u, hu⟩
  have h : ∃ j, collatzStep^[j] n ≤ R ∧ Odd (collatzStep^[j] n) := by
    by_contra hh
    simp [firstOddLanding, hh] at ha
  have ha' : collatzStep^[Nat.find h] n = a := by
    simpa [firstOddLanding,h] using ha
  have hlt : t < Nat.find h := lt_of_not_ge fun hle => hprior _ hle (Nat.find_spec h)
  have hlate : collatzStep^[u + Nat.find h] n = z := by rw [iterate_add_apply, ha', hu]
  have hre : collatzStep^[u + Nat.find h - t] z = z := by
    conv_lhs => rw [← ht, ← iterate_add_apply, Nat.sub_add_cancel (by omega)]
    exact hlate
  obtain ⟨B, hB⟩ := orbit_bounded_of_repeat (show 0 < u + Nat.find h - t by omega)
    (show collatzStep^[0] z = collatzStep^[u+Nat.find h-t] z by simpa using hre.symm)
  obtain ⟨j, hj⟩ := hz B
  exact Nat.not_lt_of_ge (hB j) hj

noncomputable def oddLandingCellFraction (R a X : ℕ) : ℝ :=
  positiveStartsFraction (fun n => Odd n ∧ firstOddLanding R n = some a) X

noncomputable def oddAfterLowFraction (R z X : ℕ) : ℝ :=
  positiveStartsFraction (fun n => Odd n ∧ reachesTargetAfterLow R z n) X

noncomputable def oddBeforeLowFraction (R z X : ℕ) : ℝ :=
  positiveStartsFraction (fun n => Odd n ∧ reachesTargetBeforeLow R z n) X

private noncomputable def ancestralLowLabels (R z : ℕ) : Finset ℕ :=
  (range (R+1)).filter (reachesTarget z)

private noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

private theorem positiveStartsFraction_as_sum (P : ℕ → Prop) (X : ℕ) :
    positiveStartsFraction P X = (∑ i ∈ range X, ind (P (i+1))) / X := by
  classical
  simp [positiveStartsFraction, ind]

theorem oddAfterLowFraction_eq_sum (R z X : ℕ) :
    oddAfterLowFraction R z X =
      ∑ a ∈ ancestralLowLabels R z, oddLandingCellFraction R a X := by
  unfold oddAfterLowFraction oddLandingCellFraction
  simp only [positiveStartsFraction_as_sum, ← sum_div]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : Odd (i+1) ∧ reachesTargetAfterLow R z (i+1)
  · obtain ⟨ho, a, ha, hza⟩ := h
    have har := (firstOddLanding_some_spec ha).1
    have ham : a ∈ ancestralLowLabels R z :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),hza⟩
    rw [sum_eq_single_of_mem a ham]
    · have hs : reachesTargetAfterLow R z (i+1) := ⟨a,ha,hza⟩
      simp [ind,ho,hs,ha]
    · intro b _ hba
      have hnb : firstOddLanding R (i+1) ≠ some b := fun hb =>
        hba (Option.some.inj (hb.symm.trans ha))
      simp [ind, hnb]
  · have hzero : (∑ a ∈ ancestralLowLabels R z,
          ind (Odd (i+1) ∧ firstOddLanding R (i+1) = some a)) = 0 := by
      apply sum_eq_zero
      intro a ha
      have hza := (mem_filter.mp ha).2
      have hn : ¬(Odd (i+1) ∧ firstOddLanding R (i+1) = some a) :=
        fun he => h ⟨he.1,a,he.2,hza⟩
      simp only [ind, ite_eq_right hn]
    rw [hzero]
    exact ite_eq_right h

theorem oddPredecessorFraction_low_bracket (R z X : ℕ) :
    oddAfterLowFraction R z X ≤ oddPredecessorFraction z X ∧
    oddPredecessorFraction z X ≤ oddAfterLowFraction R z X + oddBeforeLowFraction R z X := by
  unfold oddAfterLowFraction oddBeforeLowFraction oddPredecessorFraction
  constructor
  · exact positiveStartsFraction_mono (fun n hn =>
      ⟨hn.1,(reachesTarget_iff_before_or_afterLow R z n).2 (Or.inr hn.2)⟩) X
  · simp only [positiveStartsFraction_as_sum, ← add_div, ← sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro i _
    have hp := reachesTarget_iff_before_or_afterLow R z (i+1)
    by_cases ho : Odd (i+1) <;>
      by_cases hb : reachesTargetBeforeLow R z (i+1) <;>
      by_cases ha : reachesTargetAfterLow R z (i+1) <;> simp [ind,ho,hb,ha,hp]

theorem oddPredecessorFraction_low_eq_of_unbounded (R X : ℕ) {z : ℕ}
    (hz : HasUnboundedOrbit z) :
    oddPredecessorFraction z X = oddAfterLowFraction R z X + oddBeforeLowFraction R z X := by
  unfold oddPredecessorFraction oddBeforeLowFraction oddAfterLowFraction
  simp only [positiveStartsFraction_as_sum, ← add_div, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  have hp := reachesTarget_iff_before_or_afterLow R z (i+1)
  by_cases ho : Odd (i+1) <;>
    by_cases hb : reachesTargetBeforeLow R z (i+1) <;>
    by_cases ha : reachesTargetAfterLow R z (i+1) <;> simp [ind,ho,hb,ha,hp]
  exact False.elim (not_before_and_afterLow_of_unbounded hz ⟨hb,ha⟩)

theorem oddPredecessorFraction_eq_afterLow_of_le {R z : ℕ} (hz : Odd z) (hR : z ≤ R) (X : ℕ) :
    oddPredecessorFraction z X = oddAfterLowFraction R z X := by
  have hzero : oddBeforeLowFraction R z X = 0 := by
    rw [oddBeforeLowFraction, positiveStartsFraction_as_sum]
    have hs : (∑ i ∈ range X, ind (Odd (i+1) ∧ reachesTargetBeforeLow R z (i+1))) = 0 := by
      apply sum_eq_zero
      intro i _
      unfold ind
      apply ite_eq_right
      rintro ⟨_, t, ht, hprior⟩
      apply hprior t le_rfl
      rw [ht]
      exact ⟨hR,hz⟩
    rw [hs, zero_div]
  have hbr := oddPredecessorFraction_low_bracket R z X
  linarith only [hzero,hbr.1,hbr.2]

private theorem tendsto_finite_sum {A : Finset ℕ} {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (h : ∀ a ∈ A, Tendsto (f a) atTop (𝓝 (g a))) :
    Tendsto (fun X => ∑ a ∈ A, f a X) atTop (𝓝 (∑ a ∈ A, g a)) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih (fun b hb => h b (mem_insert_of_mem hb)))

noncomputable def oddLandingLimitSum (w : ℕ → ℕ → ℝ) (R z : ℕ) : ℝ :=
  ∑ a ∈ ancestralLowLabels R z, w R a

theorem tendsto_oddAfterLowFraction (w : ℕ → ℕ → ℝ)
    (hcell : ∀ R a, Tendsto (oddLandingCellFraction R a) atTop (𝓝 (w R a))) (R z : ℕ) :
    Tendsto (oddAfterLowFraction R z) atTop (𝓝 (oddLandingLimitSum w R z)) := by
  have he : oddAfterLowFraction R z = fun X => ∑ a ∈ ancestralLowLabels R z, oddLandingCellFraction R a X :=
    funext (oddAfterLowFraction_eq_sum R z)
  rw [he]
  exact tendsto_finite_sum (fun a _ => hcell R a)

theorem tendsto_oddPredecessorFraction_of_landing_cells (w : ℕ → ℕ → ℝ)
    (hcell : ∀ R a, Tendsto (oddLandingCellFraction R a) atTop (𝓝 (w R a)))
    {z : ℕ} (hz : Odd z) :
    Tendsto (oddPredecessorFraction z) atTop (𝓝 (oddLandingLimitSum w z z)) := by
  have he : oddPredecessorFraction z = oddAfterLowFraction z z :=
    funext (oddPredecessorFraction_eq_afterLow_of_le hz le_rfl)
  rw [he]
  exact tendsto_oddAfterLowFraction w hcell z z

theorem abs_oddAfterLowFraction_sub_limitSum_le (w : ℕ → ℕ → ℝ) (R z X : ℕ) :
    |oddAfterLowFraction R z X - oddLandingLimitSum w R z| ≤
      ∑ a ∈ range (R+1), |oddLandingCellFraction R a X - w R a| := by
  rw [oddAfterLowFraction_eq_sum, oddLandingLimitSum, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _))

theorem oddLandingLimitSum_le_density_le_of_beforeLow (w : ℕ → ℕ → ℝ)
    (hcell : ∀ R a, Tendsto (oddLandingCellFraction R a) atTop (𝓝 (w R a)))
    {R z : ℕ} (hz : Odd z) {e : ℝ} (hbefore : ∀ᶠ X in atTop, oddBeforeLowFraction R z X ≤ e) :
    oddLandingLimitSum w R z ≤ oddLandingLimitSum w z z ∧
      oddLandingLimitSum w z z ≤ oddLandingLimitSum w R z + e := by
  have hL := tendsto_oddAfterLowFraction w hcell R z
  have hD := tendsto_oddPredecessorFraction_of_landing_cells w hcell hz
  refine ⟨le_of_tendsto_of_tendsto' hL hD (fun X => (oddPredecessorFraction_low_bracket R z X).1), ?_⟩
  apply le_of_tendsto_of_tendsto hD (hL.add tendsto_const_nhds)
  filter_upwards [hbefore] with X hX
  exact (oddPredecessorFraction_low_bracket R z X).2.trans (add_le_add le_rfl hX)

private theorem tendsto_abs_sub_limit {f : ℕ → ℝ} {c : ℝ} (hf : Tendsto f atTop (𝓝 c)) :
    Tendsto (fun X => |f X - c|) atTop (𝓝 0) := by
  have hc : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
  simpa only [Function.comp_def, sub_self, abs_zero] using (continuous_abs.tendsto (c-c)).comp (hf.sub hc)

/-- The only outside inputs are convergence of each fixed first odd landing
cell and a uniform bound for reaching a high target before a low landing.
All odd fixed-target limits follow from the cell input itself. -/
theorem oddPredecessorFraction_uniform_tendsto_of_beforeLow (w : ℕ → ℕ → ℝ)
    (hcell : ∀ R a, Tendsto (oddLandingCellFraction R a) atTop (𝓝 (w R a)))
    (hbefore : ∀ e : ℝ, 0 < e → ∃ R M : ℕ, ∀ X z, M ≤ X → M ≤ z → Odd z →
      oddBeforeLowFraction R z X ≤ e) :
    ∀ e : ℝ, 0 < e → ∀ᶠ X in atTop, ∀ z, Odd z →
      |oddPredecessorFraction z X - oddLandingLimitSum w z z| < e := by
  intro e he
  obtain ⟨R, M, hR⟩ := hbefore (e/3) (by positivity)
  have hsum : Tendsto (fun X => ∑ a ∈ range (R+1), |oddLandingCellFraction R a X - w R a|)
      atTop (𝓝 0) := by
    have ht := tendsto_finite_sum (A := range (R+1)) (g := fun _ => 0)
      (f := fun a X => |oddLandingCellFraction R a X-w R a|) (fun a _ => tendsto_abs_sub_limit (hcell R a))
    simpa using ht
  have hsmall := (tendsto_order.1 hsum).2 (e/3) (by positivity)
  let Low := (range M).filter Odd
  have hLow : ∀ᶠ X in atTop, ∀ z ∈ Low, |oddPredecessorFraction z X - oddLandingLimitSum w z z| < e := by
    apply (eventually_all_finset Low).2
    intro z hz
    have ho := (mem_filter.mp hz).2
    have hd := tendsto_oddPredecessorFraction_of_landing_cells w hcell ho
    exact (tendsto_order.1 (tendsto_abs_sub_limit hd)).2 _ he
  filter_upwards [hsmall,hLow,eventually_ge_atTop M] with X hs hl hXM z hz
  by_cases hzM : M ≤ z
  · have hbeforeZ : ∀ᶠ N in atTop, oddBeforeLowFraction R z N ≤ e/3 :=
      (eventually_ge_atTop M).mono (fun N hNM => hR N z hNM hzM hz)
    have hband := oddLandingLimitSum_le_density_le_of_beforeLow w hcell hz hbeforeZ
    have hclose := abs_lt.mp ((abs_oddAfterLowFraction_sub_limitSum_le w R z X).trans_lt hs)
    have hbr := oddPredecessorFraction_low_bracket R z X
    have hE := hR X z hXM hzM hz
    exact abs_lt.mpr ⟨by linarith only [hband.2, hclose.1, hbr.1, he],
      by linarith only [hband.1, hclose.2, hbr.2, hE, he]⟩
  · apply hl z
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_not_ge hzM),hz⟩

/-- Among the labels reached by finitely many low starts, only boundedly
many can be on a path to one fixed target. This also covers a periodic target. -/
theorem eventually_no_low_bridge_to_fixed_target (R y : ℕ) :
    ∀ᶠ z in atTop, ∀ a ≤ R, reachesTarget y z → ¬reachesTarget z a := by
  have each (a : ℕ) : ∀ᶠ z in atTop, reachesTarget y z → ¬reachesTarget z a := by
    by_cases ha : reachesTarget y a
    · obtain ⟨t, ht⟩ := ha
      let P := ∑ j ∈ range (t+1), collatzStep^[j] a
      have hP (i : ℕ) (hi : i ≤ t) : collatzStep^[i] a ≤ P :=
        single_le_sum (f := fun j : ℕ => collatzStep^[j] a) (fun _ _ => Nat.zero_le _)
          (mem_range.mpr (Nat.lt_succ_of_le hi))
      by_cases hy : HasBoundedOrbit y
      · obtain ⟨B, hB⟩ := hy
        apply eventually_atTop.2
        refine ⟨P+B+1, ?_⟩
        rintro z hz hzy ⟨i, hi⟩
        by_cases hit : i ≤ t
        · have hp := hP i hit
          omega
        · have htail : collatzStep^[i-t] y = z := by
            rw [← ht, ← iterate_add_apply, Nat.sub_add_cancel (by omega : t ≤ i), hi]
          have hb := hB (i-t)
          omega
      · apply eventually_atTop.2
        refine ⟨P+1, ?_⟩
        rintro z hz ⟨j, hj⟩ ⟨i, hi⟩
        have hit : t < i := by
          by_contra! hu
          have hp := hP i hu
          omega
        have htail : collatzStep^[i-t] y = z := by
          rw [← ht, ← iterate_add_apply, Nat.sub_add_cancel hit.le, hi]
        have hret : collatzStep^[j+(i-t)] y = y := by
          rw [iterate_add_apply, htail, hj]
        apply hy
        exact orbit_bounded_of_repeat (show 0 < j+(i-t) by omega)
          (show collatzStep^[0] y = collatzStep^[j+(i-t)] y by simpa using hret.symm)
    · exact Eventually.of_forall (fun z hzy haz => by
        obtain ⟨i, hi⟩ := haz
        obtain ⟨j, hj⟩ := hzy
        exact ha ⟨j+i, by rw [iterate_add_apply, hi, hj]⟩)
  have hall := (eventually_all_finset (range (R+1))).2 (fun a _ => each a)
  exact hall.mono (fun z hz a ha => hz a (mem_range.mpr (by omega)))

/-- The uniform before-low estimate already forces upper bounds for all
high points on a prehistory to a fixed target, uniformly in source cutoff. -/
theorem oddPredecessorFraction_small_on_high_prehistory
    (hbefore : ∀ e : ℝ, 0 < e → ∃ R M : ℕ, ∀ X z, M ≤ X → M ≤ z → Odd z →
      oddBeforeLowFraction R z X ≤ e) (y : ℕ) :
    ∀ e : ℝ, 0 < e → ∃ M : ℕ, ∀ X z, M ≤ X → M ≤ z → Odd z → reachesTarget y z →
      oddPredecessorFraction z X ≤ e := by
  intro e he
  obtain ⟨R, M, hb⟩ := hbefore e he
  obtain ⟨D,hD⟩ := eventually_atTop.1 (eventually_no_low_bridge_to_fixed_target R y)
  refine ⟨max M D, ?_⟩
  intro X z hX hz ho hzy
  have hzero : ancestralLowLabels R z = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro a ha
    obtain ⟨hr,haz⟩ := mem_filter.mp ha
    exact hD z (le_trans (le_max_right _ _) hz) a (Nat.lt_succ_iff.mp (mem_range.mp hr)) hzy haz
  have haf : oddAfterLowFraction R z X = 0 := by
    rw [oddAfterLowFraction_eq_sum,hzero,sum_empty]
  have hh := (oddPredecessorFraction_low_bracket R z X).2
  rw [haf, zero_add] at hh
  exact hh.trans (hb X z ((le_max_left _ _).trans hX) ((le_max_left _ _).trans hz) ho)

theorem oddLandingLimitSum_tends_to_zero_on_high_prehistory (w : ℕ → ℕ → ℝ)
    (hcell : ∀ R a, Tendsto (oddLandingCellFraction R a) atTop (𝓝 (w R a)))
    (hbefore : ∀ e : ℝ, 0 < e → ∃ R M : ℕ, ∀ X z, M ≤ X → M ≤ z → Odd z →
      oddBeforeLowFraction R z X ≤ e) (y : ℕ) :
    ∀ e : ℝ, 0 < e → ∀ᶠ z in atTop, Odd z → reachesTarget y z → oddLandingLimitSum w z z ≤ e := by
  intro e he
  obtain ⟨M,hM⟩ := oddPredecessorFraction_small_on_high_prehistory hbefore y e he
  filter_upwards [eventually_ge_atTop M] with z hz ho hzy
  apply le_of_tendsto (tendsto_oddPredecessorFraction_of_landing_cells w hcell ho)
  exact (eventually_ge_atTop M).mono (fun X hx => hM X z hx hz ho hzy)

#print axioms reachesTarget_iff_before_or_afterLow
#print axioms not_before_and_afterLow_of_unbounded
#print axioms oddAfterLowFraction_eq_sum
#print axioms oddPredecessorFraction_low_bracket
#print axioms oddPredecessorFraction_low_eq_of_unbounded
#print axioms oddPredecessorFraction_eq_afterLow_of_le
#print axioms tendsto_oddAfterLowFraction
#print axioms tendsto_oddPredecessorFraction_of_landing_cells
#print axioms abs_oddAfterLowFraction_sub_limitSum_le
#print axioms oddLandingLimitSum_le_density_le_of_beforeLow
#print axioms oddPredecessorFraction_uniform_tendsto_of_beforeLow
#print axioms eventually_no_low_bridge_to_fixed_target
#print axioms oddPredecessorFraction_small_on_high_prehistory
#print axioms oddLandingLimitSum_tends_to_zero_on_high_prehistory

end CollatzConjecture
