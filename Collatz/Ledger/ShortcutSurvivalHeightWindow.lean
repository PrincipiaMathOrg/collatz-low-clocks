import Collatz.Ledger.HighInverseEscapeCriterion
import Collatz.Ledger.InfiniteCoefficientStopping
import Collatz.Ledger.ShortcutEndpointHarmonic

/-! # Reciprocal mass at bounded heights in a low-correction escaping tail -/

namespace CollatzConjecture

open Filter Finset Function
open scoped Topology

/-- All the log correction along a shortcut orbit, when that sum converges. -/
noncomputable def shortcutTotalCorrection (n : ℕ) : ℝ :=
  ∑' j : ℕ, shortcutLogCorrection (shortcutStep^[j] n)

private theorem positive_shortcut_state {n : ℕ} (hn : 0 < n) (j : ℕ) :
    0 < shortcutStep^[j] n := by
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate j n
  exact hi ▸ iterate_collatzStep_pos hn i

private theorem unbounded_shortcut_state {n : ℕ} (hu : HasUnboundedOrbit n) (j : ℕ) :
    HasUnboundedOrbit (shortcutStep^[j] n) := by
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate j n
  exact hi ▸ hasUnboundedOrbit_iterate hu i

private theorem correctionSummable {n : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n) :
    Summable (fun j : ℕ => shortcutLogCorrection (shortcutStep^[j] n)) := by
  refine Summable.of_nonneg_of_le (fun _ => shortcutLogCorrection_nonneg _) ?_
    (summable_shortcutReciprocals_of_unbounded hn hu)
  intro j
  have hp : (0 : ℝ) < shortcutStep^[j] n := by exact_mod_cast positive_shortcut_state hn j
  exact (shortcutLogCorrection_le _).trans
    (div_le_div_of_nonneg_left zero_le_one hp (by linarith))

/-- The total correction splits exactly at any finite shortcut time on escape. -/
theorem shortcutTotalCorrection_split {n : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n) (m : ℕ) :
    shortcutPrefixCorrection m n + shortcutTotalCorrection (shortcutStep^[m] n) =
      shortcutTotalCorrection n := by
  simpa only [shortcutPrefixCorrection, shortcutTotalCorrection, iterate_add_apply] using
    (correctionSummable hn hu).sum_add_tsum_nat_add m

private theorem first_odd_not_higher {n : ℕ} (hn : 0 < n) :
    ∃ j, Odd (shortcutStep^[j] n) ∧ shortcutStep^[j] n ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases he : Even n
    · have hstep : shortcutStep n = n / 2 := by simp [shortcutStep, he]
      have hmod := Nat.even_iff.mp he
      have hlt : shortcutStep n < n := by rw [hstep]; omega
      obtain ⟨j, hodd, hle⟩ := ih (shortcutStep n) hlt (by rw [hstep]; omega)
      refine ⟨j + 1, ?_, ?_⟩
      · simpa only [iterate_succ_apply] using hodd
      · rw [iterate_succ_apply]
        exact hle.trans hlt.le
    · exact ⟨0, by simpa using Nat.not_even_iff_odd.mp he, by simp⟩

private theorem odd_correction_ge_reciprocal {n : ℕ} (hn : Odd n) :
    1 / (4 * (n : ℝ)) ≤ shortcutLogCorrection n := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn.pos
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn.pos)
  let x := 1 + 1 / (3 * (n : ℝ))
  have hx : 0 < x := by dsimp [x]; positivity
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
  rw [Real.log_inv] at hlog
  have heq : 1 - x⁻¹ = 1 / (3 * (n : ℝ) + 1) := by
    dsimp [x]
    field_simp
    ring
  have hlow : 1 / (4 * (n : ℝ)) ≤ 1 / (3 * (n : ℝ) + 1) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  rw [shortcutLogCorrection, ite_eq_right (Nat.not_even_iff_odd.mpr hn)]
  change 1 / (4 * (n : ℝ)) ≤ Real.log x
  linarith only [hlog, heq, hlow]

/-- A single shortcut step cannot reduce the remaining correction by more
than a factor four on an escaping positive orbit. -/
theorem shortcutTotalCorrection_le_four_mul_next {n : ℕ} (hn : 0 < n)
    (hu : HasUnboundedOrbit n) : shortcutTotalCorrection n ≤ 4 * shortcutTotalCorrection (shortcutStep n) := by
  have hsplit := shortcutTotalCorrection_split hn hu 1
  have hprefix : shortcutPrefixCorrection 1 n = shortcutLogCorrection n := by
    simp [shortcutPrefixCorrection]
  rw [hprefix, iterate_one] at hsplit
  have hnext : 0 < shortcutStep n := by simpa using positive_shortcut_state hn 1
  have hunext : HasUnboundedOrbit (shortcutStep n) := by simpa using unbounded_shortcut_state hu 1
  have hnonneg : 0 ≤ shortcutTotalCorrection (shortcutStep n) :=
    tsum_nonneg (fun _ => shortcutLogCorrection_nonneg _)
  by_cases he : Even n
  · rw [shortcutLogCorrection, ite_eq_left he] at hsplit
    linarith
  · obtain ⟨j, hj, hjle⟩ := first_odd_not_higher hnext
    let v := shortcutStep^[j] (shortcutStep n)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hvR : (0 : ℝ) < v := by exact_mod_cast hj.pos
    have hstep : shortcutStep n ≤ 2 * n := by
      rw [shortcutStep, ite_eq_right he]
      omega
    have hvle : (v : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hjle.trans hstep
    have hpoint : shortcutLogCorrection v ≤ shortcutTotalCorrection (shortcutStep n) := by
      exact (correctionSummable hnext hunext).le_tsum j (fun _ _ => shortcutLogCorrection_nonneg _)
    have h8 : 1 / (8 * (n : ℝ)) ≤ 1 / (4 * (v : ℝ)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have hc := h8.trans ((odd_correction_ge_reciprocal hj).trans hpoint)
    have hupp := shortcutLogCorrection_le n
    have hrel : 1 / (3 * (n : ℝ)) = (8 / 3 : ℝ) * (1 / (8 * (n : ℝ))) := by ring
    rw [hrel] at hupp
    linarith

private theorem correction_prefix_tendsto {n : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n) :
    Tendsto (fun t : ℕ => shortcutPrefixCorrection t n) atTop (𝓝 (shortcutTotalCorrection n)) :=
  (correctionSummable hn hu).hasSum.tendsto_sum_nat

/-- Every sufficiently small positive budget is crossed, retaining a fixed
fraction of it in the remaining correction. -/
theorem exists_shortcut_tail_with_comparable_correction {n : ℕ} (hn : 0 < n)
    (hu : HasUnboundedOrbit n) {τ : ℝ} (hτ : 0 < τ) (hsmall : τ < shortcutTotalCorrection n) :
    ∃ i : ℕ, τ / 4 < shortcutTotalCorrection (shortcutStep^[i] n) ∧
      shortcutTotalCorrection (shortcutStep^[i] n) ≤ τ := by
  have hv : Tendsto (fun i : ℕ => shortcutTotalCorrection (shortcutStep^[i] n)) atTop (𝓝 0) := by
    have hfun : (fun i : ℕ => shortcutTotalCorrection (shortcutStep^[i] n)) =
        fun i => shortcutTotalCorrection n - shortcutPrefixCorrection i n := by
      funext i
      linarith only [shortcutTotalCorrection_split hn hu i]
    rw [hfun]
    have hc : Tendsto (fun _ : ℕ => shortcutTotalCorrection n) atTop (𝓝 (shortcutTotalCorrection n)) :=
      tendsto_const_nhds
    simpa using hc.sub (correction_prefix_tendsto hn hu)
  have hex : ∃ i : ℕ, shortcutTotalCorrection (shortcutStep^[i] n) ≤ τ := by
    obtain ⟨i, hi⟩ := (hv.eventually (eventually_lt_nhds hτ)).exists
    exact ⟨i, hi.le⟩
  classical
  let i := Nat.find hex
  have hi : shortcutTotalCorrection (shortcutStep^[i] n) ≤ τ := Nat.find_spec hex
  have hip : 0 < i := by
    by_contra! h
    have hz : i = 0 := by omega
    exact (not_le_of_gt hsmall) (by simpa [hz] using hi)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hip.ne'
  have hprev : τ < shortcutTotalCorrection (shortcutStep^[j] n) := by
    by_contra! h
    have hmin := Nat.find_min' hex h
    change i ≤ j at hmin
    omega
  have hnext := shortcutTotalCorrection_le_four_mul_next (positive_shortcut_state hn j)
    (unbounded_shortcut_state hu j)
  change shortcutTotalCorrection (shortcutStep^[j] n) ≤
    4 * shortcutTotalCorrection (shortcutStep (shortcutStep^[j] n)) at hnext
  rw [← iterate_succ_apply' shortcutStep j n, ← hj] at hnext
  exact ⟨i, by linarith only [hprev, hnext], hi⟩

/-- The total log correction is positive even when the orbit begins with halvings. -/
theorem shortcutTotalCorrection_pos_of_unbounded {n : ℕ} (hn : 0 < n)
    (hu : HasUnboundedOrbit n) : 0 < shortcutTotalCorrection n := by
  obtain ⟨j, hj, _⟩ := first_odd_not_higher hn
  have hp : (0 : ℝ) < shortcutStep^[j] n := by exact_mod_cast hj.pos
  exact (show 0 < 1 / (4 * (shortcutStep^[j] n : ℝ)) by positivity).trans_le
    ((odd_correction_ge_reciprocal hj).trans
      ((correctionSummable hn hu).le_tsum j (fun _ _ => shortcutLogCorrection_nonneg _)))

/-- The log correction paid at high labels is small even when the same
trajectory has intervening low labels. -/
theorem shortcutCorrection_highClockSum_le {n k a : ℕ} (hn : 0 < n)
    (hu : HasUnboundedOrbit n) :
    (∑ j ∈ (range k).filter (fun j => 2^a ≤ shortcutStep^[j] n),
      shortcutLogCorrection (shortcutStep^[j] n)) ≤ 300 * (99 / 50 : ℝ)^10 * (99 / 100 : ℝ)^a := by
  let I := (range k).filter (fun j => 2^a ≤ shortcutStep^[j] n)
  have hI : I ⊆ range k := filter_subset ..
  have hs := shortcutReciprocalSum_le_of_dyadicCounts_on hn (C := 3 * (99 / 50 : ℝ)^10)
    (q := 99 / 50) (by positivity) (by norm_num) (by norm_num) (a := a) hI
    (shortcutOrbit_dyadicCount_le_of_oddCountTail
      (injective_shortcutIterates_of_hasUnboundedOrbit hu) shortcutOddCount_high_card_le k)
    (fun j hj => (mem_filter.mp hj).2)
  change (∑ j ∈ I, shortcutLogCorrection (shortcutStep^[j] n)) ≤ _
  calc
    _ ≤ ∑ j ∈ I, 1 / (shortcutStep^[j] n : ℝ) := by
      apply sum_le_sum
      intro j _
      have hp : (0 : ℝ) < shortcutStep^[j] n := by exact_mod_cast positive_shortcut_state hn j
      exact (shortcutLogCorrection_le _).trans
        (div_le_div_of_nonneg_left zero_le_one hp (by linarith))
    _ ≤ _ := by
      norm_num [div_eq_mul_inv] at hs ⊢
      linarith

/-- Escape forces a finite set of odd visits below the indicated dyadic height
with reciprocal mass proportional to the remaining correction budget. All
future finite prefixes from those visits retain the prescribed survival. -/
theorem exists_low_height_reciprocal_mass_of_unbounded {n a : ℕ} (hn : 0 < n)
    (hu : HasUnboundedOrbit n) {τ : ℝ} (hτ : 0 < τ) (hsmall : τ < shortcutTotalCorrection n)
    (hscale : 300 * (99 / 50 : ℝ)^10 * (99 / 100 : ℝ)^a ≤ τ / 16) :
    ∃ z k : ℕ, HasUnboundedOrbit z ∧
      let I := (range k).filter (fun j => Odd (shortcutStep^[j] z) ∧ shortcutStep^[j] z < 2^a)
      τ / 16 ≤ (∑ j ∈ I, 1 / (shortcutStep^[j] z : ℝ)) ∧
      ∀ j ∈ I, 1 / (4 * (shortcutStep^[j] z : ℝ)) ≤ τ ∧
        ∀ m, Real.exp (-τ) ≤ shortcutSurvival m (shortcutStep^[j] z) := by
  obtain ⟨t, hbelow, habove⟩ := exists_shortcut_tail_with_comparable_correction hn hu hτ hsmall
  let z := shortcutStep^[t] n
  have hz : 0 < z := positive_shortcut_state hn t
  have hzu : HasUnboundedOrbit z := unbounded_shortcut_state hu t
  have hquarter : τ / 8 < shortcutTotalCorrection z := by linarith only [hbelow, hτ]
  obtain ⟨k, hk⟩ := ((correction_prefix_tendsto hz hzu).eventually
    (eventually_gt_nhds hquarter)).exists
  let I := (range k).filter (fun j => Odd (shortcutStep^[j] z) ∧ shortcutStep^[j] z < 2^a)
  let J := (range k).filter (fun j => 2^a ≤ shortcutStep^[j] z)
  refine ⟨z, k, hzu, ?_⟩
  change τ / 16 ≤ (∑ j ∈ I, 1 / (shortcutStep^[j] z : ℝ)) ∧ _
  have hsplit : shortcutPrefixCorrection k z =
      (∑ j ∈ I, shortcutLogCorrection (shortcutStep^[j] z)) +
      (∑ j ∈ J, shortcutLogCorrection (shortcutStep^[j] z)) := by
    dsimp only [shortcutPrefixCorrection, I, J]
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hj : 2^a ≤ shortcutStep^[j] z
    · simp [hj, not_lt_of_ge hj]
    · by_cases he : Even (shortcutStep^[j] z)
      · simp [hj, Nat.not_odd_iff_even.mpr he, shortcutLogCorrection, he]
      · simp [hj, lt_of_not_ge hj, Nat.not_even_iff_odd.mp he]
  have hhigh := (shortcutCorrection_highClockSum_le hz hzu (k := k) (a := a)).trans hscale
  have hlow : τ / 16 ≤ ∑ j ∈ I, shortcutLogCorrection (shortcutStep^[j] z) := by
    change τ / 8 < shortcutPrefixCorrection k z at hk
    change (∑ j ∈ J, shortcutLogCorrection (shortcutStep^[j] z)) ≤ τ / 16 at hhigh
    linarith only [hsplit, hk, hhigh]
  refine ⟨hlow.trans (sum_le_sum (fun j _ => ?_)), ?_⟩
  · have hp : (0 : ℝ) < shortcutStep^[j] z := by exact_mod_cast positive_shortcut_state hz j
    exact (shortcutLogCorrection_le _).trans
      (div_le_div_of_nonneg_left zero_le_one hp (by linarith))
  · intro j hj
    have hodd := ((mem_filter.mp hj).2).1
    let v := shortcutStep^[j] z
    have hv := positive_shortcut_state hz j
    have hvu := unbounded_shortcut_state hzu j
    have hq0 : 0 ≤ shortcutPrefixCorrection j z := sum_nonneg (fun _ _ => shortcutLogCorrection_nonneg _)
    have hq : shortcutTotalCorrection v ≤ τ := by
      linarith only [shortcutTotalCorrection_split hz hzu j, hq0, habove]
    have hpoint : shortcutLogCorrection v ≤ shortcutTotalCorrection v := by
      simpa [shortcutTotalCorrection, v] using
        (correctionSummable hv hvu).le_tsum 0 (fun _ _ => shortcutLogCorrection_nonneg _)
    refine ⟨(odd_correction_ge_reciprocal hodd).trans (hpoint.trans hq), ?_⟩
    intro m
    have hnn : 0 ≤ shortcutTotalCorrection (shortcutStep^[m] v) :=
      tsum_nonneg (fun _ => shortcutLogCorrection_nonneg _)
    change Real.exp (-τ) ≤ Real.exp (-shortcutPrefixCorrection m v)
    apply Real.exp_le_exp.mpr
    linarith only [shortcutTotalCorrection_split hv hvu m, hnn, hq]

#print axioms shortcutTotalCorrection_split
#print axioms shortcutTotalCorrection_le_four_mul_next
#print axioms exists_shortcut_tail_with_comparable_correction
#print axioms shortcutTotalCorrection_pos_of_unbounded
#print axioms shortcutCorrection_highClockSum_le
#print axioms exists_low_height_reciprocal_mass_of_unbounded

end CollatzConjecture
