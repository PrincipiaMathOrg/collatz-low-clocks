import Collatz.Community.Ledger.ArithmeticHarmonic
import Collatz.Ledger.BasinDensityBridge

/-!
# The harmonic closers are equivalent to the two official steps

old-launch OL1/OL2 (critic-150 confirmed). Let P be the set of
permanent points m ≥ 2 with m ≤ T^t m for every t (T = shortcutStep).

* `dimity_diag_zero_of_noPermanent`. If P is empty, the old-launch
  diagonal dimityA k k tends to 0. Each m below 2^L descends below
  itself at some finite time, so the opening sum below 2^L vanishes
  at a late resolution; `dimity_tail` pays 600ρ^L for the rest.
* `dimity_limit` (OL1). dimityA k k → Λ := Σ_{m ∈ P} 1/⌈m/5⌉
  (`dimityLambda`, a convergent series, Λ ≤ 600). Every m ∈ P is
  3 mod 4 (`permanent_mod_four`) and alive at every resolution.
  `dimityLambda_eq_zero_iff`: Λ = 0 ⇔ the two steps;
  `dimityLambda_pos_iff`: Λ > 0 ⇔ P ≠ ∅.
* `dimity_diag_tfae`. P = ∅ ⇔ dimityA k k → 0 ⇔ cardamomC k k → 0
  ⇔ NoNontrivialCycle ∧ NoDivergentOrbit.
* Converses of the landed closers. Under the two steps each schedule
  holds vacuously, because the diagonal is eventually below ε:
  `dimityHarmonic_iff`, `harmonicSaving_iff` (every width r),
  `cumulativeSaving_iff`, `opportunity_iff`, `dimity_absolute_iff`.

So the harmonic schedules carry no information beyond P = ∅: they
are vacuous when P = ∅ and false (by the landed summability) when not.
-/

namespace CollatzConjecture.Ceiling.HarmonicClosersIff
open Finset Filter Topology PermanentComponentFees FeeAgreementBounds ArithmeticOpening
  ComponentSavings ArithmeticHarmonic ComponentTail CallerMinimumCharge
open scoped Classical

/-- The spine's permanent set P = {m ≥ 2 : ∀ t, m ≤ T^t m}. -/
def Permanent (m : ℕ) : Prop := 2 ≤ m ∧ ∀ t, m ≤ shortcutStep^[t] m

/-- The two official steps. -/
def Steps : Prop := NoNontrivialCycle ∧ NoDivergentOrbit

lemma uniform_time {N : ℕ} {Q : ℕ → ℕ → Prop}
    (h : ∀ m < N, ∃ t, Q m t) : ∃ J, ∀ m < N, ∃ t ≤ J, Q m t := by
  induction N with
  | zero => exact ⟨0, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨J, hJ⟩ := ih fun m hm => h m (by omega)
    obtain ⟨t, ht⟩ := h N (by omega)
    refine ⟨max J t, fun m hm => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
    · obtain ⟨s, hs, q⟩ := hJ m hm
      exact ⟨s, hs.trans (le_max_left _ _), q⟩
    · exact ⟨t, le_max_right _ _, ht⟩

/-- With no permanent point, the opening sum at a fixed cutoff
vanishes at every late enough resolution. -/
lemma dimity_cutoff_zero (h : ∀ m, ¬Permanent m) (L : ℕ) :
    ∃ J, ∀ j ≥ J, dimityA L j = 0 := by
  have d : ∀ m < 2^L, ∃ t, 2 ≤ m → shortcutStep^[t] m < m := by
    intro m _
    by_cases e : 2 ≤ m
    · have := h m
      obtain ⟨t, ht⟩ := not_forall.mp (fun f => this ⟨e, f⟩)
      exact ⟨t, fun _ => lt_of_not_ge ht⟩
    · exact ⟨0, fun f => absurd f e⟩
  obtain ⟨J, hJ⟩ := uniform_time d
  refine ⟨J, fun j hj => ?_⟩
  have : dimitySet L j = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro m hm
    obtain ⟨lt, md, al⟩ := dimity_mem.mp hm
    obtain ⟨t, ht, q⟩ := hJ m lt
    have := al.1 t (ht.trans hj)
    have := q (by omega)
    change m ≤ shortcutStep^[t] m at *
    omega
  rw [dimityA, this, sum_empty]

theorem dimity_diag_zero_of_noPermanent (h : ∀ m, ¬Permanent m) :
    Tendsto (fun k => dimityA k k) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε e
  have ρ1 : cassiaRatio < 1 := cassia_le.trans_lt (by norm_num)
  have g := tendsto_pow_atTop_nhds_zero_of_lt_one cassia_pos.le ρ1
  obtain ⟨L, hL⟩ := eventually_atTop.1 (g.eventually (gt_mem_nhds (show (0:ℝ) < ε/600 by positivity)))
  obtain ⟨J, hJ⟩ := dimity_cutoff_zero h L
  refine ⟨max L J, fun k hk => ?_⟩
  have t := dimity_tail (L := L) (k := k) (j := k) (le_of_max_le_left hk) le_rfl
  rw [hJ k (le_of_max_le_right hk)] at t
  have p := pow_nonneg cassia_pos.le k
  have q := hL L le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dimity_A_pos _ _)]
  linarith

theorem noPermanent_of_steps (h : Steps) : ∀ m, ¬Permanent m := by
  rintro m ⟨two, hm⟩
  obtain ⟨i, hi⟩ := (reachesOne_iff_shortcut m).mp (collatz_of_open_steps h.1 h.2 m (by omega))
  have := hm i
  omega

theorem steps_of_dimity_diag (h : Tendsto (fun k => dimityA k k) atTop (𝓝 0)) : Steps := by
  apply dimity_absolute
  intro ε e K
  obtain ⟨k, hk, b⟩ := ((eventually_ge_atTop K).and (h.eventually (gt_mem_nhds e))).exists
  exact ⟨k, hk, b.le⟩

theorem cardamom_diag_of_dimity_diag (h : Tendsto (fun k => dimityA k k) atTop (𝓝 0)) :
    Tendsto (fun k => cardamomC k k) atTop (𝓝 0) :=
  chicory_test.mpr (collatz_of_open_steps (steps_of_dimity_diag h).1 (steps_of_dimity_diag h).2)

/-- OL1/OL2, cleanest form: P = ∅ ⇔ dimityA k k → 0 ⇔ cardamomC k k → 0 ⇔ the two steps. -/
theorem dimity_diag_tfae :
    [∀ m, ¬Permanent m,
     Tendsto (fun k => dimityA k k) atTop (𝓝 0),
     Tendsto (fun k => cardamomC k k) atTop (𝓝 0),
     Steps].TFAE := by
  tfae_have 1 → 2 := dimity_diag_zero_of_noPermanent
  tfae_have 2 → 4 := steps_of_dimity_diag
  tfae_have 4 → 1 := noPermanent_of_steps
  tfae_have 3 → 4 := fun h => open_steps_of_collatz (chicory_test.mp h)
  tfae_have 4 → 3 := fun h => chicory_test.mpr (collatz_of_open_steps h.1 h.2)
  tfae_finish

theorem steps_iff_noPermanent : Steps ↔ ∀ m, ¬Permanent m :=
  ⟨noPermanent_of_steps, fun h => steps_of_dimity_diag (dimity_diag_zero_of_noPermanent h)⟩

/-- A sequence tending to 0 stays at most ε along the openings K + i. -/
lemma vacuous_openings {D : ℕ → ℝ} (h : Tendsto D atTop (𝓝 0)) {ε : ℝ} (e : 0 < ε) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ i, ¬ ε < D (a i) := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds e))
  exact ⟨fun i => K + i, fun _ _ h => by simpa using h,
    fun i => not_lt.mpr (hK _ (Nat.le_add_right _ _)).le⟩

theorem dimityHarmonic_of_steps (h : Steps) : DimityHarmonic := by
  intro ε e
  obtain ⟨a, l, v⟩ := vacuous_openings
    (dimity_diag_zero_of_noPermanent (noPermanent_of_steps h)) e
  exact ⟨a, 0, l, le_rfl, fun i w => absurd w (v i)⟩

/-- OL2 for the dimity closer. -/
theorem dimityHarmonic_iff : DimityHarmonic ↔ Steps :=
  ⟨dimity_harmonic, dimityHarmonic_of_steps⟩

lemma componentD_tendsto_zero (h : Steps) : Tendsto componentD atTop (𝓝 0) :=
  chicory_test.mpr (collatz_of_open_steps h.1 h.2)

theorem harmonicSaving_of_steps (h : Steps) (r : ℕ) : HarmonicSaving r := by
  intro ε e
  obtain ⟨a, l, v⟩ := vacuous_openings (componentD_tendsto_zero h) e
  exact ⟨a, 0, l, le_rfl, fun i w => absurd w (v i)⟩

/-- OL2 for the component closer, at every width r. -/
theorem harmonicSaving_iff (r : ℕ) : HarmonicSaving r ↔ Steps :=
  ⟨collatz_of_harmonic, fun h => harmonicSaving_of_steps h r⟩

theorem exists_harmonicSaving_iff : (∃ r, HarmonicSaving r) ↔ Steps :=
  ⟨fun ⟨_, h⟩ => collatz_of_harmonic h, fun h => ⟨2, harmonicSaving_of_steps h 2⟩⟩

theorem cumulativeSaving_iff : CumulativeSaving ↔ Steps := by
  refine ⟨collatz_of_cumulative, fun h ε e => ?_⟩
  obtain ⟨a, l, v⟩ := vacuous_openings (componentD_tendsto_zero h) e
  refine ⟨a, a, 0, fun _ => 1, l, fun _ => le_rfl, fun _ => le_rfl, fun _ => zero_le_one,
    ?_, Eventually.of_forall fun i w => absurd w (v i)⟩
  exact fun s => one_ne_zero ((summable_const_iff (1:ℝ)).mp s)

theorem opportunity_iff : Opportunity ↔ Steps :=
  ⟨collatz_of_opportunity, opportunity_of_collatz⟩

theorem dimity_absolute_iff :
    (∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ k ≥ K, dimityA k k ≤ ε) ↔ Steps := by
  refine ⟨dimity_absolute, fun h ε e K => ?_⟩
  obtain ⟨k, hk, b⟩ := ((eventually_ge_atTop K).and
    ((dimity_diag_zero_of_noPermanent (noPermanent_of_steps h)).eventually (gt_mem_nhds e))).exists
  exact ⟨k, hk, b.le⟩

/-! ## OL1: the exact limit of the diagonal -/

/-- Every permanent point is 3 mod 4: even points halve, and a point
1 mod 4 above 1 drops to (3m+1)/4 after two steps. -/
theorem permanent_mod_four {m : ℕ} (h : Permanent m) : m % 4 = 3 := by
  obtain ⟨two, hm⟩ := h
  by_contra c
  rcases Nat.mod_two_eq_zero_or_one m with e | o
  · have := hm 1
    rw [Function.iterate_one, shortcutStep_of_mod_two_eq_zero e] at this
    omega
  · have q : m % 4 = 1 := by omega
    have := hm 2
    have s1 : shortcutStep m = (3*m+1)/2 := shortcutStep_of_mod_two_eq_one o
    have s2 : ((3*m+1)/2) % 2 = 0 := by omega
    rw [show (2:ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply, Function.iterate_one, s1,
      shortcutStep_of_mod_two_eq_zero s2] at this
    omega

lemma permanent_alive {m : ℕ} (h : Permanent m) (j : ℕ) : DimityAlive j m :=
  ⟨fun t _ => h.2 t, fun _ _ _ t _ => h.2 t⟩

/-- The fee of a permanent point, and 0 elsewhere. -/
noncomputable def permFee (m : ℕ) : ℝ := if Permanent m then dimityFee m else 0

lemma permFee_nonneg (m : ℕ) : 0 ≤ permFee m := by
  unfold permFee; split_ifs; exacts [dimity_nonneg m, le_rfl]

/-- At a fixed cutoff, the opening sum equals the permanent part at
every late enough resolution. -/
lemma dimity_cutoff_eq (L : ℕ) :
    ∃ J, ∀ j ≥ J, dimityA L j = ∑ m ∈ range (2^L), permFee m := by
  have d : ∀ m < 2^L, ∃ t, 2 ≤ m → ¬Permanent m → shortcutStep^[t] m < m := by
    intro m _
    by_cases e : 2 ≤ m ∧ ¬Permanent m
    · obtain ⟨t, ht⟩ := not_forall.mp (fun f => e.2 ⟨e.1, f⟩)
      exact ⟨t, fun _ _ => lt_of_not_ge ht⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ e⟩
  obtain ⟨J, hJ⟩ := uniform_time d
  refine ⟨J, fun j hj => ?_⟩
  have : dimitySet L j = (range (2^L)).filter Permanent := by
    ext m
    rw [dimity_mem, mem_filter, mem_range]
    constructor
    · rintro ⟨lt, md, al⟩
      refine ⟨lt, Classical.byContradiction fun np => ?_⟩
      obtain ⟨t, ht, q⟩ := hJ m lt
      have := al.1 t (ht.trans hj)
      have := q (by omega) np
      change m ≤ shortcutStep^[t] m at *
      omega
    · rintro ⟨lt, pm⟩
      exact ⟨lt, permanent_mod_four pm, permanent_alive pm j⟩
  rw [dimityA, this, sum_filter]
  rfl

lemma perm_partial_le (L : ℕ) : ∑ m ∈ range (2^L), permFee m ≤ dimityA L L := by
  obtain ⟨J, hJ⟩ := dimity_cutoff_eq L
  rw [← hJ (max L J) (le_max_right _ _)]
  exact dimity_decrease (le_max_left _ _)

lemma dimity_diag_le (k : ℕ) : dimityA k k ≤ 600 := by
  have t := dimity_tail (L := 0) (k := k) (j := k) (Nat.zero_le _) le_rfl
  have z : dimityA 0 k = 0 := by
    rw [dimityA]
    apply sum_eq_zero
    intro m hm
    have := (dimity_mem.mp hm)
    omega
  have p := pow_nonneg cassia_pos.le k
  rw [z, pow_zero] at t
  linarith

lemma permFee_summable : Summable permFee := by
  apply summable_of_sum_range_le permFee_nonneg (c := 600)
  intro n
  calc ∑ m ∈ range n, permFee m ≤ ∑ m ∈ range (2^n), permFee m :=
        sum_le_sum_of_subset_of_nonneg
          (range_subset_range.mpr (Nat.lt_two_pow_self).le) (fun m _ _ => permFee_nonneg m)
    _ ≤ dimityA n n := perm_partial_le n
    _ ≤ 600 := dimity_diag_le n

/-- Λ = Σ_{m ∈ P} 1/⌈m/5⌉. -/
noncomputable def dimityLambda : ℝ := ∑' m, permFee m

/-- OL1: the old-launch diagonal converges to Λ = Σ_{m ∈ P} 1/⌈m/5⌉. -/
theorem dimity_limit : Tendsto (fun k => dimityA k k) atTop (𝓝 dimityLambda) := by
  have S : Tendsto (fun L => ∑ m ∈ range (2^L), permFee m) atTop (𝓝 dimityLambda) :=
    permFee_summable.hasSum.tendsto_sum_nat.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2))
  have up : ∀ L, ∑ m ∈ range (2^L), permFee m ≤ dimityLambda := fun L =>
    permFee_summable.sum_le_tsum _ (fun m _ => permFee_nonneg m)
  rw [Metric.tendsto_atTop]
  intro ε e
  have ρ1 : cassiaRatio < 1 := cassia_le.trans_lt (by norm_num)
  have g := tendsto_pow_atTop_nhds_zero_of_lt_one cassia_pos.le ρ1
  obtain ⟨L, hL⟩ := eventually_atTop.1 (g.eventually (gt_mem_nhds (show (0:ℝ) < ε/600 by positivity)))
  obtain ⟨J, hJ⟩ := dimity_cutoff_eq L
  obtain ⟨K, hK⟩ := eventually_atTop.1 (S.eventually (Metric.ball_mem_nhds _ e))
  refine ⟨max (max L J) K, fun k hk => ?_⟩
  have kL : L ≤ k := le_of_max_le_left (le_of_max_le_left hk)
  have kJ : J ≤ k := le_of_max_le_right (le_of_max_le_left hk)
  have kK : K ≤ k := le_of_max_le_right hk
  have t := dimity_tail (L := L) (k := k) (j := k) kL le_rfl
  rw [hJ k kJ] at t
  have p := pow_nonneg cassia_pos.le k
  have q := hL L le_rfl
  have lo := perm_partial_le k
  have c := hK k kK
  rw [Real.dist_eq] at c
  have u := up L
  rw [Real.dist_eq, abs_lt]
  constructor
  · have := (abs_lt.mp c).1; linarith
  · linarith

theorem dimityLambda_nonneg : 0 ≤ dimityLambda := tsum_nonneg permFee_nonneg

/-- Λ = 0 ⇔ P = ∅ ⇔ the two steps. -/
theorem dimityLambda_eq_zero_iff : dimityLambda = 0 ↔ Steps := by
  constructor
  · intro h
    apply steps_of_dimity_diag
    rw [← h]
    exact dimity_limit
  · intro h
    exact tendsto_nhds_unique dimity_limit
      (dimity_diag_zero_of_noPermanent (noPermanent_of_steps h))

theorem dimityLambda_pos_iff : 0 < dimityLambda ↔ ∃ m, Permanent m := by
  rw [lt_iff_le_and_ne, and_iff_right dimityLambda_nonneg, ne_comm, Ne,
    dimityLambda_eq_zero_iff, steps_iff_noPermanent]
  simp only [not_forall, not_not]

end CollatzConjecture.Ceiling.HarmonicClosersIff

open CollatzConjecture.Ceiling.HarmonicClosersIff in
#print axioms dimity_diag_tfae
open CollatzConjecture.Ceiling.HarmonicClosersIff in
#print axioms dimityHarmonic_iff
open CollatzConjecture.Ceiling.HarmonicClosersIff in
#print axioms harmonicSaving_iff
open CollatzConjecture.Ceiling.HarmonicClosersIff in
#print axioms cumulativeSaving_iff
open CollatzConjecture.Ceiling.HarmonicClosersIff in
#print axioms dimity_absolute_iff
open CollatzConjecture.Ceiling.HarmonicClosersIff in
#print axioms dimity_limit
open CollatzConjecture.Ceiling.HarmonicClosersIff in
#print axioms dimityLambda_pos_iff
