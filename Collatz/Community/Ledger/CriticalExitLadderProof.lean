import Mathlib
import Collatz.Community.Ledger.CriticalExitLadderDefinitions

/-!
# A common phase of coefficient-critical physical last exits

The actual exceptional logarithmic cutoff tail has the universal explicit
bound 1,000,000 X^(-kappa), kappa=log(100/99)/log2. For every prescribed
countable family of positive, divergent scales with summable negative-kappa
powers, almost every logarithmic phase simultaneously works for all positive
escaping integer starts. Consequently one fixed factor in (1,2) gives
eventually coefficient-critical genuine last exits on every specified ladder.

All actual orbit tails, initial partial record blocks, floor conversions and
countable intersections are derived. This supplies no predecessor-mass gain
or contradiction excluding an escaping orbit.
-/

set_option maxHeartbeats 2000000

/-! Component: LastVisit -/

/-! # Last visits of an injective natural-valued sequence to a bounded interval -/

namespace CollatzConjecture.CriticalExitLadder

/-- An injective sequence starting at or below `R` has an actual last visit at or
below `R`. Every later value is strictly above `R`. No positivity hypothesis is
needed, so the statement also covers `R = 0`. -/
theorem exists_last_visit {x : ℕ → ℕ} (hx : Function.Injective x) {R : ℕ}
    (h0 : x 0 ≤ R) :
    ∃ t, x t ≤ R ∧ ∀ j, t < j → R < x j := by
  classical
  let S : Set ℕ := x ⁻¹' Set.Iic R
  have hfinite : S.Finite :=
    Set.Finite.preimage hx.injOn (Set.finite_Iic R)
  have hnonempty : hfinite.toFinset.Nonempty := by
    refine ⟨0, ?_⟩
    simpa only [Set.Finite.mem_toFinset, S, Set.mem_preimage, Set.mem_Iic] using h0
  let t := hfinite.toFinset.max' hnonempty
  refine ⟨t, ?_, ?_⟩
  · have ht : t ∈ hfinite.toFinset := Finset.max'_mem _ _
    simpa only [Set.Finite.mem_toFinset, S, Set.mem_preimage, Set.mem_Iic] using ht
  · intro j hj
    by_contra h
    have hjmem : j ∈ hfinite.toFinset := by
      simpa only [Set.Finite.mem_toFinset, S, Set.mem_preimage, Set.mem_Iic] using
        (le_of_not_gt h)
    have hle : j ≤ t := Finset.le_max' _ _ hjmem
    omega

end CollatzConjecture.CriticalExitLadder

/-! Component: IntervalBudget -/

namespace CollatzConjecture.CriticalExitLadder

open MeasureTheory Set Finset

/-- An infinite family of logarithmic intervals charged to disjoint
increments of a bounded monotone budget has at most that total measure.
No disjointness of the geometric intervals themselves is assumed. -/
theorem measure_iUnion_interval_budget (F a : ℕ → ℝ) (T : ℝ)
    (hF : Monotone F) (hF0 : 0 ≤ F 0) (hbound : ∀ i, F i ≤ T) :
    volume (⋃ i : ℕ, Ico (a i - (F (i + 1) - F i)) (a i)) ≤
      ENNReal.ofReal T := by
  have hnonneg (i : ℕ) : 0 ≤ F (i + 1) - F i :=
    sub_nonneg.mpr (hF (Nat.le_succ i))
  have htel (N : ℕ) : (∑ i ∈ range N, (F (i + 1) - F i)) = F N - F 0 := by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, ih]; ring
  have hsum (N : ℕ) :
      (∑ i ∈ range N, ENNReal.ofReal (F (i + 1) - F i)) ≤ ENNReal.ofReal T := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg i), htel]
    exact ENNReal.ofReal_le_ofReal (by linarith [hbound N])
  calc
    _ ≤ ∑' i : ℕ, volume (Ico (a i - (F (i + 1) - F i)) (a i)) :=
      measure_iUnion_le _
    _ = ∑' i : ℕ, ENNReal.ofReal (F (i + 1) - F i) := by
      apply tsum_congr
      intro i
      rw [Real.volume_Ico]
      congr 1
      ring
    _ ≤ _ := ENNReal.tsum_le_of_sum_range_le hsum

end CollatzConjecture.CriticalExitLadder

/-! Component: AbstractExitCover -/

namespace CollatzConjecture.CriticalExitLadder

open MeasureTheory Set Filter Finset

/-- Locate a noncritical clock between consecutive strict future minima. -/
theorem exists_record_block {D : ℕ → ℝ} (c : ℕ → ℕ)
    (hc : StrictMono c) (hmin : ∀ i j, c i < j → D (c i) < D j)
    {t : ℕ} (ht : c 0 ≤ t) (hbad : ¬ ∀ j > t, D t < D j) :
    ∃ i, c i < t ∧ t < c (i + 1) := by
  have hgrow (k : ℕ) : k ≤ c k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (hc (Nat.lt_succ_self k)))
  have hnext : ∃ k, t < c k := ⟨t + 1, (Nat.lt_succ_self t).trans_le (hgrow (t + 1))⟩
  let k := Nat.find hnext
  have hk : t < c k := Nat.find_spec hnext
  have hkpos : 0 < k := by
    by_contra! hz
    have hk0 : k = 0 := by omega
    exact (not_lt_of_ge ht) (hk0 ▸ hk)
  let i := k - 1
  have hik : i + 1 = k := Nat.sub_add_cancel hkpos
  have hi : c i ≤ t := by
    by_contra! hn
    have hm := Nat.find_min' hnext (m := i) hn
    omega
  have hit : c i < t := by
    apply lt_of_le_of_ne hi
    intro he
    exact hbad (he ▸ hmin i)
  exact ⟨i, hit, by simpa only [hik] using hk⟩

/-- The infinite cover charges only corrections AFTER the first true exit.
Taking max(t0,c i) shortens the initial incomplete record block; none of its
earlier low states is charged to a high-cutoff tail estimate. -/
theorem measure_bad_log_tail_le_budget
    (x : ℕ → ℕ) (D E : ℕ → ℝ) (c : ℕ → ℕ)
    (hx : ∀ j, 0 < x j) (hc : StrictMono c)
    (hmin : ∀ i j, c i < j → D (c i) < D j)
    (hnext : ∀ i j, c i < j → j ≠ c (i + 1) → D (c (i + 1)) < D j)
    (hlog : ∀ j, Real.log (x j : ℝ) = Real.log (x 0 : ℝ) + D j + E j)
    (hE : Monotone E) (t0 : ℕ) (hct0 : c 0 ≤ t0)
    (X T : ℝ) (hX : 0 < X) (hstart : (x t0 : ℝ) ≤ X)
    (hbudget : ∀ k, t0 ≤ k → E k - E t0 ≤ T) :
    volume (badLogCutoffsOf x D ∩ Ici (Real.log X)) ≤ ENNReal.ofReal T := by
  let F : ℕ → ℝ := fun i => E (max t0 (c i)) - E t0
  let a : ℕ → ℝ := fun i => Real.log (x (c (i + 1)) : ℝ)
  have hF : Monotone F := by
    intro i j hij
    exact sub_le_sub_right (hE (max_le_max_left t0 (hc.monotone hij))) _
  have hF0 : 0 ≤ F 0 := by simp [F, max_eq_left hct0]
  have hFbound (i : ℕ) : F i ≤ T := hbudget _ (le_max_left _ _)
  have hcover : badLogCutoffsOf x D ∩ Ici (Real.log X) ⊆
      ⋃ i : ℕ, Ico (a i - (F (i + 1) - F i)) (a i) := by
    intro u hu
    obtain ⟨⟨t, hexit, hlast, hbad⟩, huX⟩ := hu
    have hXu : X ≤ Real.exp u := by
      calc
        X = Real.exp (Real.log X) := (Real.exp_log hX).symm
        _ ≤ Real.exp u := Real.exp_le_exp.mpr huX
    have ht0 : t0 ≤ t := by
      by_contra! ht
      have hlt := hlast t0 ht
      linarith
    obtain ⟨i, hit, htq⟩ := exists_record_block c hc hmin (hct0.trans ht0) hbad
    have hstart_le : max t0 (c i) ≤ t := max_le ht0 hit.le
    have hqmax : max t0 (c (i + 1)) = c (i + 1) :=
      max_eq_right (ht0.trans htq.le)
    have hD := hnext i t hit htq.ne
    have hEc := hE hstart_le
    have hlow : Real.log (x t : ℝ) ≤ u := by
      have hh := Real.log_le_log (by exact_mod_cast hx t) hexit
      simpa only [Real.log_exp] using hh
    have hhigh : u < Real.log (x (c (i + 1)) : ℝ) := by
      have hh := Real.log_lt_log (Real.exp_pos u) (hlast _ htq)
      simpa only [Real.log_exp] using hh
    apply mem_iUnion.mpr
    refine ⟨i, ?_, hhigh⟩
    change Real.log (x (c (i + 1)) : ℝ) -
      ((E (max t0 (c (i + 1))) - E t0) - (E (max t0 (c i)) - E t0)) ≤ u
    rw [hqmax, hlog (c (i + 1))]
    rw [hlog t] at hlow
    linarith
  exact (measure_mono hcover).trans (measure_iUnion_interval_budget F a T hF hF0 hFbound)

end CollatzConjecture.CriticalExitLadder

/-! Component: CorrectionTailArithmetic -/

namespace CollatzConjecture.CriticalExitLadder

noncomputable def correctionConstant : ℝ := 300 * (99 / 50 : ℝ) ^ 10

noncomputable def cutoffConstant : ℝ := correctionConstant * (100 / 99 : ℝ) ^ 3

theorem correctionConstant_pos : 0 < correctionConstant := by
  norm_num [correctionConstant]

theorem cutoffConstant_pos : 0 < cutoffConstant := by
  exact mul_pos correctionConstant_pos (by positivity)

theorem cutoffConstant_le_logTailConstant : cutoffConstant ≤ logTailConstant := by
  norm_num [cutoffConstant, correctionConstant, logTailConstant]

theorem prefix_difference_eq_shifted_sum (f : ℕ → ℝ) {t k : ℕ} (htk : t ≤ k) :
    (∑ j ∈ Finset.range k, f j) - (∑ j ∈ Finset.range t, f j) =
      ∑ j ∈ Finset.range (k - t), f (t + j) := by
  have hsum := Finset.sum_range_add f t (k - t)
  rw [Nat.add_sub_of_le htk] at hsum
  linarith

theorem exists_dyadic_scale_for_cutoff {X : ℝ} (hX : 4 ≤ X) :
    ∃ a : ℕ, (2 : ℝ) ^ (a + 2) ≤ X ∧
      (99 / 100 : ℝ) ^ a ≤ (100 / 99 : ℝ) ^ 3 *
        X ^ (-decayExponent) := by
  unfold decayExponent
  have hx : 0 < X := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogeta : 0 < Real.log (100 / 99 : ℝ) := Real.log_pos (by norm_num)
  have hlogrho : Real.log (99 / 100 : ℝ) = -Real.log (100 / 99 : ℝ) := by
    rw [show (99 / 100 : ℝ) = (100 / 99 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hL : 0 ≤ Real.log X / Real.log 2 - 2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hX
    rw [hlog4] at h
    have hh : 2 ≤ Real.log X / Real.log 2 := (le_div_iff₀ hlog2).2 h
    linarith
  let a : ℕ := ⌊Real.log X / Real.log 2 - 2⌋₊
  have haLo : Real.log X / Real.log 2 - 3 ≤ (a : ℝ) := by
    have h := Nat.lt_floor_add_one (Real.log X / Real.log 2 - 2)
    change Real.log X / Real.log 2 - 2 < (a : ℝ) + 1 at h
    linarith
  have haHi : (a : ℝ) + 2 ≤ Real.log X / Real.log 2 := by
    have h := Nat.floor_le hL
    change (a : ℝ) ≤ _ at h
    linarith
  refine ⟨a, ?_, ?_⟩
  · apply (Real.pow_le_iff_le_log (by norm_num : (0 : ℝ) < 2) hx).2
    push_cast
    exact (le_div_iff₀ hlog2).mp haHi
  · have hleft : (99 / 100 : ℝ) ^ a =
        Real.exp (-(a : ℝ) * Real.log (100 / 99 : ℝ)) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (99 / 100 : ℝ) ^ a),
        Real.log_pow, hlogrho]
      congr 1
      ring
    have hright : (100 / 99 : ℝ) ^ 3 *
          X ^ (-(Real.log (100 / 99 : ℝ) / Real.log 2)) =
        Real.exp (3 * Real.log (100 / 99 : ℝ) -
          (Real.log (100 / 99 : ℝ) / Real.log 2) * Real.log X) := by
      rw [Real.rpow_def_of_pos hx,
        ← Real.exp_log (by positivity : (0 : ℝ) < (100 / 99 : ℝ) ^ (3 : ℕ)),
        Real.log_pow, ← Real.exp_add]
      congr 1
      ring
    rw [hleft, hright]
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_left haLo hlogeta.le
    have heq : Real.log (100 / 99 : ℝ) *
          (Real.log X / Real.log 2 - 3) =
        (Real.log (100 / 99 : ℝ) / Real.log 2) * Real.log X -
          3 * Real.log (100 / 99 : ℝ) := by ring
    rw [heq] at hm
    linarith

end CollatzConjecture.CriticalExitLadder

/-! Component: LogPhaseSelection -/

/-! One logarithmic phase simultaneously avoids countably many exceptional
families along countably many summably sparse scale sequences.  No
measurability of the exceptional sets is assumed: the argument uses outer
measure bounds and the outer-measure form of Borel--Cantelli. -/

namespace CollatzConjecture.CriticalExitLadder

open MeasureTheory Filter Set

noncomputable def logPhaseWindow : Set ℝ := Ioo 0 (Real.log 2)

/-- Translation and the positive phase interval place every event in the
corresponding high tail.  This identity/inequality applies to arbitrary sets. -/
theorem log_phase_event_measure_le (B : Set ℝ) (a : ℝ) :
    (volume.restrict logPhaseWindow) {δ : ℝ | δ + Real.log a ∈ B} ≤
      volume (B ∩ Ici (Real.log a)) := by
  rw [Measure.restrict_apply' (show MeasurableSet logPhaseWindow from measurableSet_Ioo)]
  calc
    volume ({δ : ℝ | δ + Real.log a ∈ B} ∩ logPhaseWindow) ≤
        volume ((fun δ : ℝ => δ + Real.log a) ⁻¹' (B ∩ Ici (Real.log a))) := by
      apply measure_mono
      intro δ hδ
      refine ⟨hδ.1, ?_⟩
      change Real.log a ≤ δ + Real.log a
      have hpos := hδ.2.1
      linarith
    _ = volume (B ∩ Ici (Real.log a)) := measure_preimage_add_right volume _ _

/-- Borel--Cantelli for one exceptional set and one increasing scale
sequence.  Finite initial indices are removed by an actual index shift. -/
theorem ae_eventually_avoids_log_tail
    (B : Set ℝ) (C κ : ℝ) (hC : 0 ≤ C) (_hκ : 0 < κ)
    (htail : ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ X ≥ X₀,
      volume (B ∩ Ici (Real.log X)) ≤ ENNReal.ofReal (C * X ^ (-κ)))
    (A : ℕ → ℝ) (hpos : ∀ j, 0 < A j)
    (htop : Tendsto A atTop atTop) (hsum : Summable (fun j => A j ^ (-κ))) :
    ∀ᵐ δ : ℝ ∂volume.restrict logPhaseWindow,
      ∀ᶠ j : ℕ in atTop, δ + Real.log (A j) ∉ B := by
  obtain ⟨X₀, _, htail⟩ := htail
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (htop.eventually_ge_atTop X₀)
  let E : ℕ → Set ℝ := fun i => {δ : ℝ | δ + Real.log (A (J + i)) ∈ B}
  have hbound (i : ℕ) :
      (volume.restrict logPhaseWindow) (E i) ≤
        ENNReal.ofReal (C * A (J + i) ^ (-κ)) := by
    exact (log_phase_event_measure_le B (A (J + i))).trans
      (htail (A (J + i)) (hJ (J + i) (by omega)))
  have hinj : Function.Injective (fun i : ℕ => J + i) := by
    intro i j hij
    exact Nat.add_left_cancel hij
  have hweight : Summable (fun i : ℕ => C * A (J + i) ^ (-κ)) :=
    (hsum.comp_injective hinj).mul_left C
  have hnonneg (i : ℕ) : 0 ≤ C * A (J + i) ^ (-κ) :=
    mul_nonneg hC (Real.rpow_nonneg (hpos (J + i)).le _)
  have hfinite : (∑' i : ℕ, ENNReal.ofReal (C * A (J + i) ^ (-κ))) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hweight]
    exact ENNReal.ofReal_ne_top
  have hevents : (∑' i : ℕ, (volume.restrict logPhaseWindow) (E i)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite (tsum_le_tsum hbound)
  have hbc := ae_eventually_notMem hevents
  filter_upwards [hbc] with δ hδ
  obtain ⟨I, hI⟩ := eventually_atTop.1 hδ
  refine eventually_atTop.2 ⟨J + I, ?_⟩
  intro j hj
  have hjJ : J ≤ j := by omega
  have hIj : I ≤ j - J := by omega
  have hh := hI (j - J) hIj
  change δ + Real.log (A (J + (j - J))) ∉ B at hh
  simpa only [Nat.add_sub_of_le hjJ] using hh

/-- One full-measure set of phases works for every exceptional-set index
and every scale-sequence index simultaneously. -/
theorem ae_common_log_phase
    (B : ℕ → Set ℝ) (C κ : ℝ) (hC : 0 ≤ C) (hκ : 0 < κ)
    (htail : ∀ n, ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ X ≥ X₀,
      volume (B n ∩ Ici (Real.log X)) ≤ ENNReal.ofReal (C * X ^ (-κ)))
    (A : ℕ → ℕ → ℝ) (hpos : ∀ l j, 0 < A l j)
    (htop : ∀ l, Tendsto (A l) atTop atTop)
    (hsum : ∀ l, Summable (fun j => A l j ^ (-κ))) :
    ∀ᵐ δ : ℝ ∂volume.restrict logPhaseWindow,
      ∀ n l : ℕ, ∀ᶠ j : ℕ in atTop, δ + Real.log (A l j) ∉ B n := by
  apply ae_all_iff.2
  intro n
  apply ae_all_iff.2
  intro l
  exact ae_eventually_avoids_log_tail (B n) C κ hC hκ (htail n)
    (A l) (hpos l) (htop l) (hsum l)

/-- The phase interval has positive measure, so there is an actual interior
phase with all the simultaneous eventual-avoidance properties. -/
theorem exists_common_log_phase
    (B : ℕ → Set ℝ) (C κ : ℝ) (hC : 0 ≤ C) (hκ : 0 < κ)
    (htail : ∀ n, ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ X ≥ X₀,
      volume (B n ∩ Ici (Real.log X)) ≤ ENNReal.ofReal (C * X ^ (-κ)))
    (A : ℕ → ℕ → ℝ) (hpos : ∀ l j, 0 < A l j)
    (htop : ∀ l, Tendsto (A l) atTop atTop)
    (hsum : ∀ l, Summable (fun j => A l j ^ (-κ))) :
    ∃ δ : ℝ, δ ∈ Ioo 0 (Real.log 2) ∧
      ∀ n l : ℕ, ∀ᶠ j : ℕ in atTop, δ + Real.log (A l j) ∉ B n := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hvolume : volume logPhaseWindow ≠ 0 := by
    rw [logPhaseWindow, Real.volume_Ioo]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by simpa only [sub_zero] using hlog))
  exact Measure.exists_mem_of_measure_ne_zero_of_ae hvolume
    (ae_common_log_phase B C κ hC hκ htail A hpos htop hsum)

end CollatzConjecture.CriticalExitLadder

/-! Component: FloorExitAdapter -/

/-! Real exceptional logarithmic cutoffs and genuine natural last exits. -/

namespace CollatzConjecture.CriticalExitLadder

/-- Outside the actual bad-cutoff set, the last natural visit is a strict
future minimum of the specified real drift.  The only dynamical input here
is injectivity of the natural-valued path. -/
theorem exists_critical_last_visit_of_not_badLogCutoffsOf
    (x : ℕ → ℕ) (D : ℕ → ℝ) (hx : Function.Injective x) (u : ℝ)
    (h0 : x 0 ≤ ⌊Real.exp u⌋₊) (hgood : u ∉ badLogCutoffsOf x D) :
    ∃ t : ℕ, x t ≤ ⌊Real.exp u⌋₊ ∧
      (∀ j > t, ⌊Real.exp u⌋₊ < x j) ∧ (∀ j > t, D t < D j) := by
  obtain ⟨t, ht, hafter⟩ := exists_last_visit hx h0
  have hexp : 0 ≤ Real.exp u := (Real.exp_pos u).le
  have htReal : (x t : ℝ) ≤ Real.exp u :=
    (Nat.cast_le.mpr ht).trans (Nat.floor_le hexp)
  have hafterReal : ∀ j > t, Real.exp u < (x j : ℝ) := by
    intro j hj
    exact (Nat.floor_lt hexp).mp (hafter j hj)
  have hcritical : ∀ j > t, D t < D j := by
    by_contra hnot
    apply hgood
    exact ⟨t, htReal, hafterReal, hnot⟩
  exact ⟨t, ht, hafter, hcritical⟩

/-- The real cutoff attached to a logarithmically shifted scale. -/
theorem exp_add_log_of_pos (δ a : ℝ) (ha : 0 < a) :
    Real.exp (δ + Real.log a) = Real.exp δ * a := by
  rw [Real.exp_add, Real.exp_log ha]

end CollatzConjecture.CriticalExitLadder

/-! Component: GeometricLadderFacts -/

namespace CollatzConjecture.CriticalExitLadder

open Filter

/-- The geometric ratio governing the decay of a geometric ladder lies in `(0,1)`. -/
theorem geometric_decay_ratio_bounds {b : ℝ} (hb : 1 < b) :
    0 < b ^ (-decayExponent) ∧ b ^ (-decayExponent) < 1 := by
  constructor
  · exact Real.rpow_pos_of_pos (lt_trans zero_lt_one hb) _
  · exact Real.rpow_lt_one_of_one_lt_of_neg hb (neg_neg_of_pos decayExponent_pos)

/-- Every geometric ladder of base greater than one has summable tail weights. -/
theorem summable_geometric_ladder {b : ℝ} (hb : 1 < b) :
    Summable (fun j : ℕ => (b ^ j) ^ (-decayExponent)) := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hratio := geometric_decay_ratio_bounds hb
  have hs : Summable (fun j : ℕ => (b ^ (-decayExponent)) ^ j) :=
    summable_geometric_of_abs_lt_one (by simpa [abs_of_pos hratio.1] using hratio.2)
  simpa only [Real.rpow_pow_comm hb0.le] using hs

/-- Positivity, divergence, and summable decay hold for every base `b > 1`.
These are precisely the ladder hypotheses needed for logarithmic-phase selection. -/
theorem geometric_ladder_facts {b : ℝ} (hb : 1 < b) :
    (∀ j : ℕ, 0 < b ^ j) ∧
      Tendsto (fun j : ℕ => b ^ j) atTop atTop ∧
      Summable (fun j : ℕ => (b ^ j) ^ (-decayExponent)) := by
  exact ⟨fun j => pow_pos (lt_trans zero_lt_one hb) j,
    tendsto_pow_atTop_atTop_of_one_lt hb, summable_geometric_ladder hb⟩

end CollatzConjecture.CriticalExitLadder

/-! Component: CorrectionTail -/

namespace CollatzConjecture.CriticalExitLadder

open Function

theorem correction_prefix_le_dyadic {n a : ℕ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n)
    (hlow : ∀ j : ℕ, 2 ^ a ≤ shortcutStep^[j] n) (k : ℕ) :
    (∑ j ∈ Finset.range k, shortcutLogCorrection (shortcutStep^[j] n)) ≤
      correctionConstant * (99 / 100 : ℝ) ^ a := by
  exact shortcutCorrection_prefix_le_of_unbounded_of_dyadicLower hn hu
    (fun j _ => hlow j)

theorem correction_summable_of_dyadic_lower {n a : ℕ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n)
    (hlow : ∀ j : ℕ, 2 ^ a ≤ shortcutStep^[j] n) :
    Summable (fun j : ℕ => shortcutLogCorrection (shortcutStep^[j] n)) := by
  exact summable_of_sum_range_le
    (fun _ => shortcutLogCorrection_nonneg _)
    (correction_prefix_le_dyadic hn hu hlow)

theorem correction_tsum_le_dyadic {n a : ℕ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n)
    (hlow : ∀ j : ℕ, 2 ^ a ≤ shortcutStep^[j] n) :
    (∑' j : ℕ, shortcutLogCorrection (shortcutStep^[j] n)) ≤
      correctionConstant * (99 / 100 : ℝ) ^ a := by
  exact Real.tsum_le_of_sum_range_le
    (fun _ => shortcutLogCorrection_nonneg _)
    (correction_prefix_le_dyadic hn hu hlow)

private theorem shortcutStep_le_two_mul (n : ℕ) : shortcutStep n ≤ 2 * n := by
  by_cases he : Even n
  · simp only [shortcutStep, ite_eq_left he]
    omega
  · have hn : 0 < n := by
      by_contra! hbad
      have hzero : n = 0 := by omega
      exact he (hzero ▸ Even.zero)
    simp only [shortcutStep, ite_eq_right he]
    omega

/-- The departure state itself is high too: its next shortcut step is at
most twice its height. No upper bound on the departure state is needed. -/
theorem dyadic_lower_of_lastExit {n a : ℕ} {X : ℝ}
    (hscale : (2 : ℝ) ^ (a + 2) ≤ X)
    (hlast : ∀ j : ℕ, 0 < j → X < (shortcutStep^[j] n : ℝ)) :
    ∀ j : ℕ, 2 ^ a ≤ shortcutStep^[j] n := by
  have hpow : 0 < (2 : ℝ) ^ a := by positivity
  have hscale' : 4 * (2 : ℝ) ^ a ≤ X := by
    norm_num [pow_add] at hscale
    nlinarith only [hscale]
  intro j
  cases j with
  | zero =>
    have hnext : X < (shortcutStep n : ℝ) := by simpa using hlast 1 (by omega)
    have hstep : (shortcutStep n : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast shortcutStep_le_two_mul n
    have hlower : (2 : ℝ) ^ a ≤ (n : ℝ) := by nlinarith
    simpa using (show 2 ^ a ≤ n by exact_mod_cast hlower)
  | succ j =>
    have hfuture := hlast (j + 1) (by omega)
    have hlower : (2 : ℝ) ^ a ≤ (shortcutStep^[j + 1] n : ℝ) := by nlinarith
    exact_mod_cast hlower

private theorem shortcut_tail_pos_unbounded {n : ℕ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n) (t : ℕ) :
    0 < shortcutStep^[t] n ∧ HasUnboundedOrbit (shortcutStep^[t] n) := by
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate t n
  exact ⟨hi ▸ iterate_collatzStep_pos hn i, hi ▸ hasUnboundedOrbit_iterate hu i⟩

theorem correction_tail_summable_of_lastExit {n t : ℕ} {X : ℝ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n) (hX : 4 ≤ X)
    (hlast : ∀ j > t, X < (shortcutStep^[j] n : ℝ)) :
    Summable (fun j : ℕ => shortcutLogCorrection (shortcutStep^[t + j] n)) := by
  obtain ⟨a, hscale, _⟩ := exists_dyadic_scale_for_cutoff hX
  obtain ⟨hy, huy⟩ := shortcut_tail_pos_unbounded hn hu t
  have hshift (j : ℕ) : shortcutStep^[t + j] n = shortcutStep^[j] (shortcutStep^[t] n) := by
    rw [Nat.add_comm t j, iterate_add_apply]
  have hfuture : ∀ j : ℕ, 0 < j → X < (shortcutStep^[j] (shortcutStep^[t] n) : ℝ) := by
    intro j hj
    simpa only [← hshift] using hlast (t + j) (by omega)
  have hsum := correction_summable_of_dyadic_lower hy huy
    (dyadic_lower_of_lastExit hscale hfuture)
  simpa only [hshift] using hsum

theorem correction_tail_le_cutoffConstant {n t : ℕ} {X : ℝ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n) (hX : 4 ≤ X)
    (hlast : ∀ j > t, X < (shortcutStep^[j] n : ℝ)) :
    (∑' j : ℕ, shortcutLogCorrection (shortcutStep^[t + j] n)) ≤
      cutoffConstant * X ^ (-decayExponent) := by
  obtain ⟨a, hscale, hdecay⟩ := exists_dyadic_scale_for_cutoff hX
  obtain ⟨hy, huy⟩ := shortcut_tail_pos_unbounded hn hu t
  have hshift (j : ℕ) : shortcutStep^[t + j] n = shortcutStep^[j] (shortcutStep^[t] n) := by
    rw [Nat.add_comm t j, iterate_add_apply]
  have hfuture : ∀ j : ℕ, 0 < j → X < (shortcutStep^[j] (shortcutStep^[t] n) : ℝ) := by
    intro j hj
    simpa only [← hshift] using hlast (t + j) (by omega)
  have hsum := correction_tsum_le_dyadic hy huy
    (dyadic_lower_of_lastExit hscale hfuture)
  calc
    _ ≤ correctionConstant * (99 / 100 : ℝ) ^ a := by
      simpa only [hshift] using hsum
    _ ≤ correctionConstant * ((100 / 99 : ℝ) ^ 3 * X ^ (-decayExponent)) :=
      mul_le_mul_of_nonneg_left hdecay correctionConstant_pos.le
    _ = cutoffConstant * X ^ (-decayExponent) := by unfold cutoffConstant; ring

/-- The total correction after any true exit at a real cutoff has a
fixed explicit power bound, uniform in its starting state and clock. -/
theorem correction_tail_le_power_of_lastExit {n t : ℕ} {X : ℝ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n) (hX : 4 ≤ X)
    (hlast : ∀ j > t, X < (shortcutStep^[j] n : ℝ)) :
    (∑' j : ℕ, shortcutLogCorrection (shortcutStep^[t + j] n)) ≤
      logTailConstant * X ^ (-decayExponent) := by
  exact (correction_tail_le_cutoffConstant hn hu hX hlast).trans
    (mul_le_mul_of_nonneg_right cutoffConstant_le_logTailConstant
      (Real.rpow_nonneg (by linarith : 0 ≤ X) _))

theorem correction_tail_prefix_le_power_of_lastExit {n t : ℕ} {X : ℝ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n) (hX : 4 ≤ X)
    (hlast : ∀ j > t, X < (shortcutStep^[j] n : ℝ)) (k : ℕ) :
    (∑ j ∈ Finset.range k, shortcutLogCorrection (shortcutStep^[t + j] n)) ≤
      logTailConstant * X ^ (-decayExponent) := by
  have hsum := correction_tail_summable_of_lastExit hn hu hX hlast
  exact (Summable.sum_le_tsum (Finset.range k)
    (fun j _ => shortcutLogCorrection_nonneg _) hsum).trans
    (correction_tail_le_power_of_lastExit hn hu hX hlast)

/-- Prefix-difference form consumed by the disjoint correction-interval cover. -/
theorem correction_prefix_difference_le_power_of_lastExit {n t k : ℕ} {X : ℝ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n) (hX : 4 ≤ X)
    (hlast : ∀ j > t, X < (shortcutStep^[j] n : ℝ)) (htk : t ≤ k) :
    (∑ j ∈ Finset.range k, shortcutLogCorrection (shortcutStep^[j] n)) -
        (∑ j ∈ Finset.range t, shortcutLogCorrection (shortcutStep^[j] n)) ≤
      logTailConstant * X ^ (-decayExponent) := by
  rw [prefix_difference_eq_shifted_sum _ htk]
  exact correction_tail_prefix_le_power_of_lastExit hn hu hX hlast (k - t)

end CollatzConjecture.CriticalExitLadder

/-! Component: ActualCriticalExitLadder -/

namespace CollatzConjecture.CriticalExitLadder

open MeasureTheory Set Filter Function Finset
open scoped Topology ENNReal

attribute [local instance] Classical.propDecidable

/-- The finite correction-interval cover extends to a genuine infinite
Lebesgue measure bound with a universal explicit constant. -/
theorem logarithmic_tail {n : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n) :
    ∃ X0 : ℝ, 4 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      volume (badLogCutoffs n ∩ Ici (Real.log X)) ≤
        ENNReal.ofReal (logTailConstant * X ^ (-decayExponent)) := by
  obtain ⟨R, _⟩ := exists_shortcutDriftRecords_of_unbounded hn hu 0
  let x : ℕ → ℕ := fun j => shortcutStep^[j] n
  let E : ℕ → ℝ := fun k => ∑ j ∈ range k, shortcutLogCorrection (x j)
  let X0 : ℝ := max 4 (max (n : ℝ) (x (R.clock 0) : ℝ))
  refine ⟨X0, le_max_left _ _, ?_⟩
  intro X hX0
  have hX : 4 ≤ X := (le_max_left _ _).trans hX0
  have hnX : (n : ℝ) ≤ X :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hX0)
  have hrX : (x (R.clock 0) : ℝ) ≤ X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hX0)
  have hinj : Injective x := injective_shortcutIterates_of_hasUnboundedOrbit hu
  obtain ⟨t0, hstart, hlast⟩ := exists_last_visit hinj (Nat.le_floor hnX)
  have hfuture : ∀ j > t0, X < (x j : ℝ) := by
    intro j hj
    exact (Nat.floor_lt (by linarith : 0 ≤ X)).mp (hlast j hj)
  have hct0 : R.clock 0 ≤ t0 := by
    by_contra! ht
    have hh := hlast (R.clock 0) ht
    have hr : x (R.clock 0) ≤ ⌊X⌋₊ := Nat.le_floor hrX
    omega
  have hstartR : (x t0 : ℝ) ≤ X :=
    (show (x t0 : ℝ) ≤ (⌊X⌋₊ : ℝ) by exact_mod_cast hstart).trans
      (Nat.floor_le (by linarith))
  have hx (j : ℕ) : 0 < x j := by
    change 0 < shortcutStep^[j] n
    obtain ⟨k, hk⟩ := exists_collatzIterate_eq_shortcutIterate j n
    rw [← hk]
    exact iterate_collatzStep_pos hn k
  have hE : Monotone E := by
    intro i j hij
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hij)
      (fun k _ _ => shortcutLogCorrection_nonneg _)
  change volume (badLogCutoffsOf x (fun j => shortcutParityDrift j n) ∩
    Ici (Real.log X)) ≤ _
  refine measure_bad_log_tail_le_budget x (fun j => shortcutParityDrift j n) E R.clock
    hx R.increasing R.minimum R.nextMinimum ?_ hE t0 hct0 X _ (by linarith) hstartR ?_
  · intro j
    simpa only [x, E, iterate_zero_apply] using
      log_shortcutIterate_eq_parityDrift_add_correction hn j
  · intro k htk
    exact correction_prefix_difference_le_power_of_lastExit hn hu hX hfuture htk

private noncomputable def guardedBadLogCutoffs (n : ℕ) : Set ℝ :=
  if 0 < n ∧ HasUnboundedOrbit n then badLogCutoffs n else ∅

private theorem guardedBadLogCutoffs_tail : ∀ n : ℕ,
    ∃ X0 : ℝ, 0 < X0 ∧ ∀ X ≥ X0,
      volume (guardedBadLogCutoffs n ∩ Ici (Real.log X)) ≤
        ENNReal.ofReal (logTailConstant * X ^ (-decayExponent)) := by
  classical
  intro n
  by_cases h : 0 < n ∧ HasUnboundedOrbit n
  · obtain ⟨X0, hX0, htail⟩ := logarithmic_tail h.1 h.2
    exact ⟨X0, by linarith, by simpa only [guardedBadLogCutoffs, ite_eq_left h] using htail⟩
  · refine ⟨4, by norm_num, ?_⟩
    intro X _
    simp only [guardedBadLogCutoffs, ite_eq_right h, empty_inter, measure_empty]
    exact bot_le

/-- A full-measure set of logarithmic phases works simultaneously for all
positive escaping starts and all the prescribed summable ladders. -/
theorem common_log_phase (A : ℕ → ℕ → ℝ) (hA : AdmissibleLadders A) :
    ∀ᵐ δ ∂(volume.restrict (Ioo 0 (Real.log 2))),
      ∀ n : ℕ, 0 < n → HasUnboundedOrbit n → ∀ i : ℕ,
        ∀ᶠ j : ℕ in atTop, CriticalTrueExit n ⌊Real.exp δ * A i j⌋₊ := by
  classical
  have havoid := ae_common_log_phase guardedBadLogCutoffs logTailConstant decayExponent
    logTailConstant_pos.le decayExponent_pos guardedBadLogCutoffs_tail
    A hA.1 hA.2.1 hA.2.2
  filter_upwards [havoid] with δ hδ
  intro n hn hu i
  have havoidn : ∀ᶠ j : ℕ in atTop,
      δ + Real.log (A i j) ∉ badLogCutoffs n := by
    simpa only [guardedBadLogCutoffs, ite_eq_left (And.intro hn hu)] using hδ n i
  have hsize : ∀ᶠ j : ℕ in atTop, (n : ℝ) / Real.exp δ ≤ A i j :=
    tendsto_atTop.1 (hA.2.1 i) _
  filter_upwards [havoidn, hsize] with j hgood hlarge
  have hprod : (n : ℝ) ≤ Real.exp δ * A i j := by
    have hh := (div_le_iff₀ (Real.exp_pos δ)).mp hlarge
    nlinarith only [hh]
  have hexp : Real.exp (δ + Real.log (A i j)) = Real.exp δ * A i j := by
    rw [Real.exp_add, Real.exp_log (hA.1 i j)]
  have hzero : n ≤ ⌊Real.exp (δ + Real.log (A i j))⌋₊ :=
    Nat.le_floor (by rw [hexp]; exact hprod)
  have hcritical := exists_critical_last_visit_of_not_badLogCutoffsOf
    (fun t => shortcutStep^[t] n) (fun t => shortcutParityDrift t n)
    (injective_shortcutIterates_of_hasUnboundedOrbit hu) _ hzero hgood
  simpa only [CriticalTrueExit, hexp] using hcritical

/-- One fixed ordinary scale factor, strictly between one and two, works
for every escaping positive start and the entire prescribed family. -/
theorem common_phase (A : ℕ → ℕ → ℝ) (hA : AdmissibleLadders A) :
    ∃ θ : ℝ, 1 < θ ∧ θ < 2 ∧
      ∀ n : ℕ, 0 < n → HasUnboundedOrbit n → ∀ i : ℕ,
        ∀ᶠ j : ℕ in atTop, CriticalTrueExit n ⌊θ * A i j⌋₊ := by
  have hvol : volume (Ioo (0 : ℝ) (Real.log 2)) ≠ 0 := by
    rw [Real.volume_Ioo]
    apply ne_of_gt
    exact ENNReal.ofReal_pos.mpr (by simpa using Real.log_pos (by norm_num : (1 : ℝ) < 2))
  obtain ⟨δ, hδ, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol
    (common_log_phase A hA)
  refine ⟨Real.exp δ, ?_, ?_, hgood⟩
  · exact Real.one_lt_exp_iff.mpr hδ.1
  · calc
      Real.exp δ < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hδ.2
      _ = 2 := Real.exp_log (by norm_num)

/-- In particular, no ladder summability premise is needed to obtain one
phase for every integer geometric base at once. -/
theorem common_phase_all_integer_bases :
    ∃ θ : ℝ, 1 < θ ∧ θ < 2 ∧
      ∀ n : ℕ, 0 < n → HasUnboundedOrbit n → ∀ b : ℕ, 2 ≤ b →
        ∀ᶠ j : ℕ in atTop, CriticalTrueExit n ⌊θ * (b : ℝ) ^ j⌋₊ := by
  let A : ℕ → ℕ → ℝ := fun i j => ((i : ℝ) + 2) ^ j
  have hbase (i : ℕ) : 1 < (i : ℝ) + 2 := by
    have := Nat.cast_nonneg (α := ℝ) i
    linarith
  have hA : AdmissibleLadders A := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact (geometric_ladder_facts (hbase i)).1
    · intro i
      exact (geometric_ladder_facts (hbase i)).2.1
    · intro i
      exact (geometric_ladder_facts (hbase i)).2.2
  obtain ⟨θ, hθ1, hθ2, hgood⟩ := common_phase A hA
  refine ⟨θ, hθ1, hθ2, ?_⟩
  intro n hn hu b hb
  have heq : ((b - 2 : ℕ) : ℝ) + 2 = (b : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hb
  simpa only [A, heq] using hgood n hn hu (b - 2)

theorem critical_exit_ladder_package : Package where
  exponent_positive := decayExponent_pos
  logarithmic_tail := fun _ hn hu => logarithmic_tail hn hu
  common_log_phase := common_log_phase
  common_phase := common_phase

end CollatzConjecture.CriticalExitLadder
