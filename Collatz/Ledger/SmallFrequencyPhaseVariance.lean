import Collatz.Community.Ledger.FinitePhaseVariance
import Collatz.Community.Ledger.JointPhasePredecessorCriterion
import Collatz.Ledger.PhaseCorrection

/-!
# Small-frequency stopped phase variance

The normalized imaginary phase test is uniformly Lipschitz in the actual
unwrapped stopped phase. On any fixed set of bad minima it has a negative
gap from the basin of one at every sufficiently small positive frequency.
The empirical lower bound uses actual orbit minima and checked positive
predecessor density. The uniform correction bound remains explicit.
-/

namespace CollatzConjecture.SmallFrequencyPhaseVariance

open FinitePhaseVariance
open JointPhasePredecessorCriterion
open Function
open Filter
open scoped BigOperators Topology

noncomputable def normalizedSine (t z : ℝ) : ℝ := Real.sin (t * z) / t

theorem normalizedSine_lipschitz (t z z' : ℝ) (ht : 0 < t) :
    |normalizedSine t z - normalizedSine t z'| ≤ |z - z'| := by
  rw [normalizedSine, normalizedSine, ← sub_div, abs_div, abs_of_pos ht]
  apply (div_le_iff₀ ht).mpr
  calc
    |Real.sin (t * z) - Real.sin (t * z')| ≤ |t * z - t * z'| :=
      Real.abs_sin_sub_sin_le _ _
    _ = |z - z'| * t := by rw [← mul_sub, abs_mul, abs_of_pos ht, mul_comm]

theorem normalizedSine_taylor (t z : ℝ) (ht : 0 < t) :
    |normalizedSine t z - z| ≤ t ^ 2 * |z| ^ 3 / 6 := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  rw [normalizedSine, show Real.sin (t * z) / t - z =
      (Real.sin (t * z) - t * z) / t by field_simp,
    abs_div, abs_of_pos ht]
  apply (div_le_iff₀ ht).mpr
  calc
    |Real.sin (t * z) - t * z| = |t * z - Real.sin (t * z)| := abs_sub_comm _ _
    _ ≤ |t * z| ^ 3 / 6 := Real.abs_sub_sin_le _
    _ = (t ^ 2 * |z| ^ 3 / 6) * t := by rw [abs_mul, abs_of_pos ht]; ring

noncomputable def sineGap (h : ℝ) : ℝ := 2 / Real.pi * (Real.log 2 - h)

theorem sineGap_pos {h : ℝ} (hh : h < Real.log 2) : 0 < sineGap h := by
  unfold sineGap
  exact mul_pos (div_pos (by norm_num) Real.pi_pos) (sub_pos.mpr hh)

theorem normalizedSine_good {t h c : ℝ} (ht : 0 < t) (hc₀ : 0 ≤ c) (hc : c ≤ h)
    (hclock : t * h ≤ Real.pi / 2) : 0 ≤ normalizedSine t c := by
  unfold normalizedSine
  apply div_nonneg _ ht.le
  apply Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg ht.le hc₀)
  have htc : t * c ≤ t * h := mul_le_mul_of_nonneg_left hc ht.le
  linarith [Real.pi_pos]

theorem normalizedSine_bad {t h c : ℝ} {a r : ℕ} (ht : 0 < t) (hh : h < Real.log 2)
    (hc₀ : 0 ≤ c) (hc : c ≤ h) (hr₀ : 2 ≤ r) (hr : r ≤ a)
    (hclock : t * Real.log (a : ℝ) ≤ Real.pi / 2) :
    normalizedSine t (c - Real.log (r : ℝ)) ≤ -sineGap h := by
  have hlower : Real.log (2 : ℝ) ≤ Real.log (r : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hr₀)
  have hupper : Real.log (r : ℝ) ≤ Real.log (a : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < r by omega)) (by exact_mod_cast hr)
  have hz₀ : c - Real.log (r : ℝ) ≤ 0 := by linarith
  have hz : -(Real.pi / 2) ≤ t * (c - Real.log (r : ℝ)) := by
    have h₁ : -(Real.log (a : ℝ)) ≤ c - Real.log (r : ℝ) := by linarith
    have h₂ := mul_le_mul_of_nonneg_left h₁ ht.le
    linarith
  have hs := Real.sin_le_mul hz (mul_nonpos_of_nonneg_of_nonpos ht.le hz₀)
  unfold normalizedSine sineGap
  apply (div_le_iff₀ ht).mpr
  calc
    Real.sin (t * (c - Real.log (r : ℝ))) ≤ 2 / Real.pi * (t * (c - Real.log (r : ℝ))) := hs
    _ = (2 / Real.pi * (c - Real.log (r : ℝ))) * t := by ring
    _ ≤ -(2 / Real.pi * (Real.log 2 - h)) * t := by
      apply mul_le_mul_of_nonneg_right _ ht.le
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by norm_num) Real.pi_pos.le)

theorem variance_ge_of_selected_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w v : ι → ℝ) (hw : ∑ i, w i = 1) (hw₀ : ∀ i, 0 ≤ w i)
    (base : ι) (selected : Finset ι) (δ : ℝ) (hδ : 0 ≤ δ)
    (hgap : ∀ j ∈ selected, δ ≤ v base - v j) :
    δ ^ 2 * w base * (∑ j ∈ selected, w j) ≤ variance w v := by
  let A (i j : ι) := w i * w j * (v i - v j) ^ 2
  have hA₀ (i j : ι) : 0 ≤ A i j := by
    dsimp [A]
    exact mul_nonneg (mul_nonneg (hw₀ i) (hw₀ j)) (sq_nonneg _)
  have hsym (i j : ι) : A i j = A j i := by dsimp [A]; ring
  have hdiag : A base base = 0 := by simp [A]
  calc
    _ = ∑ j ∈ selected, δ ^ 2 * w base * w j := Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ selected, A base j := by
      apply Finset.sum_le_sum
      intro j hj
      have hsq : δ ^ 2 ≤ (v base - v j) ^ 2 :=
        pow_le_pow_left₀ hδ (hgap j hj) 2
      calc
        δ ^ 2 * w base * w j = (w base * w j) * δ ^ 2 := by ring
        _ ≤ A base j := mul_le_mul_of_nonneg_left hsq (mul_nonneg (hw₀ base) (hw₀ j))
    _ ≤ ∑ j, A base j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hA₀ _ j)
    _ ≤ variance w v := by
      have hrow := symmetric_row_bound A base hA₀ hsym hdiag
      rw [pairwise_identity w v hw]
      change (∑ j, A base j) ≤ (1 / 2 : ℝ) * ∑ i, ∑ j, A i j
      linarith

noncomputable def observedMinimum (N j : ℕ) : Fin (N + 1) :=
  if h : j < N then
    ⟨orbitMinimum (j + 1), by
      have hmin := orbitMinimum_le_target (show reachesTarget (j + 1) (j + 1) from ⟨0, rfl⟩)
      omega⟩
  else 0

theorem observedMinimum_val {N j : ℕ} (hj : j < N) :
    (observedMinimum N j).val = orbitMinimum (j + 1) := by
  simp [observedMinimum, hj]

noncomputable def cell (N : ℕ) (r : Fin (N + 1)) : Finset ℕ := by
  classical
  exact (Finset.range N).filter (fun j => observedMinimum N j = r)

theorem mem_cell {N j : ℕ} {r : Fin (N + 1)} :
    j ∈ cell N r ↔ j < N ∧ orbitMinimum (j + 1) = r.val := by
  classical
  simp only [cell, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, he⟩
    exact ⟨hj, (observedMinimum_val hj).symm.trans (congrArg Fin.val he)⟩
  · rintro ⟨hj, he⟩
    exact ⟨hj, Fin.ext ((observedMinimum_val hj).trans he)⟩

noncomputable def cellMass (N : ℕ) (r : Fin (N + 1)) : ℝ :=
  ((cell N r).card : ℝ) / N

theorem cellMass_nonneg (N : ℕ) (r : Fin (N + 1)) : 0 ≤ cellMass N r := by
  unfold cellMass
  positivity

theorem cellMass_sum {N : ℕ} (hN : 0 < N) : ∑ r, cellMass N r = 1 := by
  classical
  have hcard : (∑ r : Fin (N + 1), (cell N r).card) = N := by
    simpa [cell] using
      (Finset.sum_card_fiberwise_eq_card_filter (Finset.range N)
        (Finset.univ : Finset (Fin (N + 1))) (observedMinimum N))
  unfold cellMass
  rw [← Finset.sum_div, ← Nat.cast_sum, hcard,
    div_self (by exact_mod_cast Nat.ne_of_gt hN)]

noncomputable def cellMean (N : ℕ) (c : ℕ → ℝ) (t : ℝ) (r : Fin (N + 1)) : ℝ :=
  (∑ j ∈ cell N r, normalizedSine t (c (j + 1) - Real.log (r.val : ℝ))) / (cell N r).card

noncomputable def minimumSineVariance (N : ℕ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  variance (cellMass N) (cellMean N c t)

noncomputable def badCells (N a : ℕ) : Finset (Fin (N + 1)) := by
  classical
  exact Finset.univ.filter (fun r => 2 ≤ r.val ∧ r.val ≤ a ∧ (cell N r).Nonempty)

theorem badCells_sum_eq (N a : ℕ) :
    ∑ r ∈ badCells N a, cellMass N r =
      positiveStartsFraction (fun n => 2 ≤ orbitMinimum n ∧ orbitMinimum n ≤ a) N := by
  classical
  have hfilters :
      (Finset.range N).filter (fun j => observedMinimum N j ∈ badCells N a) =
      (Finset.range N).filter (fun j => 2 ≤ orbitMinimum (j + 1) ∧ orbitMinimum (j + 1) ≤ a) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, h⟩
      simp only [badCells, Finset.mem_univ, true_and, Finset.mem_filter] at h
      rw [observedMinimum_val hj] at h
      exact ⟨hj, h.1, h.2.1⟩
    · rintro ⟨hj, h⟩
      refine ⟨hj, ?_⟩
      simp only [badCells, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ⟨j, ?_⟩⟩
      · rw [observedMinimum_val hj]
        exact h.1
      · rw [observedMinimum_val hj]
        exact h.2
      · exact mem_cell.mpr ⟨hj, (observedMinimum_val hj).symm⟩
  have hcard : (∑ r ∈ badCells N a, (cell N r).card) =
      ((Finset.range N).filter (fun j => 2 ≤ orbitMinimum (j + 1) ∧
        orbitMinimum (j + 1) ≤ a)).card := by
    simpa only [cell, hfilters] using
      (Finset.sum_card_fiberwise_eq_card_filter (Finset.range N) (badCells N a)
        (observedMinimum N))
  unfold cellMass positiveStartsFraction
  rw [← Finset.sum_div, ← Nat.cast_sum, hcard]
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ) / N)
  ext j
  simp only [Finset.mem_filter]

theorem minimumSineVariance_lower {N a : ℕ} (hN : 0 < N) (ha : 2 ≤ a)
    {t h : ℝ} (ht : 0 < t) (hh : h < Real.log 2)
    (hclock : t * Real.log (a : ℝ) ≤ Real.pi / 2)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < n → 0 ≤ c n ∧ c n ≤ h) :
    (sineGap h) ^ 2 * basinOneFraction N *
      positiveStartsFraction (fun n => 2 ≤ orbitMinimum n ∧ orbitMinimum n ≤ a) N ≤
      minimumSineVariance N c t := by
  classical
  let base : Fin (N + 1) := ⟨1, by omega⟩
  have hlog : Real.log (2 : ℝ) ≤ Real.log (a : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast ha)
  have hcclock : t * h ≤ Real.pi / 2 :=
    (mul_le_mul_of_nonneg_left (hh.le.trans hlog) ht.le).trans hclock
  have hbaseMass : cellMass N base = basinOneFraction N := by
    have he : cell N base = (Finset.range N).filter (fun j => ReachesOne (j + 1)) := by
      ext j
      rw [mem_cell, Finset.mem_filter, Finset.mem_range]
      change j < N ∧ orbitMinimum (j + 1) = 1 ↔ j < N ∧ ReachesOne (j + 1)
      rw [orbitMinimum_eq_one_iff (by omega : 0 < j + 1)]
    simp [cellMass, basinOneFraction, positiveStartsFraction, he]
  have hbaseMean : 0 ≤ cellMean N c t base := by
    unfold cellMean
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Finset.sum_nonneg
    intro j _
    have hjc := hc (j + 1) (by omega)
    change 0 ≤ normalizedSine t (c (j + 1) - Real.log (1 : ℝ))
    simpa using normalizedSine_good ht hjc.1 hjc.2 hcclock
  have hbadMean (r : Fin (N + 1)) (hr : r ∈ badCells N a) :
      cellMean N c t r ≤ -sineGap h := by
    simp only [badCells, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    unfold cellMean
    have hcard : 0 < ((cell N r).card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr hr.2.2)
    apply (div_le_iff₀ hcard).mpr
    calc
      _ ≤ ∑ j ∈ cell N r, -sineGap h := by
        apply Finset.sum_le_sum
        intro j _
        have hjc := hc (j + 1) (by omega)
        exact normalizedSine_bad ht hh hjc.1 hjc.2 hr.1 hr.2.1 hclock
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h := variance_ge_of_selected_gap (cellMass N) (cellMean N c t)
    (cellMass_sum hN) (cellMass_nonneg N) base (badCells N a) (sineGap h)
    (sineGap_pos hh).le (fun r hr => by linarith [hbadMean r hr])
  rw [hbaseMass, badCells_sum_eq] at h
  exact h

theorem collatz_of_cofinal_small_sine_variance {h : ℝ} (hh : h < Real.log 2)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < n → 0 ≤ c n ∧ c n ≤ h)
    (hsmall : ∀ ε > (0 : ℝ), ∀ N₀ : ℕ, ∀ T > (0 : ℝ),
      ∃ N ≥ N₀, ∃ t, 0 < t ∧ t ≤ T ∧ minimumSineVariance N c t < ε) :
    ∀ n : ℕ, 0 < n → ∃ i, collatzStep^[i] n = 1 := by
  intro n hn
  by_contra hfail
  obtain ⟨a, ha, hunit, _, hbad⟩ := exists_bad_unit_of_not_reachesOne hn hfail
  have ha₂ := bad_target_two_le ha hbad
  obtain ⟨d₁, hd₁, N₁, h₁⟩ :=
    positiveUnitPredecessorMass_fromMazur 1 (by decide) (by decide)
  obtain ⟨d₂, hd₂, N₂, h₂⟩ := positiveUnitPredecessorMass_fromMazur a ha hunit
  have hlog : 0 < Real.log (a : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < a by omega))
  let ε := (sineGap h) ^ 2 * d₁ * d₂
  have hε : 0 < ε := by
    dsimp [ε]
    exact mul_pos (mul_pos (pow_pos (sineGap_pos hh) _) hd₁) hd₂
  obtain ⟨N, hN, t, ht, htMax, hlt⟩ :=
    hsmall ε hε (max 1 (max N₁ N₂)) (Real.pi / 2 / Real.log (a : ℝ))
      (div_pos (by linarith [Real.pi_pos]) hlog)
  have hclock := (le_div_iff₀ hlog).mp htMax
  have hbase : d₁ ≤ basinOneFraction N := h₁ N (by omega)
  have hboundedBad : d₂ ≤
      positiveStartsFraction (fun n => 2 ≤ orbitMinimum n ∧ orbitMinimum n ≤ a) N := by
    refine (h₂ N (by omega)).trans (positiveStartsFraction_mono ?_ N)
    intro k hk
    have hkpos : 0 < k := by
      by_contra hz
      have hzero : k = 0 := by omega
      obtain ⟨i, hi⟩ := hk
      subst k
      have hzeroIter : collatzStep^[i] (0 : ℕ) = 0 := by
        clear hi
        induction i with
        | zero => rfl
        | succ i ih => rw [iterate_succ_apply', ih]; rfl
      exact (Nat.ne_of_gt ha) (hi.symm.trans hzeroIter)
    have hkm := orbitMinimum_pos hkpos
    have hf := bad_of_reaches_bad hbad hk
    have hne : orbitMinimum k ≠ 1 := fun he =>
      hf ((orbitMinimum_eq_one_iff hkpos).mp he)
    exact ⟨by omega, orbitMinimum_le_target hk⟩
  have hlower := minimumSineVariance_lower (by omega : 0 < N) ha₂ ht hh hclock c hc
  have hs : 0 ≤ (sineGap h) ^ 2 := sq_nonneg _
  have hcoin : ε ≤ (sineGap h) ^ 2 * basinOneFraction N *
      positiveStartsFraction (fun n => 2 ≤ orbitMinimum n ∧ orbitMinimum n ≤ a) N := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hbase hs) hboundedBad hd₂.le
    exact mul_nonneg hs (hd₁.le.trans hbase)
  exact (not_lt_of_ge (hcoin.trans hlower)) hlt

noncomputable def firstMinimumClock (n : ℕ) : ℕ := Nat.find (orbitMinimum_mem n)

theorem firstMinimumClock_spec (n : ℕ) :
    collatzStep^[firstMinimumClock n] n = orbitMinimum n :=
  Nat.find_spec (orbitMinimum_mem n)

theorem firstMinimumClock_le_of_hit {n j : ℕ}
    (hj : collatzStep^[j] n = orbitMinimum n) : firstMinimumClock n ≤ j :=
  Nat.find_min' (orbitMinimum_mem n) hj

theorem orbitMinimum_restart {n k : ℕ} (hk : k ≤ firstMinimumClock n) :
    orbitMinimum (collatzStep^[k] n) = orbitMinimum n := by
  apply le_antisymm
  · apply orbitMinimum_le_target
    refine ⟨firstMinimumClock n - k, ?_⟩
    rw [← iterate_add_apply, Nat.sub_add_cancel hk, firstMinimumClock_spec]
  · apply orbitMinimum_le_target
    refine ⟨firstMinimumClock (collatzStep^[k] n) + k, ?_⟩
    rw [iterate_add_apply, firstMinimumClock_spec]

theorem firstMinimumClock_restart {n k : ℕ} (hk : k ≤ firstMinimumClock n) :
    firstMinimumClock (collatzStep^[k] n) = firstMinimumClock n - k := by
  apply le_antisymm
  · apply firstMinimumClock_le_of_hit
    rw [← iterate_add_apply, Nat.sub_add_cancel hk, firstMinimumClock_spec,
      orbitMinimum_restart hk]
  · have hle : firstMinimumClock n ≤ firstMinimumClock (collatzStep^[k] n) + k := by
      apply firstMinimumClock_le_of_hit
      rw [iterate_add_apply, firstMinimumClock_spec, orbitMinimum_restart hk]
    omega

noncomputable def prefixCorrection (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, shortcutLogCorrection (collatzStep^[j] n)

theorem prefixCorrection_nonneg (n k : ℕ) : 0 ≤ prefixCorrection n k := by
  unfold prefixCorrection
  exact Finset.sum_nonneg fun j _ => shortcutLogCorrection_nonneg _

/-- The actual correction stops at the first visit to the true orbit minimum.
The even states inserted into an ordinary orbit give zero correction. -/
noncomputable def actualStoppedCorrection (n : ℕ) : ℝ :=
  prefixCorrection n (firstMinimumClock n)

theorem actualStoppedCorrection_nonneg (n : ℕ) : 0 ≤ actualStoppedCorrection n := by
  exact prefixCorrection_nonneg _ _

theorem actualStoppedCorrection_restart {n k : ℕ} (hk : k ≤ firstMinimumClock n) :
    actualStoppedCorrection n = prefixCorrection n k +
      actualStoppedCorrection (collatzStep^[k] n) := by
  unfold actualStoppedCorrection
  rw [firstMinimumClock_restart hk]
  unfold prefixCorrection
  conv_lhs => rw [show firstMinimumClock n = k + (firstMinimumClock n - k) by omega,
    Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.add_comm k j, iterate_add_apply]

noncomputable def actualStoppedPhase (n : ℕ) : ℝ :=
  actualStoppedCorrection n - Real.log (orbitMinimum n : ℝ)

theorem normalizedSine_stopped_restart {n k : ℕ} {t : ℝ} (ht : 0 < t)
    (hk : k ≤ firstMinimumClock n) :
    |normalizedSine t (actualStoppedPhase n) -
      normalizedSine t (actualStoppedPhase (collatzStep^[k] n))| ≤ prefixCorrection n k := by
  refine (normalizedSine_lipschitz _ _ _ ht).trans ?_
  have he : actualStoppedPhase n - actualStoppedPhase (collatzStep^[k] n) =
      prefixCorrection n k := by
    unfold actualStoppedPhase
    rw [orbitMinimum_restart hk, actualStoppedCorrection_restart hk]
    ring
  rw [he, abs_of_nonneg (prefixCorrection_nonneg _ _)]

/-- A diagonal sequence of actual integer source cutoffs and frequencies is enough.
There is no assumption of a limiting phase law. -/
theorem collatz_of_actual_sine_variance_limit {h : ℝ} (hh : h < Real.log 2)
    (hc : ∀ n, 0 < n → actualStoppedCorrection n ≤ h)
    (N : ℕ → ℕ) (t : ℕ → ℝ) (hN : Tendsto N atTop atTop)
    (ht : Tendsto t atTop (𝓝 0)) (hpos : ∀ᶠ j in atTop, 0 < t j)
    (hvariance : Tendsto (fun j => minimumSineVariance (N j) actualStoppedCorrection (t j))
      atTop (𝓝 0)) :
    ∀ n : ℕ, 0 < n → ∃ i, collatzStep^[i] n = 1 := by
  apply collatz_of_cofinal_small_sine_variance hh actualStoppedCorrection
    (fun n hn => ⟨actualStoppedCorrection_nonneg n, hc n hn⟩)
  intro ε hε N₀ T hT
  have hlarge : ∀ᶠ j in atTop, N₀ ≤ N j := (tendsto_atTop.1 hN) N₀
  have htiny : ∀ᶠ j in atTop, t j < T := ht (Iio_mem_nhds hT)
  have hsmall : ∀ᶠ j in atTop,
      minimumSineVariance (N j) actualStoppedCorrection (t j) < ε :=
    hvariance (Iio_mem_nhds hε)
  obtain ⟨j, hlargej, hposj, htj, hvarj⟩ := (hlarge.and (hpos.and (htiny.and hsmall))).exists
  exact ⟨N j, hlargej, t j, hposj, htj.le, hvarj⟩

#print axioms normalizedSine_lipschitz
#print axioms normalizedSine_taylor
#print axioms sineGap_pos
#print axioms normalizedSine_good
#print axioms normalizedSine_bad
#print axioms variance_ge_of_selected_gap
#print axioms observedMinimum_val
#print axioms mem_cell
#print axioms cellMass_nonneg
#print axioms cellMass_sum
#print axioms badCells_sum_eq
#print axioms minimumSineVariance_lower
#print axioms collatz_of_cofinal_small_sine_variance
#print axioms firstMinimumClock_spec
#print axioms firstMinimumClock_le_of_hit
#print axioms orbitMinimum_restart
#print axioms firstMinimumClock_restart
#print axioms prefixCorrection_nonneg
#print axioms actualStoppedCorrection_nonneg
#print axioms actualStoppedCorrection_restart
#print axioms normalizedSine_stopped_restart
#print axioms collatz_of_actual_sine_variance_limit

end CollatzConjecture.SmallFrequencyPhaseVariance
