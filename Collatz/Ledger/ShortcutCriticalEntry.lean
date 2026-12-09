import Collatz.Ledger.ShortcutDriftRecords
import Collatz.Ledger.ExitLandingCount

/-! # The pointwise decomposition of first critical-entry basins -/

namespace CollatzConjecture

open Function

def shortcutReachesTarget (y n : ℕ) : Prop := ∃ t, shortcutStep^[t] n = y

/-- A positive state with strictly positive coefficient drift at every
nonzero clock. -/
def IsShortcutCritical (n : ℕ) : Prop :=
  0 < n ∧ ∀ t > 0, 0 < shortcutParityDrift t n

/-- An incoming critical block whose terminal drift is below every
interior drift. -/
def ShortcutCriticalParent (x y : ℕ) : Prop :=
  IsShortcutCritical x ∧ ∃ h > 0, shortcutStep^[h] x = y ∧
    ∀ j, 0 < j → j < h → shortcutParityDrift h x < shortcutParityDrift j x

def ShortcutFirstCriticalEntry (y n : ℕ) : Prop :=
  ∃ t, shortcutStep^[t] n = y ∧ IsShortcutCritical y ∧
    ∀ j < t, ¬IsShortcutCritical (shortcutStep^[j] n)

private theorem shortcutIterate_pos_of_pos {n : ℕ} (hn : 0 < n) (j : ℕ) :
    0 < shortcutStep^[j] n := by
  obtain ⟨k, hk⟩ := exists_collatzIterate_eq_shortcutIterate j n
  rw [← hk]
  exact iterate_collatzStep_pos hn k

/-- Criticality of an orbit state is equivalent to strict minimality of
its preceding coefficient drift over all later clocks. -/
theorem isShortcutCritical_iterate_iff {n : ℕ} (hn : 0 < n) (t : ℕ) :
    IsShortcutCritical (shortcutStep^[t] n) ↔
      ∀ j > t, shortcutParityDrift t n < shortcutParityDrift j n := by
  constructor
  · intro h j hj
    have hpos := h.2 (j-t) (by omega)
    have ha := shortcutParityDrift_add t (j-t) n
    rw [Nat.add_sub_of_le hj.le] at ha
    linarith
  · intro h
    refine ⟨shortcutIterate_pos_of_pos hn t, fun k hk => ?_⟩
    have ha := shortcutParityDrift_add t k n
    linarith [h (t+k) (by omega)]

private theorem IsShortcutCritical.lt_iterate {n : ℕ} (hn : IsShortcutCritical n)
    {j : ℕ} (hj : 0 < j) : n < shortcutStep^[j] n := by
  have hlog : Real.log (n : ℝ) < Real.log (shortcutStep^[j] n : ℝ) := by
    rw [log_shortcutIterate_eq_parityDrift_add_correction hn.1]
    have hc : 0 ≤ ∑ k ∈ Finset.range j, shortcutLogCorrection (shortcutStep^[k] n) :=
      Finset.sum_nonneg fun _ _ => shortcutLogCorrection_nonneg _
    linarith [hn.2 j hj]
  by_contra! hle
  have hpos : (0 : ℝ) < shortcutStep^[j] n := by
    exact_mod_cast shortcutIterate_pos_of_pos hn.1 j
  have hleR : (shortcutStep^[j] n : ℝ) ≤ n := by exact_mod_cast hle
  exact (not_le_of_gt hlog) (Real.log_le_log hpos hleR)

/-- An incoming critical predecessor is a smaller positive integer. -/
theorem ShortcutCriticalParent.lt {x y : ℕ} (h : ShortcutCriticalParent x y) : x < y := by
  obtain ⟨hc, j, hj, hxy, _⟩ := h
  exact hxy ▸ hc.lt_iterate hj

private theorem eq_clocks_of_critical_hit {n y i j : ℕ} (hy : IsShortcutCritical y)
    (hi : shortcutStep^[i] n = y) (hj : shortcutStep^[j] n = y) : i = j := by
  have hno {a b : ℕ} (hab : a < b) (ha : shortcutStep^[a] n = y)
      (hb : shortcutStep^[b] n = y) : False := by
    have hreturn : shortcutStep^[b-a] y = y := by
      calc
        _ = shortcutStep^[b-a] (shortcutStep^[a] n) := congrArg _ ha.symm
        _ = shortcutStep^[b] n := by rw [← iterate_add_apply, Nat.sub_add_cancel hab.le]
        _ = _ := hb
    exact (ne_of_gt (hy.lt_iterate (by omega : 0 < b-a))) hreturn
  rcases lt_trichotomy i j with h | h | h
  · exact (hno h hi hj).elim
  · exact h
  · exact (hno h hj hi).elim

private theorem parent_hit_clock {n x y i t : ℕ} (hy : IsShortcutCritical y)
    (hp : ShortcutCriticalParent x y)
    (hi : shortcutStep^[i] n = x) (ht : shortcutStep^[t] n = y) :
    i < t ∧ ∀ j, i < j → j < t → shortcutParityDrift t n < shortcutParityDrift j n := by
  obtain ⟨_, k, hk, hxy, hmin⟩ := hp
  have hs : shortcutStep^[k+i] n = y := by rw [iterate_add_apply, hi, hxy]
  have he := eq_clocks_of_critical_hit hy hs ht
  refine ⟨by omega, fun j hij hjt => ?_⟩
  have hlocal := hmin (j-i) (by omega) (by omega)
  have ha := shortcutParityDrift_add i k n
  rw [Nat.add_comm i k, he, hi] at ha
  have hb := shortcutParityDrift_add i (j-i) n
  rw [Nat.add_sub_of_le hij.le, hi] at hb
  linarith

/-- A source reaching a critical target either first enters there, or
reaches an immediate critical predecessor. -/
theorem shortcutReachesCritical_iff_entry_or_parent {n y : ℕ}
    (hn : 0 < n) (hy : IsShortcutCritical y) :
    shortcutReachesTarget y n ↔
      ShortcutFirstCriticalEntry y n ∨
        ∃ x, ShortcutCriticalParent x y ∧ shortcutReachesTarget x n := by
  constructor
  · rintro ⟨t, ht⟩
    have hct : IsShortcutCritical (shortcutStep^[t] n) := ht ▸ hy
    have hafter := (isShortcutCritical_iterate_iff hn t).1 hct
    rcases previous_shortcutDriftMinimum_or_first n t hafter with h | h
    · obtain ⟨i, hi, hmin, hblock⟩ := h
      refine Or.inr ⟨shortcutStep^[i] n, ?_, ⟨i,rfl⟩⟩
      refine ⟨(isShortcutCritical_iterate_iff hn i).2 hmin, t-i, by omega, ?_, ?_⟩
      · rw [← iterate_add_apply, Nat.sub_add_cancel hi.le, ht]
      · intro j hj hjt
        have ha := shortcutParityDrift_add i (t-i) n
        rw [Nat.add_sub_of_le hi.le] at ha
        have hb := shortcutParityDrift_add i j n
        linarith [hblock (i+j) (by omega) (by omega)]
    · refine Or.inl ⟨t, ht, hy, fun j hj hc => ?_⟩
      exact (not_lt_of_gt (h j hj)) ((isShortcutCritical_iterate_iff hn j).1 hc t hj)
  · rintro (⟨t,ht,_,_⟩ | ⟨x, ⟨_,k,_,hxy,_⟩, i, hi⟩)
    · exact ⟨t,ht⟩
    · exact ⟨k+i, by rw [iterate_add_apply, hi, hxy]⟩

/-- A source that first enters at a target does not reach any of its
immediate critical predecessors. -/
theorem ShortcutFirstCriticalEntry.not_reaches_parent {n x y : ℕ}
    (he : ShortcutFirstCriticalEntry y n) (hp : ShortcutCriticalParent x y) :
    ¬shortcutReachesTarget x n := by
  rintro ⟨i, hi⟩
  obtain ⟨t, ht, hy, hbefore⟩ := he
  exact hbefore i (parent_hit_clock hy hp hi ht).1 (hi ▸ hp.1)

/-- The predecessor basins of distinct immediate critical parents are
disjoint. -/
theorem eq_criticalParents_of_common_source {n x x' y : ℕ} (hn : 0 < n)
    (hy : IsShortcutCritical y) (hx : ShortcutCriticalParent x y)
    (hx' : ShortcutCriticalParent x' y)
    (hr : shortcutReachesTarget x n) (hr' : shortcutReachesTarget x' n) : x = x' := by
  obtain ⟨i, hi⟩ := hr
  obtain ⟨j, hj⟩ := hr'
  obtain ⟨k, _, hxy, _⟩ := hx.2
  have ht : shortcutStep^[k+i] n = y := by rw [iterate_add_apply, hi, hxy]
  obtain ⟨hi', hli⟩ := parent_hit_clock hy hx hi ht
  obtain ⟨hj', hlj⟩ := parent_hit_clock hy hx' hj ht
  have hci : IsShortcutCritical (shortcutStep^[i] n) := hi ▸ hx.1
  have hcj : IsShortcutCritical (shortcutStep^[j] n) := hj ▸ hx'.1
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact (not_lt_of_gt (hli j hlt hj')) ((isShortcutCritical_iterate_iff hn j).1 hcj _ hj') |>.elim
  · rw [he, hj] at hi
    exact hi.symm
  · exact (not_lt_of_gt (hlj i hgt hi')) ((isShortcutCritical_iterate_iff hn i).1 hci _ hi') |>.elim

/-- First-entry sources are exactly those reaching the target without
reaching any immediate critical predecessor. -/
theorem shortcutFirstCriticalEntry_iff_reach_and_avoid {n y : ℕ}
    (hn : 0 < n) (hy : IsShortcutCritical y) :
    ShortcutFirstCriticalEntry y n ↔
      shortcutReachesTarget y n ∧
        ∀ x, ShortcutCriticalParent x y → ¬shortcutReachesTarget x n := by
  constructor
  · intro he
    have hcopy := he
    obtain ⟨t,ht,_,_⟩ := hcopy
    exact ⟨⟨t,ht⟩, fun _ hp => he.not_reaches_parent hp⟩
  · rintro ⟨hr, havoid⟩
    rcases (shortcutReachesCritical_iff_entry_or_parent hn hy).1 hr with he | ⟨x,hp,hx⟩
    · exact he
    · exact (havoid x hp hx).elim

private theorem shortcutReachesTarget_step_iff {n y : ℕ} (hy : n ≠ y) :
    shortcutReachesTarget y (shortcutStep n) ↔ shortcutReachesTarget y n := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t+1, by rw [iterate_succ_apply, ht]⟩
  · rintro ⟨t, ht⟩
    cases t with
    | zero => exact (hy ht).elim
    | succ t => exact ⟨t, by simpa only [iterate_succ_apply] using ht⟩

/-- The first-entry indicator is preserved by a step off its finite defect
set, consisting of the target and its immediate critical parents. -/
theorem shortcutFirstCriticalEntry_step_iff {n y : ℕ} (hn : 0 < n)
    (hy : IsShortcutCritical y) (hne : n ≠ y) (hp : ¬ShortcutCriticalParent n y) :
    ShortcutFirstCriticalEntry y (shortcutStep n) ↔ ShortcutFirstCriticalEntry y n := by
  have hn' : 0 < shortcutStep n := by simpa using shortcutIterate_pos_of_pos hn 1
  rw [shortcutFirstCriticalEntry_iff_reach_and_avoid hn' hy,
    shortcutFirstCriticalEntry_iff_reach_and_avoid hn hy, shortcutReachesTarget_step_iff hne]
  have hpar (x : ℕ) (hx : ShortcutCriticalParent x y) :
      shortcutReachesTarget x (shortcutStep n) ↔ shortcutReachesTarget x n :=
    shortcutReachesTarget_step_iff (fun he => hp (he.symm ▸ hx))
  constructor
  · rintro ⟨h,ha⟩
    exact ⟨h, fun x hx hr => ha x hx ((hpar x hx).2 hr)⟩
  · rintro ⟨h,ha⟩
    exact ⟨h, fun x hx hr => ha x hx ((hpar x hx).1 hr)⟩

/-- The finite list of immediate critical parents. -/
noncomputable def shortcutCriticalParents (y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range y).filter (fun x => ShortcutCriticalParent x y)

private theorem mem_shortcutCriticalParents {x y : ℕ} :
    x ∈ shortcutCriticalParents y ↔ ShortcutCriticalParent x y := by
  classical
  simp only [shortcutCriticalParents, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨h.lt, h⟩⟩

private theorem positiveFraction_congr_pos {P Q : ℕ → Prop} (N : ℕ)
    (h : ∀ n > 0, P n ↔ Q n) :
    positiveStartsFraction P N = positiveStartsFraction Q N := by
  classical
  unfold positiveStartsFraction
  have hf : ((Finset.range N).filter fun j => P (j+1)) =
      ((Finset.range N).filter fun j => Q (j+1)) := by
    ext j
    simp only [Finset.mem_filter]
    rw [h (j+1) (by omega)]
  rw [hf]

private theorem positiveFraction_eq_sum_of_partition (B : Finset ℕ)
    (P : ℕ → Prop) (Q : ℕ → ℕ → Prop) (N : ℕ) (hzero : 0 ∉ B)
    (hcover : ∀ n > 0, P n ↔ ∃ a ∈ B, Q a n)
    (hunique : ∀ n > 0, ∀ a b, a ∈ B → b ∈ B → Q a n → Q b n → a = b) :
    positiveStartsFraction P N = ∑ a ∈ B, positiveStartsFraction (Q a) N := by
  classical
  let label n := if h : ∃ a ∈ B, Q a n then h.choose else 0
  calc
    _ = positiveStartsFraction (fun n => label n ∈ B) N := by
      apply positiveFraction_congr_pos
      intro n hn
      rw [hcover n hn]
      by_cases h : ∃ a ∈ B, Q a n
      · simp [label, h, h.choose_spec.1]
      · simp [label, h, hzero]
    _ = ∑ a ∈ B, positiveStartsFraction (fun n => label n = a) N :=
      positiveStartsFraction_eq_sum_of_fibres label B N
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      apply positiveFraction_congr_pos
      intro n hn
      by_cases h : ∃ b ∈ B, Q b n
      · change (if h' : ∃ b ∈ B, Q b n then h'.choose else 0) = a ↔ Q a n
        rw [dite_eq_left h]
        exact ⟨fun he => he ▸ h.choose_spec.2,
          fun hc => hunique n hn _ _ h.choose_spec.1 ha h.choose_spec.2 hc⟩
      · have hA : 0 ≠ a := fun he => hzero (he.symm ▸ ha)
        have hQ : ¬Q a n := fun he => h ⟨a,ha,he⟩
        simp [label, h, hA, hQ]

/-- The disjoint critical-entry partition gives an exact mass identity on
every finite positive source sample. -/
theorem positiveStartsFraction_critical_entry_partition {y : ℕ}
    (hy : IsShortcutCritical y) (N : ℕ) :
    positiveStartsFraction (shortcutReachesTarget y) N =
      positiveStartsFraction (ShortcutFirstCriticalEntry y) N +
        ∑ x ∈ shortcutCriticalParents y, positiveStartsFraction (shortcutReachesTarget x) N := by
  classical
  let A := shortcutCriticalParents y
  let B := insert y A
  let Q := fun x n => if x = y then ShortcutFirstCriticalEntry y n else shortcutReachesTarget x n
  have hA {x : ℕ} (hx : x ∈ A) : ShortcutCriticalParent x y :=
    mem_shortcutCriticalParents.mp hx
  have hne {x : ℕ} (hx : x ∈ A) : x ≠ y := (hA hx).lt.ne
  have hzero : 0 ∉ B := by
    intro h
    rcases Finset.mem_insert.mp h with he | ha
    · have hypos := hy.1
      omega
    · exact (Nat.lt_irrefl 0) (hA ha).1.1
  have hcover (n : ℕ) (hn : 0 < n) :
      shortcutReachesTarget y n ↔ ∃ x ∈ B, Q x n := by
    rw [shortcutReachesCritical_iff_entry_or_parent hn hy]
    constructor
    · rintro (he | ⟨x,hp,hr⟩)
      · exact ⟨y, Finset.mem_insert_self _ _, by simpa [Q] using he⟩
      · exact ⟨x, Finset.mem_insert_of_mem (mem_shortcutCriticalParents.mpr hp),
          by simpa [Q, hp.lt.ne] using hr⟩
    · rintro ⟨x,hx,hq⟩
      rcases Finset.mem_insert.mp hx with he | ha
      · exact Or.inl (by simpa [Q,he] using hq)
      · exact Or.inr ⟨x,hA ha, by simpa [Q,hne ha] using hq⟩
  have huniq (n : ℕ) (hn : 0 < n) (x x' : ℕ)
      (hx : x ∈ B) (hx' : x' ∈ B) (hq : Q x n) (hq' : Q x' n) : x = x' := by
    rcases Finset.mem_insert.mp hx with he | ha <;>
      rcases Finset.mem_insert.mp hx' with he' | ha'
    · exact he.trans he'.symm
    · have hent : ShortcutFirstCriticalEntry y n := by simpa [Q,he] using hq
      have hr : shortcutReachesTarget x' n := by simpa [Q,hne ha'] using hq'
      exact (hent.not_reaches_parent (hA ha') hr).elim
    · have hr : shortcutReachesTarget x n := by simpa [Q,hne ha] using hq
      have hent : ShortcutFirstCriticalEntry y n := by simpa [Q,he'] using hq'
      exact (hent.not_reaches_parent (hA ha) hr).elim
    · exact eq_criticalParents_of_common_source hn hy (hA ha) (hA ha')
        (by simpa [Q,hne ha] using hq) (by simpa [Q,hne ha'] using hq')
  rw [positiveFraction_eq_sum_of_partition B _ Q N hzero hcover huniq]
  have hyA : y ∉ A := fun h => hne h rfl
  rw [show B = insert y A from rfl, Finset.sum_insert hyA]
  congr 1
  · apply positiveFraction_congr_pos
    intro n _
    simp [Q]
  · apply Finset.sum_congr rfl
    intro a ha
    apply positiveFraction_congr_pos
    intro n _
    simp [Q, hne ha]

/-- Actual first-entry sources stay above the target's height up to the
explicit allowance for accumulated logarithmic correction. -/
theorem log_shortcutHeight_lower_of_firstCriticalEntry {n y : ℕ} (hn : 0 < n)
    (he : ShortcutFirstCriticalEntry y n) {C : ℝ}
    (hC : ∀ h, (∑ j ∈ Finset.range h, shortcutLogCorrection (shortcutStep^[j] n)) ≤ C)
    (i : ℕ) : Real.log (y : ℝ) - C ≤ Real.log (shortcutStep^[i] n : ℝ) := by
  obtain ⟨t, ht, hy, hfirst⟩ := he
  have hcrit : IsShortcutCritical (shortcutStep^[t] n) := ht ▸ hy
  have hafter := (isShortcutCritical_iterate_iff hn t).1 hcrit
  rcases previous_shortcutDriftMinimum_or_first n t hafter with h | h
  · obtain ⟨j, hj, hmin, _⟩ := h
    exact (hfirst j hj ((isShortcutCritical_iterate_iff hn j).2 hmin)).elim
  · have hl := log_shortcutHeight_lower_of_first_driftMinimum hn h hafter (hC t) i
    simpa only [ht] using hl

/-- Every escaping positive start has a first critical entry. -/
theorem exists_shortcutFirstCriticalEntry_of_unbounded {n : ℕ} (hn : 0 < n)
    (hu : HasUnboundedOrbit n) : ∃ y, ShortcutFirstCriticalEntry y n := by
  classical
  obtain ⟨R, _⟩ := exists_shortcutDriftRecords_of_unbounded hn hu 0
  have hex : ∃ t, IsShortcutCritical (shortcutStep^[t] n) :=
    ⟨R.clock 0, (isShortcutCritical_iterate_iff hn (R.clock 0)).2 (R.minimum 0)⟩
  let t := Nat.find hex
  refine ⟨shortcutStep^[t] n, t, rfl, Nat.find_spec hex, fun j hj hc => ?_⟩
  exact (not_le_of_gt hj) (Nat.find_min' hex hc)

/-- The actual first critical mark has a unique target. -/
theorem eq_shortcutFirstCriticalEntry_target {n y y' : ℕ}
    (h : ShortcutFirstCriticalEntry y n) (h' : ShortcutFirstCriticalEntry y' n) :
    y = y' := by
  obtain ⟨i, hi, hy, hbefore⟩ := h
  obtain ⟨j, hj, hy', hbefore'⟩ := h'
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact (hbefore' i hlt (hi ▸ hy)).elim
  · rw [he, hj] at hi
    exact hi.symm
  · exact (hbefore j hgt (hj ▸ hy')).elim

/-- Restarting at an attained running height minimum preserves the first
critical-entry label. Every earlier state has a later height at most its own. -/
theorem shortcutFirstCriticalEntry_iterate_iff_of_height_min {n y t : ℕ}
    (hmin : ∀ j < t, shortcutStep^[t] n ≤ shortcutStep^[j] n) :
    ShortcutFirstCriticalEntry y n ↔ ShortcutFirstCriticalEntry y (shortcutStep^[t] n) := by
  have hbefore (j : ℕ) (hj : j < t) : ¬ IsShortcutCritical (shortcutStep^[j] n) := by
    intro hc
    have hlt := hc.lt_iterate (j := t - j) (by omega)
    rw [← iterate_add_apply, Nat.sub_add_cancel hj.le] at hlt
    exact (not_lt_of_ge (hmin j hj)) hlt
  constructor
  · rintro ⟨u, hu, hy, hfirst⟩
    have htu : t ≤ u := by
      by_contra! h
      exact hbefore u h (hu ▸ hy)
    refine ⟨u - t, ?_, hy, fun j hj => ?_⟩
    · rwa [← iterate_add_apply, Nat.sub_add_cancel htu]
    · rw [← iterate_add_apply]
      exact hfirst (j + t) (by omega)
  · rintro ⟨u, hu, hy, hfirst⟩
    refine ⟨u + t, (iterate_add_apply _ _ _ _).trans hu, hy, fun j hj => ?_⟩
    by_cases h : j < t
    · exact hbefore j h
    · have hh := hfirst (j - t) (by omega)
      rwa [← iterate_add_apply, Nat.sub_add_cancel (by omega : t ≤ j)] at hh

end CollatzConjecture
