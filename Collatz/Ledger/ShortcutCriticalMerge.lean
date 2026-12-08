import Collatz.Ledger.ShortcutCriticalEntryTail

/-! # A low bypass has a physical merger of two critical histories -/

namespace CollatzConjecture

open Function

private theorem shortcutReach_trans {a b c : ℕ}
    (hab : shortcutReachesTarget b a) (hbc : shortcutReachesTarget c b) :
    shortcutReachesTarget c a := by
  obtain ⟨i, hi⟩ := hab
  obtain ⟨j, hj⟩ := hbc
  exact ⟨j+i, by rwa [iterate_add_apply, hi]⟩

private theorem firstCriticalEntry_self {x : ℕ} (hx : IsShortcutCritical x) :
    ShortcutFirstCriticalEntry x x :=
  ⟨0, by simp, hx, fun j hj => (Nat.not_lt_zero j hj).elim⟩

private theorem exists_parent_of_distinct_critical_hits {x y : ℕ}
    (hx : IsShortcutCritical x) (hy : IsShortcutCritical y)
    (hxy : shortcutReachesTarget y x) (hne : y ≠ x) :
    ∃ p, ShortcutCriticalParent p y ∧ shortcutReachesTarget p x := by
  rcases (shortcutReachesCritical_iff_entry_or_parent hx.1 hy).mp hxy with he | hp
  · exact (hne (eq_shortcutFirstCriticalEntry_target he (firstCriticalEntry_self hx))).elim
  · exact hp

/-- Two critical origins that miss one another but reach a common critical
state have a first common critical state with distinct immediate parents. -/
theorem exists_two_shortcutCriticalParents_of_common_target {a b y : ℕ}
    (ha : IsShortcutCritical a) (hb : IsShortcutCritical b) (hy : IsShortcutCritical y)
    (hay : shortcutReachesTarget y a) (hby : shortcutReachesTarget y b)
    (hab : ¬shortcutReachesTarget b a) (hba : ¬shortcutReachesTarget a b) :
    ∃ w ≤ y, IsShortcutCritical w ∧ shortcutReachesTarget w a ∧ shortcutReachesTarget w b ∧
      ∃ p q, p ≠ q ∧ ShortcutCriticalParent p w ∧ ShortcutCriticalParent q w ∧
        shortcutReachesTarget p a ∧ shortcutReachesTarget q b := by
  classical
  let P := fun w => IsShortcutCritical w ∧ shortcutReachesTarget w a ∧ shortcutReachesTarget w b
  have hex : ∃ w, P w := ⟨y, hy, hay, hby⟩
  let w := Nat.find hex
  obtain ⟨hw, hwa, hwb⟩ := Nat.find_spec hex
  have hneA : w ≠ a := fun h => hba (h ▸ hwb)
  have hneB : w ≠ b := fun h => hab (h ▸ hwa)
  obtain ⟨p, hp, hpa⟩ := exists_parent_of_distinct_critical_hits ha hw hwa hneA
  obtain ⟨q, hq, hqb⟩ := exists_parent_of_distinct_critical_hits hb hw hwb hneB
  refine ⟨w, Nat.find_min' hex ⟨hy, hay, hby⟩, hw, hwa, hwb, p, q, ?_, hp, hq, hpa, hqb⟩
  intro he
  have hcommon : P p := ⟨hp.1, hpa, by simpa only [he] using hqb⟩
  exact (not_lt_of_ge (Nat.find_min' hex hcommon)) hp.lt

private theorem shortcutOrbit_unbounded_of_hit {u v : ℕ}
    (hv : HasUnboundedOrbit v) (huv : shortcutReachesTarget v u) :
    HasUnboundedOrbit u := by
  obtain ⟨t, ht⟩ := huv
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate t u
  intro B
  obtain ⟨j, hj⟩ := hv B
  exact ⟨j+i, by rwa [iterate_add_apply, hi, ht]⟩

private theorem shortcut_reaches_exit_or_above {q x w R : ℕ}
    (hqx : shortcutReachesTarget x q) (hqw : shortcutReachesTarget w q)
    (hhigh : ∀ j > 0, R < shortcutStep^[j] x) :
    shortcutReachesTarget x w ∨ R < w := by
  obtain ⟨i, hi⟩ := hqx
  obtain ⟨j, hj⟩ := hqw
  by_cases h : j ≤ i
  · exact Or.inl ⟨i-j, by rw [← hj, ← iterate_add_apply, Nat.sub_add_cancel h, hi]⟩
  · right
    have hji : i < j := Nat.lt_of_not_ge h
    have hs := hhigh (j-i) (by omega)
    rwa [← hi, ← iterate_add_apply, Nat.sub_add_cancel hji.le, hj] at hs

/-- A sufficiently low source bypassing the lower exit gives a critical
merger above the cutoff and within the high-tail correction of the upper
target. Both distinct immediate parents are reached from specified low origins. -/
theorem exists_shortcutCriticalMerge_of_low_bypass {q s x y R a : ℕ}
    (hq : IsShortcutCritical q) (hqx : shortcutReachesTarget x q)
    (hxy : ∃ t > 0, shortcutStep^[t] x = y)
    (hhigh : ∀ t > 0, R < shortcutStep^[t] x)
    (hs : 0 < s) (hsy : shortcutReachesTarget y s)
    (hmiss : ¬shortcutReachesTarget x s) (ha : 2^a ≤ R)
    (hsize : Real.log (s : ℝ) + 300 * (99 / 50 : ℝ)^10 < Real.log (R : ℝ)) :
    ∃ r w p p', ShortcutFirstCriticalEntry r s ∧ r < R ∧ R < w ∧ IsShortcutCritical w ∧
      Real.log (w : ℝ) - 300 * (99 / 50 : ℝ)^10 * (99 / 100 : ℝ)^a ≤ Real.log (y : ℝ) ∧
      p ≠ p' ∧ ShortcutCriticalParent p w ∧ ShortcutCriticalParent p' w ∧
      shortcutReachesTarget p q ∧ shortcutReachesTarget p' r := by
  obtain ⟨t, ht, hty⟩ := hxy
  have hqy : shortcutReachesTarget y q := shortcutReach_trans hqx ⟨t, hty⟩
  have hyHigh (j : ℕ) : R < shortcutStep^[j] y := by
    rw [← hty, ← iterate_add_apply]
    exact hhigh (j+t) (by omega)
  have hyPos : 0 < y := by simpa using (Nat.zero_le R).trans_lt (hyHigh 0)
  have hyUnbounded : HasUnboundedOrbit y := by
    obtain ⟨j, hj⟩ := hqy
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate j q
    rw [← hj, ← hi]
    exact hasUnboundedOrbit_iterate
      (hasUnboundedOrbit_of_shortcutFirstCriticalEntry hq.1 (firstCriticalEntry_self hq)) i
  obtain ⟨r, hr⟩ := exists_shortcutFirstCriticalEntry_of_unbounded hs
    (shortcutOrbit_unbounded_of_hit hyUnbounded hsy)
  have hrCopy := hr
  obtain ⟨u, hu, hrCrit, _⟩ := hrCopy
  have hsr : shortcutReachesTarget r s := ⟨u, hu⟩
  have hrlt : r < R := by
    have hlow (j : ℕ) : 2^0 ≤ shortcutStep^[j] s := by
      obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate j s
      rw [← hi, pow_zero]
      exact Nat.succ_le_of_lt (iterate_collatzStep_pos hs i)
    have hh := log_shortcutHeight_lower_of_firstCriticalEntry_of_dyadicLower hs hr hlow 0
    simp only [pow_zero, mul_one, iterate_zero_apply] at hh
    by_contra! hle
    have hR : 0 < R := (Nat.pow_pos (by decide : 0 < 2)).trans_le ha
    have hlog := Real.log_le_log (by exact_mod_cast hR : (0 : ℝ) < R)
      (by exact_mod_cast hle : (R : ℝ) ≤ r)
    linarith
  have hqr : ¬shortcutReachesTarget r q := by
    intro h
    rcases shortcut_reaches_exit_or_above hqx h hhigh with hrx | hgt
    · exact hmiss (shortcutReach_trans hsr hrx)
    · exact (not_lt_of_ge hrlt.le) hgt
  have hrq : ¬shortcutReachesTarget q r := fun h =>
    hmiss (shortcutReach_trans hsr (shortcutReach_trans h hqx))
  have hry : shortcutReachesTarget y r := by
    obtain ⟨v, hv⟩ := hsy
    have huv : u ≤ v := by
      by_contra! hvu
      have h := hyHigh (u-v)
      rw [← hv, ← iterate_add_apply, Nat.sub_add_cancel hvu.le, hu] at h
      exact (not_lt_of_ge hrlt.le) h
    exact ⟨v-u, by rw [← hu, ← iterate_add_apply, Nat.sub_add_cancel huv, hv]⟩
  obtain ⟨v, hv⟩ := exists_shortcutFirstCriticalEntry_of_unbounded hyPos hyUnbounded
  have hvCopy := hv
  obtain ⟨j, hj, hvCrit, _⟩ := hvCopy
  have hyv : shortcutReachesTarget v y := ⟨j, hj⟩
  obtain ⟨w, hwv, hwCrit, hqw, hrw, p, p', hne, hp, hp', hqp, hrp⟩ :=
    exists_two_shortcutCriticalParents_of_common_target hq hrCrit hvCrit
      (shortcutReach_trans hqy hyv) (shortcutReach_trans hry hyv) hqr hrq
  have hwHigh : R < w := by
    rcases shortcut_reaches_exit_or_above hqx hqw hhigh with hwx | hh
    · exact (hmiss (shortcutReach_trans hsr (shortcutReach_trans hrw hwx))).elim
    · exact hh
  have hlog := log_shortcutHeight_lower_of_firstCriticalEntry_of_dyadicLower hyPos hv
    (fun j => ha.trans (hyHigh j).le) 0
  simp only [iterate_zero_apply] at hlog
  have hlogLe := Real.log_le_log (by exact_mod_cast hwCrit.1 : (0 : ℝ) < w)
    (by exact_mod_cast hwv : (w : ℝ) ≤ v)
  exact ⟨r, w, p, p', hr, hrlt, hwHigh, hwCrit, by linarith, hne, hp, hp', hqp, hrp⟩

/-- A reverse path from a critical target stopped at its first gain
threshold lands at a critical state. The overshoot and correction bound
localize that state in height. -/
theorem shortcutCriticalOrigin_of_reverseFirstCrossing {u v h : ℕ}
    (hu : 0 < u) (hv : IsShortcutCritical v) (huv : shortcutStep^[h] u = v)
    {D : ℝ} (hD : 0 ≤ D)
    (hfull : D < shortcutParityDrift h u)
    (hover : shortcutParityDrift h u ≤ D + Real.log (3/2 : ℝ))
    (hsuffix : ∀ i > 0, i ≤ h →
      shortcutParityDrift (h-i) (shortcutStep^[i] u) ≤ D) :
    IsShortcutCritical u ∧
      Real.log (v : ℝ) - D - Real.log (3/2 : ℝ) - 300 * (99 / 50 : ℝ)^10 ≤
        Real.log (u : ℝ) ∧
      Real.log (u : ℝ) < Real.log (v : ℝ) - D := by
  have hcrit : IsShortcutCritical u := by
    refine ⟨hu, fun i hi => ?_⟩
    by_cases hh : i ≤ h
    · have ha := shortcutParityDrift_add i (h-i) u
      rw [Nat.add_sub_of_le hh] at ha
      linarith only [ha, hfull, hsuffix i hi hh]
    · have hlt : h < i := Nat.lt_of_not_ge hh
      have ha := shortcutParityDrift_add h (i-h) u
      rw [Nat.add_sub_of_le hlt.le, huv] at ha
      linarith only [ha, hD, hfull, hv.2 (i-h) (by omega)]
  have hlow (j : ℕ) : 2^0 ≤ shortcutStep^[j] u := by
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate j u
    rw [← hi, pow_zero]
    exact Nat.succ_le_of_lt (iterate_collatzStep_pos hu i)
  have hcorrection := shortcutCorrection_prefix_le_of_unbounded_of_dyadicLower
    (k := h) hu (hasUnboundedOrbit_of_shortcutFirstCriticalEntry hu (firstCriticalEntry_self hcrit))
    (fun j _ => hlow j)
  simp only [pow_zero, mul_one] at hcorrection
  have hnonneg : 0 ≤ ∑ j ∈ Finset.range h, shortcutLogCorrection (shortcutStep^[j] u) :=
    Finset.sum_nonneg fun j _ => shortcutLogCorrection_nonneg _
  have hheight := log_shortcutIterate_eq_parityDrift_add_correction hu h
  rw [huv] at hheight
  exact ⟨hcrit, by linarith only [hheight, hcorrection, hover],
    by linarith only [hheight, hnonneg, hfull]⟩

end CollatzConjecture
