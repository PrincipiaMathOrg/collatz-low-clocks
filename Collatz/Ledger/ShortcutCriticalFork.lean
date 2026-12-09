import Collatz.Ledger.ShortcutCriticalMerge

/-! # The physical fork in two incoming critical blocks -/

namespace CollatzConjecture

open Function

private theorem criticalState_not_even {n : ℕ} (h : IsShortcutCritical n) : ¬Even n := by
  intro he
  have hd := h.2 1 zero_lt_one
  have hstep : shortcutParityDrift 1 n = -Real.log 2 := by
    simp [shortcutParityDrift, shortcutSlope, he]
  rw [hstep] at hd
  linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]

private theorem twice_shortcutStep_of_even_or_odd (n : ℕ) :
    2 * shortcutStep n = if Even n then n else 3*n+1 := by
  by_cases he : Even n
  · simp only [shortcutStep, ite_eq_left he]
    rw [Nat.even_iff] at he
    omega
  · simp only [shortcutStep, ite_eq_right he]
    rw [Nat.even_iff] at he
    omega

/-- The two different inputs at a shortcut merger force its ternary class,
and one of the inputs is its even predecessor. -/
theorem shortcutFork_mod_three_and_evenParent {u v z : ℕ}
    (hu : shortcutStep u = z) (hv : shortcutStep v = z) (hne : u ≠ v) :
    z % 3 = 2 ∧ (u = 2*z ∨ v = 2*z) := by
  have ha := twice_shortcutStep_of_even_or_odd u
  have hb := twice_shortcutStep_of_even_or_odd v
  rw [hu] at ha
  rw [hv] at hb
  by_cases hea : Even u <;> by_cases heb : Even v
  all_goals simp [hea, heb] at ha hb
  all_goals omega

private theorem shortcut_predecessor_of_twice_fork {u z : ℕ}
    (h : shortcutStep u = 2*z) (hz : z % 3 = 2) : u = 4*z := by
  have ha := twice_shortcutStep_of_even_or_odd u
  rw [h] at ha
  by_cases he : Even u <;> simp [he] at ha <;> omega

private theorem shortcut_earlier_four_at_fork {p z i : ℕ} (hp : IsShortcutCritical p)
    (hi : 0 < i) (he : shortcutStep^[i-1] p = 2*z) (hz : z % 3 = 2) :
    ∃ j < i, shortcutStep^[j] p = 4*z := by
  have hi2 : 2 ≤ i := by
    by_contra! hlt
    have h1 : i - 1 = 0 := by omega
    rw [h1, iterate_zero_apply] at he
    exact criticalState_not_even hp (by rw [he]; exact even_two_mul z)
  have he' : shortcutStep (shortcutStep^[i-2] p) = 2*z := by
    rw [← iterate_succ_apply' shortcutStep (i-2) p, show (i-2).succ = i-1 by omega, he]
  exact ⟨i-2, by omega, shortcut_predecessor_of_twice_fork he' hz⟩

private theorem not_critical_inside_parent_block {p h i : ℕ}
    (hi : 0 < i) (hih : i < h)
    (hmin : ∀ j, 0 < j → j < h → shortcutParityDrift h p < shortcutParityDrift j p) :
    ¬IsShortcutCritical (shortcutStep^[i] p) := by
  intro hc
  have hs := shortcutParityDrift_add i (h-i) p
  rw [Nat.add_sub_of_le hih.le] at hs
  linarith only [hmin i hi hih, hs, hc.2 (h-i) (by omega)]

/-- Distinct critical parents force a common shortcut state with an earlier
visit to four times that state on one arm. The common suffix has negative
coefficient drift unless it is empty. -/
theorem shortcutCriticalFork_has_fourfold_peak {p q w : ℕ}
    (hp : ShortcutCriticalParent p w) (hq : ShortcutCriticalParent q w) (hne : p ≠ q) :
    ∃ z t, z % 3 = 2 ∧ shortcutStep^[t] z = w ∧
      (t = 0 ∨ shortcutParityDrift t z < 0) ∧
      shortcutReachesTarget z p ∧ shortcutReachesTarget z q ∧
      ((∃ a b, a < b ∧ shortcutStep^[a] p = 4*z ∧ shortcutStep^[b] p = w) ∨
        (∃ a b, a < b ∧ shortcutStep^[a] q = 4*z ∧ shortcutStep^[b] q = w)) := by
  classical
  have hp_lt := hp.lt
  have hq_lt := hq.lt
  obtain ⟨hp, m, hm, hpm, hminp⟩ := hp
  obtain ⟨hq, n, hn, hqn, hminq⟩ := hq
  let P := fun i => i ≤ m ∧ ∃ j ≤ n, shortcutStep^[i] p = shortcutStep^[j] q
  have hex : ∃ i, P i := ⟨m, le_rfl, n, le_rfl, hpm.trans hqn.symm⟩
  let i := Nat.find hex
  obtain ⟨him, j, hjn, hjoin⟩ := Nat.find_spec hex
  have hi : 0 < i := by
    by_contra! hi
    have hzero : i = 0 := by omega
    change shortcutStep^[i] p = shortcutStep^[j] q at hjoin
    rw [hzero, iterate_zero_apply] at hjoin
    rcases Nat.eq_zero_or_pos j with hj | hj
    · exact hne (by simpa [hj] using hjoin)
    · rcases lt_or_eq_of_le hjn with hlt | he
      · exact not_critical_inside_parent_block hj hlt hminq (hjoin ▸ hp)
      · rw [he, hqn] at hjoin
        exact hp_lt.ne hjoin
  have hj : 0 < j := by
    by_contra! hj
    have hzero : j = 0 := by omega
    rw [hzero, iterate_zero_apply] at hjoin
    rcases lt_or_eq_of_le him with hlt | he
    · exact not_critical_inside_parent_block hi hlt hminp (hjoin.symm ▸ hq)
    · rw [he, hpm] at hjoin
      exact hq_lt.ne hjoin.symm
  let z := shortcutStep^[i] p
  have huz : shortcutStep (shortcutStep^[i-1] p) = z := by
    rw [← iterate_succ_apply' shortcutStep (i-1) p, show (i-1).succ = i by omega]
  have hvz : shortcutStep (shortcutStep^[j-1] q) = z := by
    rw [← iterate_succ_apply' shortcutStep (j-1) q, show (j-1).succ = j by omega]
    exact hjoin.symm
  have hdifferent : shortcutStep^[i-1] p ≠ shortcutStep^[j-1] q := by
    intro h
    have he : P (i-1) := ⟨by omega, j-1, by omega, h⟩
    have hle := Nat.find_min' hex he
    change i ≤ i-1 at hle
    omega
  have htail : shortcutStep^[m-i] z = w := by
    dsimp only [z]
    rw [← iterate_add_apply, Nat.sub_add_cancel him, hpm]
  have hnegative : m-i = 0 ∨ shortcutParityDrift (m-i) z < 0 := by
    rcases lt_or_eq_of_le him with hlt | he
    · right
      have hadd := shortcutParityDrift_add i (m-i) p
      rw [Nat.add_sub_of_le him] at hadd
      change shortcutParityDrift (m-i) (shortcutStep^[i] p) < 0
      linarith only [hadd, hminp i hi hlt]
    · exact Or.inl (Nat.sub_eq_zero_of_le he.ge)
  obtain ⟨hz, hfour⟩ := shortcutFork_mod_three_and_evenParent huz hvz hdifferent
  refine ⟨z, m-i, hz, htail, hnegative, ⟨i,rfl⟩, ⟨j,hjoin.symm⟩, ?_⟩
  rcases hfour with hp2 | hq2
  · obtain ⟨a, ha, hva⟩ := shortcut_earlier_four_at_fork hp hi hp2 hz
    exact Or.inl ⟨a,m,ha.trans_le him,hva,hpm⟩
  · obtain ⟨a, ha, hva⟩ := shortcut_earlier_four_at_fork hq hj hq2 hz
    exact Or.inr ⟨a,n,ha.trans_le hjn,hva,hqn⟩

/-- Ordinary and shortcut reachability agree at odd targets. -/
theorem shortcutReachesTarget_iff_reachesTarget_of_odd {y n : ℕ} (hy : Odd y) :
    shortcutReachesTarget y n ↔ reachesTarget y n := by
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate j n
    exact ⟨i,hi.trans hj⟩
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj⟩ := exists_shortcutIterate_eq_oddCollatzIterate (i := i) (n := n)
      (by rw [hi]; exact hy)
    exact ⟨j,hj.trans hi⟩

/-- An ordinary true last-exit bypass by a low source forces an actual
shortcut fork with a fourfold peak on one incoming critical block. -/
theorem exists_shortcutCriticalFork_of_ordinary_low_bypass {q s x y R a : ℕ}
    (hq : IsShortcutCritical q) (hqx : reachesTarget x q) (hx : x ≤ R)
    (hxy : ∃ i > 0, collatzStep^[i] x = y)
    (hhigh : ∀ i > 0, R < collatzStep^[i] x) (hyOdd : Odd y)
    (hs : 0 < s) (hsy : reachesTarget y s) (hmiss : ¬reachesTarget x s) (ha : 2^a ≤ R)
    (hsize : Real.log (s : ℝ) + 300 * (99 / 50 : ℝ)^10 < Real.log (R : ℝ)) :
    ∃ r w p p' z, ShortcutFirstCriticalEntry r s ∧ r < R ∧ R < w ∧ IsShortcutCritical w ∧
      Real.log (w : ℝ) - 300 * (99 / 50 : ℝ)^10 * (99 / 100 : ℝ)^a ≤ Real.log (y : ℝ) ∧
      p ≠ p' ∧ ShortcutCriticalParent p w ∧ ShortcutCriticalParent p' w ∧
      shortcutReachesTarget p q ∧ shortcutReachesTarget p' r ∧ R < z ∧ z % 3 = 2 ∧
      shortcutReachesTarget w z ∧
      ((∃ i j, i < j ∧ shortcutStep^[i] p = 4*z ∧ shortcutStep^[j] p = w) ∨
        (∃ i j, i < j ∧ shortcutStep^[i] p' = 4*z ∧ shortcutStep^[j] p' = w)) := by
  have hxOdd : Odd x := by
    rw [Nat.odd_iff]
    by_contra! hnot
    have he : Even x := by rw [Nat.even_iff]; omega
    have hn := hhigh 1 (by decide)
    simp only [iterate_one, collatzStep, ite_eq_left he] at hn
    omega
  have hqEntry : ShortcutFirstCriticalEntry q q :=
    ⟨0, by simp, hq, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  have hxUnbounded : HasUnboundedOrbit x := by
    obtain ⟨i,hi⟩ := hqx
    exact hi ▸ hasUnboundedOrbit_iterate (hasUnboundedOrbit_of_shortcutFirstCriticalEntry hq.1 hqEntry) i
  have hTail (j : ℕ) (hj : 0 < j) : R < shortcutStep^[j] x := by
    obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate j x
    have hp : 0 < i := by
      by_contra! h0
      have he : i = 0 := by omega
      have hj0 : j = 0 := injective_shortcutIterates_of_hasUnboundedOrbit hxUnbounded
        (by simpa only [he, iterate_zero_apply] using hi.symm)
      omega
    exact hi ▸ hhigh i hp
  obtain ⟨i,hi,hiy⟩ := hxy
  have hyHigh : R < y := hiy ▸ hhigh i hi
  obtain ⟨j,hjy⟩ := (shortcutReachesTarget_iff_reachesTarget_of_odd hyOdd).2 ⟨i,hiy⟩
  have hj : 0 < j := by
    by_contra! h0
    have he : j = 0 := by omega
    rw [he, iterate_zero_apply] at hjy
    omega
  have hqx' := (shortcutReachesTarget_iff_reachesTarget_of_odd hxOdd).2 hqx
  obtain ⟨r,w,p,p',hr,hrlt,hw,hwCrit,hwBound,hne,hp,hp',hqp,hrp⟩ :=
    exists_shortcutCriticalMerge_of_low_bypass hq hqx' ⟨j,hj,hjy⟩ hTail
      hs ((shortcutReachesTarget_iff_reachesTarget_of_odd hyOdd).2 hsy)
      (fun h => hmiss ((shortcutReachesTarget_iff_reachesTarget_of_odd hxOdd).1 h)) ha hsize
  obtain ⟨z,t,hz,ht,_,hzp,hzp',hpeak⟩ := shortcutCriticalFork_has_fourfold_peak hp hp' hne
  have hcomp {u v b : ℕ} (huv : shortcutReachesTarget v u) (hvb : shortcutReachesTarget b v) :
      shortcutReachesTarget b u := by
    obtain ⟨i,hi⟩ := huv
    obtain ⟨j,hj⟩ := hvb
    exact ⟨j+i, by rwa [iterate_add_apply, hi]⟩
  have hsr : shortcutReachesTarget r s := by
    obtain ⟨i,hi,_,_⟩ := hr
    exact ⟨i,hi⟩
  have hzHigh : R < z := by
    by_contra! hlo
    obtain ⟨i,hi⟩ := hqx'
    obtain ⟨k,hk⟩ := hcomp hqp hzp
    have hle : k ≤ i := by
      by_contra! hik
      have hh := hTail (k-i) (by omega)
      rw [← hi, ← iterate_add_apply, Nat.sub_add_cancel hik.le, hk] at hh
      exact (not_lt_of_ge hlo) hh
    have hzx : shortcutReachesTarget x z :=
      ⟨i-k, by rw [← hk, ← iterate_add_apply, Nat.sub_add_cancel hle, hi]⟩
    have hsx := hcomp hsr (hcomp hrp (hcomp hzp' hzx))
    exact hmiss ((shortcutReachesTarget_iff_reachesTarget_of_odd hxOdd).1 hsx)
  exact ⟨r,w,p,p',z,hr,hrlt,hw,hwCrit,hwBound,hne,hp,hp',hqp,hrp,
    hzHigh,hz,⟨t,ht⟩,hpeak⟩

end CollatzConjecture
