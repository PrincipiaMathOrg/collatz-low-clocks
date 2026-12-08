import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.BasinPhaseAudit

def SmallOdd (R n : ℕ) : Prop := n % 2 = 1 ∧ n ≤ R

def FirstSmallOdd (R n y : ℕ) : Prop :=
  ∃ k, shortcutStep^[k] n = y ∧ SmallOdd R y ∧
    ∀ j < k, ¬ SmallOdd R (shortcutStep^[j] n)

def LowSupport (n : ℕ) : Prop :=
  n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 8

def SevenSupport (n : ℕ) : Prop :=
  LowSupport n ∨ n = 7 ∨ n = 10 ∨ n = 11 ∨ n = 13 ∨ n = 17 ∨ n = 20 ∨ n = 26

theorem lowSupport_closed {n : ℕ} (h : LowSupport n) : LowSupport (shortcutStep n) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [shortcutStep, LowSupport]

theorem sevenSupport_closed {n : ℕ} (h : SevenSupport n) :
    SevenSupport (shortcutStep n) := by
  rcases h with h | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (lowSupport_closed h)
  all_goals norm_num [shortcutStep, SevenSupport, LowSupport]

theorem iterate_mem_of_closed {S : ℕ → Prop}
    (hc : ∀ {n}, S n → S (shortcutStep n)) {n : ℕ} (hn : S n) (k : ℕ) :
    S (shortcutStep^[k] n) := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    simpa only [Function.iterate_succ_apply] using ih (hc hn)

theorem small_seven_mem {n : ℕ} (h : SmallOdd 7 n) : SevenSupport n := by
  dsimp [SmallOdd] at h
  dsimp [SevenSupport, LowSupport]
  omega

theorem low_ne_seven {n : ℕ} (h : LowSupport n) : n ≠ 7 := by
  dsimp [LowSupport] at h
  omega

theorem seven_ne_eightyfive {n : ℕ} (h : SevenSupport n) : n ≠ 85 := by
  dsimp [SevenSupport, LowSupport] at h
  omega

theorem iterate_after {n t j : ℕ} (hj : j ≤ t) :
    shortcutStep^[t-j] (shortcutStep^[j] n) = shortcutStep^[t] n := by
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj]

theorem before_eightyfive {n t : ℕ} (ht : shortcutStep^[t] n = 85) :
    ∀ j < t, ¬ SmallOdd 7 (shortcutStep^[j] n) := by
  intro j hj hs
  have hmem := iterate_mem_of_closed (@sevenSupport_closed) (small_seven_mem hs) (t-j)
  rw [iterate_after (Nat.le_of_lt hj), ht] at hmem
  exact seven_ne_eightyfive hmem rfl

theorem eightyfive_lands_one : FirstSmallOdd 7 85 1 := by
  refine ⟨8, ?_, by norm_num [SmallOdd], ?_⟩
  · norm_num [Function.iterate_succ_apply, shortcutStep]
  · intro j hj
    interval_cases j <;> norm_num [Function.iterate_succ_apply, shortcutStep, SmallOdd]

theorem firstSmallOdd_of_reaches_eightyfive {n : ℕ}
    (h : ∃ t, shortcutStep^[t] n = 85) : FirstSmallOdd 7 n 1 := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t+8, ?_, by norm_num [SmallOdd], ?_⟩
  · rw [Nat.add_comm t 8, Function.iterate_add_apply, ht]
    norm_num [Function.iterate_succ_apply, shortcutStep]
  · intro j hj
    by_cases hbefore : j < t
    · exact before_eightyfive ht j hbefore
    · have heq : shortcutStep^[j] n = shortcutStep^[j-t] 85 := by
        rw [← ht, iterate_after (by omega)]
      rw [heq]
      have hsmall : j-t < 8 := by omega
      interval_cases d : j-t <;>
        norm_num [Function.iterate_succ_apply, shortcutStep, SmallOdd]

theorem firstSmallOdd_of_reaches_seven {n : ℕ}
    (h : ∃ t, shortcutStep^[t] n = 7) : FirstSmallOdd 7 n 7 := by
  let t := Nat.find h
  have ht : shortcutStep^[t] n = 7 := Nat.find_spec h
  refine ⟨t, ht, by norm_num [SmallOdd], ?_⟩
  intro j hj hs
  have hn7 : shortcutStep^[j] n ≠ 7 := Nat.find_min h hj
  have hl : LowSupport (shortcutStep^[j] n) := by
    dsimp [SmallOdd] at hs
    dsimp [LowSupport]
    omega
  have hmem := iterate_mem_of_closed (@lowSupport_closed) hl (t-j)
  rw [iterate_after (Nat.le_of_lt hj), ht] at hmem
  exact low_ne_seven hmem rfl

theorem firstSmallOdd_unique {R n y z : ℕ}
    (hy : FirstSmallOdd R n y) (hz : FirstSmallOdd R n z) : y = z := by
  obtain ⟨j, hj, hys, hym⟩ := hy
  obtain ⟨k, hk, hzs, hzm⟩ := hz
  have heq : j = k := by
    rcases lt_trichotomy j k with h | h | h
    · exact False.elim (hzm j h (hj ▸ hys))
    · exact h
    · exact False.elim (hym k h (hk ▸ hzs))
  simpa [heq, hk] using hj.symm

#print axioms firstSmallOdd_of_reaches_eightyfive
#print axioms firstSmallOdd_of_reaches_seven
#print axioms firstSmallOdd_unique

end CollatzConjecture.BasinPhaseAudit
