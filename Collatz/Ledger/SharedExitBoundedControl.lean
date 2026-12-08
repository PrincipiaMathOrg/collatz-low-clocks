import Collatz.Ledger.ExitSharedMass
import Collatz.Ledger.FiniteTargetGainWitness
import Collatz.Ledger.MazurPredecessorDensity

namespace CollatzConjecture

open Function

private theorem ordinary_from_full_odd_count {k x : ℕ} (h : shortcutOddCount k x = k) :
    AllOddShortcutPrefix k x := by
  induction k generalizing x with
  | zero => intro j hj; omega
  | succ k ih =>
      have hne : ¬ Even x := by
        intro he
        have hc := shortcutOddCount_le k (shortcutStep x)
        rw [shortcutOddCount, ite_eq_left he] at h
        omega
      have ht : shortcutOddCount k (shortcutStep x) = k := by
        rw [shortcutOddCount, ite_eq_right hne] at h
        omega
      intro j hj
      cases j with
      | zero => simpa only [iterate_zero, id_eq] using hne
      | succ j =>
          rw [iterate_succ_apply]
          exact ih ht j (by omega)

private theorem ordinary_two_eq_shortcut_of_odd {x : ℕ} (hx : ¬ Even x) :
    collatzStep^[2] x = shortcutStep x := by
  have hm := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hx)
  have hev : Even (3 * x + 1) := by rw [Nat.even_iff]; omega
  change collatzStep (collatzStep x) = shortcutStep x
  rw [show collatzStep x = 3 * x + 1 by rw [collatzStep, ite_eq_right hx],
    collatzStep, ite_eq_left hev, shortcutStep, ite_eq_right hx]

private theorem shortcut_strictly_above_during_odd_prefix {k x : ℕ}
    (h : AllOddShortcutPrefix k x) {i : ℕ} (hi : i ≤ k) :
    x ≤ shortcutStep^[i] x ∧ (0 < i → x < shortcutStep^[i] x) := by
  induction i with
  | zero => simp
  | succ i ih =>
      have he := h i (by omega)
      have hpar := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he)
      have hinc : shortcutStep^[i] x < shortcutStep (shortcutStep^[i] x) := by
        rw [shortcutStep, ite_eq_right he]
        omega
      rw [iterate_succ_apply']
      exact ⟨((ih (by omega)).1.trans_lt hinc).le, fun _ => (ih (by omega)).1.trans_lt hinc⟩

private theorem ordinary_even_clock_of_odd_prefix {k x : ℕ}
    (h : AllOddShortcutPrefix k x) {i : ℕ} (hi : i ≤ k) :
    collatzStep^[2 * i] x = shortcutStep^[i] x := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [show 2 * (i + 1) = 2 + 2 * i by omega, iterate_add_apply, ih (by omega),
        ordinary_two_eq_shortcut_of_odd (h i (by omega)), iterate_succ_apply']

/-- A known terminating orbit can pass an arbitrarily long prescribed finite
exit test at an arbitrarily large own-height cutoff. -/
theorem exists_reachesOne_exitCandidate_self (R H : ℕ) :
    ∃ x ≥ R, 0 < x ∧ ¬ 3 ∣ x ∧ ReachesOne x ∧ ExitCandidate x H x := by
  let k := R + H + 3
  obtain ⟨_, _, _, hterm, _, x, _, hunit, hhit, hcount⟩ :=
    shortcut_explicit_terminating_target_with_allOdd_incoming k
  have hodd := ordinary_from_full_odd_count hcount
  have hxdiv : 2 ^ k ∣ x + 1 := by
    have hc : Nat.Coprime ((2 : ℕ) ^ k) ((3 : ℕ) ^ k) :=
      ((by decide : Nat.Coprime 2 3).pow_left k).pow_right k
    apply hc.dvd_of_dvd_mul_left
    rw [← shortcutIterate_add_one_of_allOdd hodd]
    exact dvd_mul_right _ _
  have hlarge : 2 ^ k ≤ x + 1 := Nat.le_of_dvd (by omega) hxdiv
  have hsmall : k < 2 ^ k := Nat.lt_two_pow_self
  have hkR : R < k := by dsimp only [k]; omega
  have hkH : max 3 H ≤ k := by dsimp only [k]; omega
  have hxpos : 0 < x := by omega
  refine ⟨x, by omega, hxpos, hunit, ?_, exitCandidate_of_finite_escape hxpos le_rfl ?_⟩
  · have hfinal := hterm
    rw [← hhit, ← iterate_add_apply] at hfinal
    obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate (3 ^ (k + 1) + 1 + k) x
    exact ⟨j, hj.trans hfinal⟩
  · intro j hj
    let i := (j + 1) / 2
    have hi : i ≤ k := by dsimp only [i]; omega
    have habove := shortcut_strictly_above_during_odd_prefix hodd hi
    by_cases hpar : (j + 1) % 2 = 0
    · have hji : j + 1 = 2 * i := by dsimp only [i]; omega
      rw [hji, ordinary_even_clock_of_odd_prefix hodd hi]
      exact habove.2 (by omega)
    · have hji : j + 1 = 1 + 2 * i := by dsimp only [i]; omega
      have hi' : i < k := by omega
      rw [hji, iterate_add_apply, ordinary_even_clock_of_odd_prefix hodd hi,
        iterate_one, collatzStep, ite_eq_right (hodd i hi')]
      omega

/-- For an arbitrarily high fixed height cutoff, the limiting shared-exit
probability can be positive because of a candidate known to reach one. -/
theorem exists_terminating_positive_sharedExit (R H : ℕ) :
    ∃ X ≥ R, ReachesOne X ∧ ExitCandidate X H X ∧
      ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, δ ≤ sharedExitFraction X H N := by
  obtain ⟨X, hXR, hX, hu, hone, hc⟩ := exists_reachesOne_exitCandidate_self R H
  obtain ⟨δ, hδ, N₀, hmass⟩ := positiveUnitPredecessorMass_fromMazur X hX hu
  refine ⟨X, hXR, hone, hc, δ ^ 2, by positivity, N₀, fun N hN => ?_⟩
  have hsq : δ ^ 2 ≤ predecessorFraction X N ^ 2 := by
    simpa only [pow_two] using mul_self_le_mul_self hδ.le (hmass N hN)
  exact hsq.trans (predecessorFraction_sq_le_sharedExitFraction hc N)

#print axioms exists_reachesOne_exitCandidate_self
#print axioms exists_terminating_positive_sharedExit

end CollatzConjecture
