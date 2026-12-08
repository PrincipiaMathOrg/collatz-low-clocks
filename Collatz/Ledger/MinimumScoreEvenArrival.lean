import Collatz.Ledger.MinimumScoreDownstream

/-! # Bounds for arbitrary and even arrivals at a least-score orbit -/

namespace CollatzConjecture

open Function

private theorem shortcutIterate_pos_for_arrival {u : ℕ} (hu : 0 < u) (s : ℕ) :
    0 < shortcutStep^[s] u := by
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate s u
  exact hi ▸ iterate_collatzStep_pos hu i

private theorem shortcutIterate_preserves_unit_for_arrival {u : ℕ} (hu : ¬ 3 ∣ u) (s : ℕ) :
    ¬ 3 ∣ shortcutStep^[s] u := by
  induction s with
  | zero => exact hu
  | succ s ih =>
    rw [iterate_succ_apply']
    let v := shortcutStep^[s] u
    change ¬ 3 ∣ v at ih
    change ¬ 3 ∣ shortcutStep v
    rw [Nat.dvd_iff_mod_eq_zero] at ih ⊢
    by_cases he : Even v
    · rw [shortcutStep, ite_eq_left he]
      rw [Nat.even_iff] at he
      omega
    · rw [shortcutStep, ite_eq_right he]
      rw [Nat.even_iff] at he
      omega

private theorem scaled_gain_le_three_halves_of_unit_bound {z A B : ℕ} (hbase : A ≤ B)
    (hunit_bound : ∀ u t, 0 < u → ¬ 3 ∣ u → shortcutStep^[t] u = z →
      A * 3 ^ shortcutOddCount t u ≤ B * 2 ^ t)
    {u t : ℕ} (hu : 0 < u) (hhit : shortcutStep^[t] u = z) :
    2 * (A * 3 ^ shortcutOddCount t u) ≤ 3 * (B * 2 ^ t) := by
  induction t generalizing u with
  | zero =>
    simp [shortcutOddCount]
    omega
  | succ t ih =>
    rw [iterate_succ_apply] at hhit
    have hv : 0 < shortcutStep u := by simpa using shortcutIterate_pos_for_arrival hu 1
    rw [shortcutOddCount, pow_succ (2 : ℕ), ← mul_assoc B (2 ^ t) 2]
    by_cases he : Even u
    · rw [ite_eq_left he, add_zero]
      have h := ih hv hhit
      omega
    · rw [ite_eq_right he, pow_succ (3 : ℕ), ← mul_assoc A (3 ^ shortcutOddCount t (shortcutStep u)) 3]
      have hvunit : ¬ 3 ∣ shortcutStep u := by
        rw [shortcutStep, ite_eq_right he, Nat.dvd_iff_mod_eq_zero]
        rw [Nat.even_iff] at he
        omega
      have h := hunit_bound _ _ hv hvunit hhit
      omega

/-- A positive arrival has gain at most three halves of the maximizing
gain even when its initial state is divisible by three. -/
theorem shortcut_downstream_gain_le_three_halves_of_minimizing_limitScore {y u j t : ℕ}
    (hy : 0 < y) (hyunit : ¬ 3 ∣ y) (hyu : HasUnboundedOrbit y)
    (hmin : ∀ v, 0 < v → ¬ 3 ∣ v → HasUnboundedOrbit v → shortcutLimitScore y ≤ shortcutLimitScore v)
    (hu : 0 < u) (hhit : shortcutStep^[t] u = shortcutStep^[j] y) :
    2 * (2 ^ j * 3 ^ shortcutOddCount t u) ≤ 3 * (2 ^ t * 3 ^ shortcutOddCount j y) := by
  let z := shortcutStep^[j] y
  have hunit_bound (v s : ℕ) (hv : 0 < v) (hvunit : ¬ 3 ∣ v)
      (h : shortcutStep^[s] v = z) : 2 ^ j * 3 ^ shortcutOddCount s v ≤ 3 ^ shortcutOddCount j y * 2 ^ s := by
    rw [mul_comm (3 ^ shortcutOddCount j y) (2 ^ s)]
    exact shortcut_downstream_gain_le_of_minimizing_limitScore hy hyu hmin hv hvunit h
  have hbase : 2 ^ j ≤ 3 ^ shortcutOddCount j y := by
    simpa [shortcutOddCount] using hunit_bound z 0 (shortcutIterate_pos_for_arrival hy j)
      (shortcutIterate_preserves_unit_for_arrival hyunit j) (by simp)
  have h := scaled_gain_le_three_halves_of_unit_bound hbase hunit_bound hu hhit
  simpa only [mul_comm (3 ^ shortcutOddCount j y) (2 ^ t)] using h

/-- Each initial even step supplies a further factor of one half, including
for arrivals that start outside the units at three. -/
theorem shortcut_downstream_gain_le_of_even_prefix_of_minimizing_limitScore {y u j q s : ℕ}
    (hy : 0 < y) (hyunit : ¬ 3 ∣ y) (hyu : HasUnboundedOrbit y)
    (hmin : ∀ v, 0 < v → ¬ 3 ∣ v → HasUnboundedOrbit v → shortcutLimitScore y ≤ shortcutLimitScore v)
    (hu : 0 < u) (hprefix : shortcutOddCount q u = 0)
    (hhit : shortcutStep^[q + s] u = shortcutStep^[j] y) :
    2 ^ (q + 1) * (2 ^ j * 3 ^ shortcutOddCount (q + s) u) ≤
      3 * (2 ^ (q + s) * 3 ^ shortcutOddCount j y) := by
  have htail : shortcutStep^[s] (shortcutStep^[q] u) = shortcutStep^[j] y := by
    rw [← iterate_add_apply, Nat.add_comm s q]
    exact hhit
  have h := shortcut_downstream_gain_le_three_halves_of_minimizing_limitScore hy hyunit hyu hmin
    (shortcutIterate_pos_for_arrival hu q) htail
  have hscaled := Nat.mul_le_mul_left (2 ^ q) h
  rw [shortcutOddCount_add, hprefix, zero_add, pow_succ (2 : ℕ), pow_add (2 : ℕ)]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hscaled

/-- Every positive even arrival with positive clock has at most three
quarters of the maximizing gain. -/
theorem shortcut_even_downstream_gain_le_three_quarters_of_minimizing_limitScore {y u j t : ℕ}
    (hy : 0 < y) (hyunit : ¬ 3 ∣ y) (hyu : HasUnboundedOrbit y)
    (hmin : ∀ v, 0 < v → ¬ 3 ∣ v → HasUnboundedOrbit v → shortcutLimitScore y ≤ shortcutLimitScore v)
    (hu : 0 < u) (he : Even u) (ht : 0 < t)
    (hhit : shortcutStep^[t] u = shortcutStep^[j] y) :
    4 * (2 ^ j * 3 ^ shortcutOddCount t u) ≤ 3 * (2 ^ t * 3 ^ shortcutOddCount j y) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have hpre : shortcutOddCount 1 u = 0 := by simp [shortcutOddCount, he]
  have hhit' : shortcutStep^[1 + s] u = shortcutStep^[j] y := by simpa only [Nat.add_comm 1 s] using hhit
  have h := shortcut_downstream_gain_le_of_even_prefix_of_minimizing_limitScore hy hyunit hyu hmin hu hpre hhit'
  simpa only [Nat.add_comm 1 s, show (2 : ℕ) ^ (1 + 1) = 4 by decide] using h

/-- At the same positive clock an even arrival necessarily has strictly
fewer odd inputs, so it cannot give a counted merger with the minimizer. -/
theorem shortcut_even_oddCount_lt_at_same_clock_of_minimizing_limitScore {y u t : ℕ}
    (hy : 0 < y) (hyunit : ¬ 3 ∣ y) (hyu : HasUnboundedOrbit y)
    (hmin : ∀ v, 0 < v → ¬ 3 ∣ v → HasUnboundedOrbit v → shortcutLimitScore y ≤ shortcutLimitScore v)
    (hu : 0 < u) (he : Even u) (ht : 0 < t)
    (hhit : shortcutStep^[t] u = shortcutStep^[t] y) : shortcutOddCount t u < shortcutOddCount t y := by
  have hg := shortcut_even_downstream_gain_le_three_quarters_of_minimizing_limitScore hy hyunit hyu hmin hu he ht hhit
  have hpos : 0 < (2 : ℕ) ^ t * 3 ^ shortcutOddCount t y := by positivity
  by_contra! hcount
  have hle : 2 ^ t * 3 ^ shortcutOddCount t y ≤ 2 ^ t * 3 ^ shortcutOddCount t u :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hcount)
  omega

end CollatzConjecture
