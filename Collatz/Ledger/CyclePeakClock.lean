import Collatz.Ledger.CycleNativeEpisodeStreak

namespace CollatzConjecture

open Function

/-- The final halving run starts at the peak of the native episode. -/
theorem NativeShortcutEpisode.peak_eq_two_pow_mul_exit {m l x : ℕ}
    (he : NativeShortcutEpisode m l x) :
    shortcutStep^[m] x = 2 ^ l * shortcutStep^[m + l] x := by
  symm
  rw [Nat.add_comm m l, iterate_add_apply]
  apply shortcutIterate_mul_of_allEven
  intro j hj
  have h := he.2 j hj
  rwa [Nat.add_comm m j, iterate_add_apply] at h

/-- The adjacent integers at the peak contain the two different clock powers. -/
theorem NativeShortcutEpisode.peak_clock_divisibility {m l x : ℕ}
    (he : NativeShortcutEpisode m l x) :
    2 ^ l ∣ shortcutStep^[m] x ∧ 3 ^ m ∣ shortcutStep^[m] x + 1 := by
  obtain ⟨u, _, hx, _⟩ := shifted_odd_run_even_bridge he.1 he.2
  have h := shortcutIterate_add_one_of_allOdd he.1
  rw [hx] at h
  have hmul : 2 ^ m * (shortcutStep^[m] x + 1) = 2 ^ m * (3 ^ m * u) := by
    rw [h]
    ring
  exact ⟨⟨_, he.peak_eq_two_pow_mul_exit⟩, ⟨u, Nat.eq_of_mul_eq_mul_left (by positivity) hmul⟩⟩

/-- The ternary condition on the exit needs only the halving clock as a coefficient. -/
theorem NativeShortcutEpisode.exit_ternary_clock_dvd {m l x : ℕ}
    (he : NativeShortcutEpisode m l x) :
    3 ^ m ∣ 2 ^ l * shortcutStep^[m + l] x + 1 := by
  rw [← he.peak_eq_two_pow_mul_exit]
  exact he.peak_clock_divisibility.2

/-- The dyadic condition on the entrance needs only the odd clock as a coefficient. -/
theorem NativeShortcutEpisode.entry_dyadic_clock_dvd {m l x : ℕ}
    (he : NativeShortcutEpisode m l x) :
    (2 : ℤ) ^ (m + l) ∣ (3 : ℤ)^m * ((x : ℤ) + 1) - (2 : ℤ)^m := by
  refine ⟨(shortcutStep^[m + l] x : ℤ), ?_⟩
  linear_combination - he.affine

theorem NativeShortcutEpisode.peak_log_eq {m l x : ℕ}
    (he : NativeShortcutEpisode m l x) :
    Real.log ((shortcutStep^[m] x : ℝ) + 1) =
      Real.log ((x : ℝ) + 1) + (m : ℝ) * (Real.log 3 - Real.log 2) := by
  have hn := shortcutIterate_add_one_of_allOdd he.1
  have hr : (2 : ℝ)^m * ((shortcutStep^[m] x : ℝ) + 1) =
      (3 : ℝ)^m * ((x : ℝ) + 1) := by exact_mod_cast hn
  have hl := congrArg Real.log hr
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
  linarith

/-- A prime-power estimate at the peak becomes a bound on the entire shortcut clock. -/
theorem NativeShortcutEpisode.clock_log_le_of_peak_budget {m l x : ℕ} {ε R : ℝ}
    (he : NativeShortcutEpisode m l x)
    (hb : (m : ℝ) * Real.log 3 + (l : ℝ) * Real.log 2 ≤
      (1 + ε) * Real.log ((shortcutStep^[m] x : ℝ) + 1) + R) :
    ((m + l : ℕ) : ℝ) * Real.log 2 ≤
      (1 + ε) * Real.log ((x : ℝ) + 1) +
        ε * (m : ℝ) * (Real.log 3 - Real.log 2) + R := by
  rw [he.peak_log_eq] at hb
  push_cast
  linarith only [hb]

/-- Sum the peak budgets over any finite sequence of actual native episodes.
An external bound on the prime powers is passed explicitly. -/
theorem nativeShortcutEpisode_sum_clock_le_of_peak_budgets
    (n : ℕ) (x m l : ℕ → ℕ) (R : ℕ → ℝ) (ε : ℝ)
    (he : ∀ i < n, NativeShortcutEpisode (m i) (l i) (x i))
    (hb : ∀ i < n, (m i : ℝ) * Real.log 3 + (l i : ℝ) * Real.log 2 ≤
      (1 + ε) * Real.log ((shortcutStep^[m i] (x i) : ℝ) + 1) + R i) :
    (∑ i ∈ Finset.range n, ((m i + l i : ℕ) : ℝ)) * Real.log 2 ≤
      (1 + ε) * (∑ i ∈ Finset.range n, Real.log ((x i : ℝ) + 1)) +
      ε * (∑ i ∈ Finset.range n, (m i : ℝ)) * (Real.log 3 - Real.log 2) +
      ∑ i ∈ Finset.range n, R i := by
  have h := Finset.sum_le_sum (s := Finset.range n)
    (fun i hi => (he i (Finset.mem_range.mp hi)).clock_log_le_of_peak_budget
      (hb i (Finset.mem_range.mp hi)))
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at h
  exact h

#print axioms NativeShortcutEpisode.peak_eq_two_pow_mul_exit
#print axioms NativeShortcutEpisode.peak_clock_divisibility
#print axioms NativeShortcutEpisode.exit_ternary_clock_dvd
#print axioms NativeShortcutEpisode.entry_dyadic_clock_dvd
#print axioms NativeShortcutEpisode.peak_log_eq
#print axioms NativeShortcutEpisode.clock_log_le_of_peak_budget
#print axioms nativeShortcutEpisode_sum_clock_le_of_peak_budgets

end CollatzConjecture
