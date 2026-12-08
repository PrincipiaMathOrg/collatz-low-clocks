import Collatz.Community.Ledger.R2DyadicReconstruction

namespace CollatzConjecture.LeastShifted.R2

noncomputable section

def clockTheta : ℝ := Real.log (9 / 8) / Real.log (3 / 2)

theorem clockTheta_pos : 0 < clockTheta := by
  unfold clockTheta
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem clockTheta_scale : (3 / 2 : ℝ) ^ clockTheta = 9 / 8 := by
  apply (Real.mul_log_eq_log_iff (by norm_num : (0 : ℝ) < 3 / 2)
    (by norm_num : (0 : ℝ) < 9 / 8)).mp
  unfold clockTheta
  exact div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)).ne'

theorem clockTheta_lt_third : clockTheta < 1 / 3 := by
  have hlog : Real.log ((9 / 8 : ℝ) ^ (3 : ℕ)) < Real.log (3 / 2) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow] at hlog
  unfold clockTheta
  apply (div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2))).mpr
  norm_num at hlog ⊢
  linarith

theorem ordinary_even_shortcut {x : ℕ} (he : Even x) : collatzStep x = shortcutStep x := by
  simp [collatzStep, shortcutStep, he]

theorem ordinary_odd_shortcut {x : ℕ} (ho : ¬Even x) :
    collatzStep x = 2 * shortcutStep x ∧ collatzStep^[2] x = shortcutStep x := by
  have hm : x % 2 ≠ 0 := fun h => ho (Nat.even_iff.mpr h)
  have hfirst : collatzStep x = 2 * shortcutStep x := by
    simp only [collatzStep, shortcutStep, ite_eq_right ho]
    omega
  refine ⟨hfirst, ?_⟩
  change collatzStep (collatzStep x) = shortcutStep x
  rw [hfirst]
  have he : Even (2 * shortcutStep x) := ⟨shortcutStep x, by omega⟩
  simp only [collatzStep, ite_eq_left he]
  omega

theorem ordinary_above_of_shortcut_all {R x : ℕ}
    (hall : ∀ k, R < shortcutStep^[k] x) : ∀ t, R < collatzStep^[t] x := by
  have H : ∀ t x, (∀ k, R < shortcutStep^[k] x) → R < collatzStep^[t] x := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro x hall
      by_cases ht : t = 0
      · subst t
        simpa using hall 0
      have hshift : ∀ k, R < shortcutStep^[k] (shortcutStep x) := by
        intro k
        simpa only [Function.iterate_succ_apply] using hall (k + 1)
      by_cases he : Even x
      · have hs := ordinary_even_shortcut he
        have hclock : t = (t - 1) + 1 := by omega
        rw [hclock, Function.iterate_succ_apply, hs]
        exact ih (t - 1) (by omega) (shortcutStep x) hshift
      · obtain ⟨hf, hs⟩ := ordinary_odd_shortcut he
        by_cases ht1 : t = 1
        · subst t
          change R < collatzStep x
          rw [hf]
          have hh : R < shortcutStep x := by simpa using hall 1
          omega
        · have hclock : t = (t - 2) + 2 := by omega
          rw [hclock, Function.iterate_add_apply, hs]
          exact ih (t - 2) (by omega) (shortcutStep x) hshift
  exact fun t => H t x hall

theorem ordinary_escape_of_shortcut {R x : ℕ}
    (hfuture : ∀ k, 0 < k → R < shortcutStep^[k] x) :
    ∀ t, 0 < t → R < collatzStep^[t] x := by
  have hshift : ∀ k, R < shortcutStep^[k] (shortcutStep x) := by
    intro k
    simpa only [Function.iterate_succ_apply] using hfuture (k + 1) (by omega)
  intro t ht
  by_cases he : Even x
  · have hs := ordinary_even_shortcut he
    have hclock : t = (t - 1) + 1 := by omega
    rw [hclock, Function.iterate_succ_apply, hs]
    exact ordinary_above_of_shortcut_all hshift (t - 1)
  · obtain ⟨hf, hs⟩ := ordinary_odd_shortcut he
    by_cases ht1 : t = 1
    · subst t
      change R < collatzStep x
      rw [hf]
      have hh : R < shortcutStep x := by simpa using hfuture 1 (by decide)
      omega
    · have hclock : t = (t - 2) + 2 := by omega
      rw [hclock, Function.iterate_add_apply, hs]
      exact ordinary_above_of_shortcut_all hshift (t - 2)

/-- Canonical phase constant; the conclusion uses the official ordinary map. -/
theorem canonical_tests_ordinary_last_departures
    (M : ℕ) (u : ℕ → ℝ) (d p : ℕ → ℕ) (hM : 6 ≤ M)
    (ha : ∀ m, Allowed clockTheta (u m) (d m) (p m))
    (hu : ∀ m, u (m + 1) = Int.fract (u m + (1 - 2 * clockTheta)))
    (ht : ∀ m, ModularTest (d m) (p m) ⌊dyadicHeight M m (u m)⌋₊) :
    ∀ m, ⌊dyadicHeight M m (u m)⌋₊ - 1 ≤ 2 ^ (M + m) ∧
      ∀ k, 0 < k → 2 ^ (M + m) <
        collatzStep^[k] (⌊dyadicHeight M m (u m)⌋₊ - 1) := by
  have h := dyadic_tests_last_departures clockTheta M u d p hM clockTheta_pos
    clockTheta_lt_third clockTheta_scale ha hu ht
  intro m
  exact ⟨(h m).1, ordinary_escape_of_shortcut (h m).2⟩

theorem canonical_tests_unbounded_ordinary_orbit
    (M : ℕ) (u : ℕ → ℝ) (d p : ℕ → ℕ)
    (ha : ∀ m, Allowed clockTheta (u m) (d m) (p m))
    (hu : ∀ m, u (m + 1) = Int.fract (u m + (1 - 2 * clockTheta)))
    (ht : ∀ m, ModularTest (d m) (p m) ⌊dyadicHeight M m (u m)⌋₊) :
    0 < ⌊dyadicHeight M 0 (u 0)⌋₊ - 1 ∧
      ∀ B, ∃ k, B < collatzStep^[k] (⌊dyadicHeight M 0 (u 0)⌋₊ - 1) :=
  (ModularClock.ofDyadicTests clockTheta M u d p clockTheta_pos clockTheta_lt_third
    clockTheta_scale ha hu ht).ordinary_unbounded

#print axioms clockTheta_scale
#print axioms clockTheta_lt_third
#print axioms ordinary_escape_of_shortcut
#print axioms canonical_tests_ordinary_last_departures
#print axioms canonical_tests_unbounded_ordinary_orbit

end

end CollatzConjecture.LeastShifted.R2
