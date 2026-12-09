import Collatz.Ledger.ShortcutFirstHitProfile

/-!
# Logarithmic correction at an exact-lag collision

Pushing two actual shortcut paths to a common target cancels their equal
coefficient drifts. Their correction difference is then exactly the log of
their initial height ratio. An upper bound on one outgoing correction
places a lower bound on the difference of the incoming corrections.
-/

namespace CollatzConjecture

open Function

/-- At a common endpoint, equal coefficient drift leaves an exact
logarithmic comparison of the two accumulated corrections. -/
theorem shortcut_log_ratio_eq_prefixCorrection_sub_of_common_target {u v h g : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hmeet : shortcutStep^[h] u = shortcutStep^[g] v)
    (hdrift : shortcutParityDrift h u = shortcutParityDrift g v) :
    Real.log ((v : ℝ) / (u : ℝ)) = shortcutPrefixCorrection h u - shortcutPrefixCorrection g v := by
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have h₁ := log_shortcutIterate_eq_parityDrift_add_correction hu h
  have h₂ := log_shortcutIterate_eq_parityDrift_add_correction hv g
  change Real.log (shortcutStep^[h] u : ℝ) =
    Real.log (u : ℝ) + shortcutParityDrift h u + shortcutPrefixCorrection h u at h₁
  change Real.log (shortcutStep^[g] v : ℝ) =
    Real.log (v : ℝ) + shortcutParityDrift g v + shortcutPrefixCorrection g v at h₂
  rw [hmeet, hdrift] at h₁
  rw [Real.log_div hvR.ne' huR.ne']
  linarith only [h₁, h₂]

/-- Equal shortcut clocks and odd-input counts cancel the coefficient drift. -/
theorem shortcut_log_ratio_eq_prefixCorrection_sub_of_equal_lag {u v h : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hmeet : shortcutStep^[h] u = shortcutStep^[h] v)
    (hcount : shortcutOddCount h u = shortcutOddCount h v) :
    Real.log ((v : ℝ) / (u : ℝ)) = shortcutPrefixCorrection h u - shortcutPrefixCorrection h v := by
  apply shortcut_log_ratio_eq_prefixCorrection_sub_of_common_target hu hv hmeet
  simp only [shortcutParityDrift, shortcutSlope_eq_three_pow, hcount]

/-- Bounding the outgoing correction on the first arm leaves an exact lower
bound on the difference between the two incoming corrections. -/
theorem shortcut_incoming_correction_gap_of_equal_lag {u v h p q : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hmeet : shortcutStep^[h] u = shortcutStep^[h] v)
    (hcount : shortcutOddCount h u = shortcutOddCount h v) (hp : p ≤ h) (hq : q ≤ h)
    {C : ℝ} (hout : shortcutPrefixCorrection (h - p) (shortcutStep^[p] u) ≤ C) :
    Real.log ((v : ℝ) / (u : ℝ)) - C ≤ shortcutPrefixCorrection p u - shortcutPrefixCorrection q v := by
  have hsplit (n k : ℕ) (hk : k ≤ h) :
      shortcutPrefixCorrection h n = shortcutPrefixCorrection k n +
        shortcutPrefixCorrection (h - k) (shortcutStep^[k] n) := by
    calc
      _ = shortcutPrefixCorrection (k + (h - k)) n := by rw [show k + (h - k) = h by omega]
      _ = _ := shortcutPrefixCorrection_add k (h - k) n
  have hnonneg : 0 ≤ shortcutPrefixCorrection (h - q) (shortcutStep^[q] v) := by
    exact Finset.sum_nonneg (fun _ _ => shortcutLogCorrection_nonneg _)
  have heq := shortcut_log_ratio_eq_prefixCorrection_sub_of_equal_lag hu hv hmeet hcount
  rw [hsplit u p hp, hsplit v q hq] at heq
  linarith only [heq, hout, hnonneg]

/-- If two paths reach a common target at the same clock, any other shared
state is synchronized on an unbounded orbit. -/
theorem shortcut_clock_eq_of_shared_state_before_equal_lag_target {u v h i j : ℕ}
    (hu : HasUnboundedOrbit u) (hmeet : shortcutStep^[h] u = shortcutStep^[h] v)
    (hshare : shortcutStep^[i] u = shortcutStep^[j] v) : i = j := by
  have h := (shortcutWitnessLags_eq hu hshare.symm hmeet.symm).1
  omega

/-- The odd counts at a shared state also agree if they agree at one
synchronized target. -/
theorem shortcut_oddCount_eq_of_shared_state_of_equal_lag {u v h i j : ℕ}
    (hu : HasUnboundedOrbit u) (hmeet : shortcutStep^[h] u = shortcutStep^[h] v)
    (hcount : shortcutOddCount h u = shortcutOddCount h v)
    (hshare : shortcutStep^[i] u = shortcutStep^[j] v) :
    shortcutOddCount i u = shortcutOddCount j v := by
  have h := (shortcutWitnessLags_eq hu hshare.symm hmeet.symm).2
  omega

/-- Before the first synchronized contact, the two actual prefixes are
disjoint even when the compared clocks are allowed to differ. -/
theorem shortcut_prefixes_disjoint_before_equal_lag_contact {u v t : ℕ}
    (hu : HasUnboundedOrbit u) (hcontact : shortcutStep^[t] u = shortcutStep^[t] v)
    (hfirst : ∀ i < t, shortcutStep^[i] u ≠ shortcutStep^[i] v) :
    ∀ i < t, ∀ j < t, shortcutStep^[i] u ≠ shortcutStep^[j] v := by
  intro i hi j _ hshare
  have hclock := shortcut_clock_eq_of_shared_state_before_equal_lag_target hu hcontact hshare
  subst j
  exact hfirst i hi hshare

end CollatzConjecture
