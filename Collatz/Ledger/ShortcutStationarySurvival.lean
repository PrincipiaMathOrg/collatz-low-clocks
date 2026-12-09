import Collatz.Ledger.ShortcutPoweredSurvival
import Collatz.Ledger.ShortcutEndpointStabilization
import Collatz.Ledger.ShortcutSurvivalConvexContrast

/-! # A nonzero stationary survival profile from an escaping orbit -/

namespace CollatzConjecture

open Filter Finset Function Set

/-- The infimum of the finite-prefix survival weights at a start. -/
noncomputable def shortcutStationarySurvival (n : ℕ) : ℝ :=
  sInf (Set.range (fun t : ℕ => shortcutSurvival t n))

private theorem shortcutSurvival_le_one_for_stationary (t n : ℕ) : shortcutSurvival t n ≤ 1 := by
  have hnonneg : 0 ≤ shortcutPrefixCorrection t n :=
    sum_nonneg (fun _ _ => shortcutLogCorrection_nonneg _)
  rw [shortcutSurvival, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (neg_nonpos.mpr hnonneg)

private theorem shortcutSurvival_bddBelow_for_stationary (n : ℕ) :
    BddBelow (Set.range (fun t : ℕ => shortcutSurvival t n)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (Real.exp_pos _).le

private theorem shortcutStationarySurvival_le_prefix (n t : ℕ) :
    shortcutStationarySurvival n ≤ shortcutSurvival t n :=
  csInf_le (shortcutSurvival_bddBelow_for_stationary n) (Set.mem_range_self t)

private theorem le_shortcutStationarySurvival_of_le_prefix (n : ℕ) {a : ℝ}
    (h : ∀ t, a ≤ shortcutSurvival t n) : a ≤ shortcutStationarySurvival n := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨t, rfl⟩
  exact h t

/-- The stationary survival profile takes values in `[0,1]`. -/
theorem shortcutStationarySurvival_bounds (n : ℕ) :
    0 ≤ shortcutStationarySurvival n ∧ shortcutStationarySurvival n ≤ 1 := by
  exact ⟨le_shortcutStationarySurvival_of_le_prefix n (fun _ => (Real.exp_pos _).le),
    (shortcutStationarySurvival_le_prefix n 0).trans (shortcutSurvival_le_one_for_stationary 0 n)⟩

/-- Taking the infimum of finite survivals preserves the exact one-step
stationary equation. The omitted time-zero value is one. -/
theorem shortcutStationarySurvival_step (n : ℕ) :
    shortcutStationarySurvival n = shortcutSurvival 1 n * shortcutStationarySurvival (shortcutStep n) := by
  have hpos : 0 < shortcutSurvival 1 n := Real.exp_pos _
  apply le_antisymm
  · have hquot : shortcutStationarySurvival n / shortcutSurvival 1 n ≤
        shortcutStationarySurvival (shortcutStep n) := by
      apply le_shortcutStationarySurvival_of_le_prefix
      intro t
      apply (div_le_iff₀ hpos).2
      rw [mul_comm, ← shortcutSurvival_succ_start]
      exact shortcutStationarySurvival_le_prefix n (t + 1)
    simpa only [mul_comm] using (div_le_iff₀ hpos).1 hquot
  · apply le_shortcutStationarySurvival_of_le_prefix
    intro t
    cases t with
    | zero =>
      have h := mul_le_mul_of_nonneg_left (shortcutStationarySurvival_bounds (shortcutStep n)).2 hpos.le
      rw [mul_one] at h
      exact h.trans (by simpa [shortcutSurvival, shortcutPrefixCorrection] using
        shortcutSurvival_le_one_for_stationary 1 n)
    | succ t =>
      rw [shortcutSurvival_succ_start t n]
      exact mul_le_mul_of_nonneg_left (shortcutStationarySurvival_le_prefix (shortcutStep n) t) hpos.le

/-- The uniform escaping-prefix floor passes to the stationary profile. -/
theorem shortcutStationarySurvival_uniform_floor_of_unbounded :
    ∃ c : ℝ, 0 < c ∧ ∀ n, 0 < n → HasUnboundedOrbit n → c ≤ shortcutStationarySurvival n := by
  obtain ⟨c, hc, hfloor⟩ := shortcutSurvival_uniform_floor_of_unbounded
  exact ⟨c, hc, fun n hn hu => le_shortcutStationarySurvival_of_le_prefix n (fun t => hfloor t n hn hu)⟩

/-- Any positive escaping start gives a bounded nonnegative stationary
survival profile which is positive at that start. -/
theorem exists_shortcutStationaryProfile_of_unbounded {n : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n) :
    ∃ p : ℕ → ℝ, (∀ m, 0 ≤ p m ∧ p m ≤ 1) ∧
      (∀ m, p m = shortcutSurvival 1 m * p (shortcutStep m)) ∧ 0 < p n := by
  obtain ⟨c, hc, hfloor⟩ := shortcutStationarySurvival_uniform_floor_of_unbounded
  exact ⟨shortcutStationarySurvival, shortcutStationarySurvival_bounds, shortcutStationarySurvival_step,
    hc.trans_le (hfloor n hn hu)⟩

/-- A bounded nonnegative stationary profile vanishes on every bounded
positive orbit, including any orbit that reaches a nontrivial cycle. -/
theorem shortcutStationaryProfile_eq_zero_of_bounded {p : ℕ → ℝ} {n : ℕ}
    (hbound : ∀ m, 0 ≤ p m ∧ p m ≤ 1)
    (hstep : ∀ m, p m = shortcutSurvival 1 m * p (shortcutStep m))
    (hn : 0 < n) (hb : HasBoundedOrbit n) : p n = 0 := by
  by_contra hne
  have hpos : 0 < p n := lt_of_le_of_ne (hbound n).1 (Ne.symm hne)
  have hprefix (t m : ℕ) : p m = shortcutSurvival t m * p (shortcutStep^[t] m) := by
    induction t generalizing m with
    | zero => simp [shortcutSurvival, shortcutPrefixCorrection]
    | succ t ih =>
      calc
        _ = shortcutSurvival 1 m * p (shortcutStep m) := hstep m
        _ = _ := by
          rw [shortcutSurvival_succ_start t m, iterate_succ_apply, ih (shortcutStep m), mul_assoc]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have he := (tendsto_atTop.1 (tendsto_shortcutEndpointScore_atTop_of_bounded hn hb))
    ((n : ℝ) / p n + 1)
  obtain ⟨t, ht⟩ := he.exists
  have hs : (n : ℝ) / p n < shortcutEndpointScore t n := by linarith
  have hupper : p n ≤ shortcutSurvival t n := by
    rw [hprefix t n]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hbound (shortcutStep^[t] n)).2
      (show 0 ≤ shortcutSurvival t n from (Real.exp_pos _).le)
  have hrel := div_le_div_of_nonneg_right hupper hnR.le
  rw [shortcutSurvival_div_eq_endpointScore_inv t hn, ← one_div] at hrel
  have hstrict := one_div_lt_one_div_of_lt (div_pos hnR hpos) hs
  rw [one_div_div] at hstrict
  exact (not_lt_of_ge hrel) hstrict

/-- Divergence exclusion is equivalent to the absence of a nonzero bounded
nonnegative stationary survival profile on positive integers. -/
theorem noDivergentOrbit_iff_stationaryProfiles_vanish :
    NoDivergentOrbit ↔ ∀ p : ℕ → ℝ, (∀ m, 0 ≤ p m ∧ p m ≤ 1) →
      (∀ m, p m = shortcutSurvival 1 m * p (shortcutStep m)) →
      ∀ n, 0 < n → p n = 0 := by
  constructor
  · intro h p hbound hstep n hn
    exact shortcutStationaryProfile_eq_zero_of_bounded hbound hstep hn (h n hn)
  · intro h n hn
    change HasBoundedOrbit n
    by_contra hb
    have hu := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2 hb
    obtain ⟨p, hbound, hstep, hpos⟩ := exists_shortcutStationaryProfile_of_unbounded hn hu
    exact hpos.ne' (h p hbound hstep n hn)

#print axioms shortcutStationarySurvival_bounds
#print axioms shortcutStationarySurvival_step
#print axioms shortcutStationarySurvival_uniform_floor_of_unbounded
#print axioms exists_shortcutStationaryProfile_of_unbounded
#print axioms shortcutStationaryProfile_eq_zero_of_bounded
#print axioms noDivergentOrbit_iff_stationaryProfiles_vanish

end CollatzConjecture
