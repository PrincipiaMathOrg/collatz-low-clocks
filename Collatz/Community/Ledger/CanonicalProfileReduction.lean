import Collatz.Community.Ledger.CanonicalPruningProof

/-! The actual stationary survival is the greatest bounded stationary profile.
Consequently the nonnegative canonical outward-flux criterion needs only this
one profile. The cofinal flux estimate itself is not proved here. -/

noncomputable section

namespace CollatzConjecture.CanonicalProfileReduction

open Filter Finset Function
open Routes.CanonicalPruningFlux

/-- All admissibility data for the canonical profile are already theorems. -/
theorem canonical_profile : Profile shortcutStationarySurvival :=
  ⟨shortcutStationarySurvival_bounds, shortcutStationarySurvival_step⟩

/-- Exact finite-prefix propagation for every bounded stationary profile. -/
theorem profile_prefix {p : ℕ → ℝ} (hp : Profile p) (t n : ℕ) :
    p n = shortcutSurvival t n * p (shortcutStep^[t] n) := by
  induction t generalizing n with
  | zero => simp [shortcutSurvival, shortcutPrefixCorrection]
  | succ t ih =>
    calc
      _ = shortcutSurvival 1 n * p (shortcutStep n) := hp.2 n
      _ = _ := by
        rw [shortcutSurvival_succ_start t n, iterate_succ_apply,
          ih (shortcutStep n), mul_assoc]

/-- No stationary profile can exceed the actual survival of any finite prefix. -/
theorem profile_le_prefix {p : ℕ → ℝ} (hp : Profile p) (t n : ℕ) :
    p n ≤ shortcutSurvival t n := by
  rw [profile_prefix hp t n]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hp.1 _).2
    (show 0 ≤ shortcutSurvival t n from (Real.exp_pos _).le)

/-- The canonical infimum dominates every admissible profile, at every label. -/
theorem profile_le_canonical {p : ℕ → ℝ} (hp : Profile p) (n : ℕ) :
    p n ≤ shortcutStationarySurvival n := by
  unfold shortcutStationarySurvival
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨t, rfl⟩
  exact profile_le_prefix hp t n

/-- This is an actual greatest profile, rather than a supplied extremizer. -/
theorem canonical_isGreatest :
    IsGreatest {p : ℕ → ℝ | Profile p} shortcutStationarySurvival := by
  exact ⟨canonical_profile, fun _ hp => profile_le_canonical hp⟩

/-- Every finite nonnegative observation is maximized by canonical survival. -/
theorem weighted_sum_le_canonical {p : ℕ → ℝ} (hp : Profile p)
    (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ s, 0 ≤ w n) :
    (∑ n ∈ s, p n * w n) ≤ ∑ n ∈ s, shortcutStationarySurvival n * w n := by
  exact sum_le_sum (fun n hn =>
    mul_le_mul_of_nonneg_right (profile_le_canonical hp n) (hw n hn))

/-- Outward flux comparison uses the nonnegative potential, with no orbit input. -/
theorem outwardFlux_le_canonical {p φ : ℕ → ℝ} (hp : Profile p)
    (hφ : ∀ n, 0 ≤ φ n) (R : ℕ) :
    shortcutDualOutwardFlux p φ R ≤
      shortcutDualOutwardFlux shortcutStationarySurvival φ R := by
  exact weighted_sum_le_canonical hp _ φ (fun n _ => hφ n)

/-- The same comparison holds for incoming flux separately. It asserts no
monotonicity of the signed difference of outward and inward flux. -/
theorem inwardFlux_le_canonical {p φ : ℕ → ℝ} (hp : Profile p)
    (hφ : ∀ n, 0 ≤ φ n) (R : ℕ) :
    shortcutDualInwardFlux p φ R ≤
      shortcutDualInwardFlux shortcutStationarySurvival φ R := by
  exact weighted_sum_le_canonical hp _ φ (fun n _ => hφ n)

/-- The canonical low-source potentials satisfy the needed sign automatically. -/
theorem lowSourceFlux_le_canonical {p : ℕ → ℝ} (hp : Profile p) (b : ℕ) :
    lowSourceFlux p b ≤ lowSourceFlux shortcutStationarySurvival b := by
  exact outwardFlux_le_canonical hp (CanonicalPruning.potential_nonnegative _) _

/-- At each cutoff the canonical flux is the attained maximum over all profiles. -/
theorem canonical_flux_isGreatest (b : ℕ) :
    IsGreatest {x : ℝ | ∃ p : ℕ → ℝ, Profile p ∧ x = lowSourceFlux p b}
      (lowSourceFlux shortcutStationarySurvival b) := by
  refine ⟨⟨shortcutStationarySurvival, canonical_profile, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact lowSourceFlux_le_canonical hp b

/-- A single actual profile replaces the universal profile hypothesis. -/
def CanonicalCofinalLowSourceFlux : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ᶠ b : ℕ in atTop, lowSourceFlux shortcutStationarySurvival b ≤ ε

theorem cofinal_flux_iff_canonical :
    CofinalLowSourceFlux ↔ CanonicalCofinalLowSourceFlux := by
  constructor
  · intro h
    exact h shortcutStationarySurvival canonical_profile
  · intro h p hp ε hε
    exact (h ε hε).mono (fun b hb => (lowSourceFlux_le_canonical hp b).trans hb)

/-- Uniformity over profiles even at the same successful cutoffs is automatic. -/
theorem canonical_cofinal_iff_uniform :
    CanonicalCofinalLowSourceFlux ↔
      ∀ ε : ℝ, 0 < ε → ∃ᶠ b : ℕ in atTop,
        ∀ p : ℕ → ℝ, Profile p → lowSourceFlux p b ≤ ε := by
  constructor
  · intro h ε hε
    exact (h ε hε).mono (fun b hb p hp => (lowSourceFlux_le_canonical hp b).trans hb)
  · intro h ε hε
    exact (h ε hε).mono (fun _ hb => hb shortcutStationarySurvival canonical_profile)

/-- Central divergence criterion with exactly one explicit, already constructed
profile. The cofinal estimate remains the mathematical open input. -/
theorem noDivergentOrbit_iff_canonical_flux :
    NoDivergentOrbit ↔ CanonicalCofinalLowSourceFlux :=
  CanonicalPruning.central_criterion.trans cofinal_flux_iff_canonical

/-- Vanishing of just the greatest profile already excludes all divergence. -/
theorem noDivergentOrbit_iff_canonical_vanish :
    NoDivergentOrbit ↔ ∀ n, 0 < n → shortcutStationarySurvival n = 0 := by
  constructor
  · intro h
    exact noDivergentOrbit_iff_stationaryProfiles_vanish.mp h
      shortcutStationarySurvival canonical_profile.1 canonical_profile.2
  · intro h
    apply noDivergentOrbit_iff_stationaryProfiles_vanish.mpr
    intro p hbound hstep n hn
    apply le_antisymm
    · exact (profile_le_canonical ⟨hbound, hstep⟩ n).trans_eq (h n hn)
    · exact (hbound n).1

structure Package : Prop where
  greatest : IsGreatest {p : ℕ → ℝ | Profile p} shortcutStationarySurvival
  domination : ∀ p : ℕ → ℝ, Profile p → ∀ b : ℕ,
    lowSourceFlux p b ≤ lowSourceFlux shortcutStationarySurvival b
  cofinal_reduction : CofinalLowSourceFlux ↔ CanonicalCofinalLowSourceFlux
  central_reduction : NoDivergentOrbit ↔ CanonicalCofinalLowSourceFlux

theorem canonical_profile_reduction : Package :=
  ⟨canonical_isGreatest, fun _ hp => lowSourceFlux_le_canonical hp,
    cofinal_flux_iff_canonical, noDivergentOrbit_iff_canonical_flux⟩

#print axioms canonical_profile
#print axioms profile_prefix
#print axioms profile_le_prefix
#print axioms profile_le_canonical
#print axioms canonical_isGreatest
#print axioms weighted_sum_le_canonical
#print axioms outwardFlux_le_canonical
#print axioms inwardFlux_le_canonical
#print axioms lowSourceFlux_le_canonical
#print axioms canonical_flux_isGreatest
#print axioms cofinal_flux_iff_canonical
#print axioms canonical_cofinal_iff_uniform
#print axioms noDivergentOrbit_iff_canonical_flux
#print axioms noDivergentOrbit_iff_canonical_vanish
#print axioms canonical_profile_reduction

end CollatzConjecture.CanonicalProfileReduction
