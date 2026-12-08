import Collatz.Community.Ledger.LeastShiftedSeeds

/-!
# Phase-compatible smallest-clock words and their least shifted seeds

The phase schedule, one-even-input location, and final two odd inputs are
encoded explicitly. Statements about a minimum retain its defining least
property. Exhaustive numerical lower bounds remain explicit hypotheses.
-/

namespace CollatzConjecture.LeastShifted.R2

def Allowed (θ u : ℝ) (d p : ℕ) : Prop :=
  0 ≤ u ∧ u < 1 ∧
    ((u < θ ∧ d = 4 ∧ (p = 2 ∨ p = 3)) ∨
     (θ ≤ u ∧ u < 2 * θ ∧ d = 4 ∧ p = 3) ∨
     (2 * θ ≤ u ∧ d = 5 ∧ (p = 3 ∨ p = 4)))

theorem Allowed.shape {θ u : ℝ} {d p : ℕ} (h : Allowed θ u d p) :
    (d = 4 ∨ d = 5) ∧ p < d := by
  rcases h.2.2 with h | h | h
  · rcases h with ⟨hu, rfl, hp⟩
    rcases hp with rfl | rfl <;> omega
  · rcases h with ⟨hl, hu, rfl, rfl⟩
    omega
  · rcases h with ⟨hl, rfl, hp⟩
    rcases hp with rfl | rfl <;> omega

theorem clockBlock_of_one_even {d p x : ℕ} (hd : d = 4 ∨ d = 5) (hp : p < d)
    (heven : ∀ j < d, Even (shortcutStep^[j] x) ↔ j = p) : ClockBlock d x := by
  refine ⟨hd, ?_⟩
  rcases hd with rfl | rfl
  · have h0 := heven 0 (by decide)
    have h1 := heven 1 (by decide)
    have h2 := heven 2 (by decide)
    have h3 := heven 3 (by decide)
    interval_cases p <;>
      simp_all [shortcutOddCount, Function.iterate_succ_apply', Nat.even_iff, Nat.odd_iff]
  · have h0 := heven 0 (by decide)
    have h1 := heven 1 (by decide)
    have h2 := heven 2 (by decide)
    have h3 := heven 3 (by decide)
    have h4 := heven 4 (by decide)
    interval_cases p <;>
      simp_all [shortcutOddCount, Function.iterate_succ_apply', Nat.even_iff, Nat.odd_iff]

inductive PhasePrefix (θ : ℝ) : ℕ → ℝ → ℕ → ℕ → ℝ → ℕ → Prop
  | nil (u : ℝ) (x : ℕ) : PhasePrefix θ 0 u x 0 u x
  | cons {H d p x t y : ℕ} {u v : ℝ} :
      Allowed θ u d p →
      (∀ j < d, Even (shortcutStep^[j] x) ↔ j = p) →
      (¬Even (shortcutStep^[d] x) ∧ ¬Even (shortcutStep^[d + 1] x)) →
      PhasePrefix θ H (Int.fract (u + (1 - 2 * θ))) (shortcutStep^[d] x) t v y →
        PhasePrefix θ (H + 1) u x (d + t) v y

theorem PhasePrefix.toBlockPrefix {θ u v : ℝ} {H x t y : ℕ}
    (h : PhasePrefix θ H u x t v y) : BlockPrefix H x t y := by
  induction h with
  | nil => exact BlockPrefix.nil _
  | cons ha he ho ht ih =>
    exact BlockPrefix.cons (clockBlock_of_one_even ha.shape.1 ha.shape.2 he) ih

theorem PhasePrefix.truncate {θ u v : ℝ} {H x t y : ℕ}
    (h : PhasePrefix θ H u x t v y) (K : ℕ) (hK : K ≤ H) :
    ∃ t' v' y', PhasePrefix θ K u x t' v' y' := by
  induction h generalizing K with
  | nil u x =>
    have : K = 0 := by omega
    subst K
    exact ⟨0, u, x, PhasePrefix.nil u x⟩
  | @cons H d p x t y u v ha he ho ht ih =>
    cases K with
    | zero => exact ⟨0, u, x, PhasePrefix.nil u x⟩
    | succ K =>
      obtain ⟨t', v', y', hp⟩ := ih K (by omega)
      exact ⟨d + t', v', y', PhasePrefix.cons ha he ho hp⟩

/-- Shifted seed z means ordinary state z-1; no real-height cutoff is imposed. -/
def Feasible (θ : ℝ) (H z : ℕ) : Prop :=
  0 < z ∧ ∃ u : ℝ, 0 ≤ u ∧ u < 1 ∧ ∃ t v y, PhasePrefix θ H u (z - 1) t v y

theorem feasible_prefix {θ : ℝ} {K H z : ℕ}
    (hKH : K ≤ H) (h : Feasible θ H z) : Feasible θ K z := by
  obtain ⟨hz, u, hu0, hu1, t, v, y, hp⟩ := h
  obtain ⟨t', v', y', hp'⟩ := hp.truncate K hKH
  exact ⟨hz, u, hu0, hu1, t', v', y', hp'⟩

theorem feasible_certified {θ : ℝ} {H z : ℕ} (h : Feasible θ H z) :
    ∃ t y, BlockPrefix H (z - 1) t y := by
  obtain ⟨hz, u, hu0, hu1, t, v, y, hp⟩ := h
  exact ⟨t, y, hp.toBlockPrefix⟩

def IsMinimum (θ : ℝ) (H R : ℕ) : Prop :=
  Feasible θ H R ∧ ∀ z, Feasible θ H z → R ≤ z

theorem exists_minimum_of_feasible {θ : ℝ} {H : ℕ}
    (hne : ∃ z, Feasible θ H z) : ∃ R, IsMinimum θ H R := by
  classical
  exact ⟨Nat.find hne, Nat.find_spec hne, fun z hz => Nat.find_min' hne hz⟩

theorem minima_monotone {θ : ℝ} (R : ℕ → ℕ) (hR : ∀ H, IsMinimum θ H (R H)) :
    Monotone R := by
  intro K H hKH
  exact (hR K).2 (R H) (feasible_prefix hKH (hR H).1)

theorem rank_exclusion {θ : ℝ} {H R M : ℕ} (hR : IsMinimum θ H R)
    (hlarge : 2 ^ M < R) : ∀ z ≤ 2 ^ M, ¬ Feasible θ H z := by
  intro z hz hf
  have := hR.2 z hf
  omega

def familyOfMinima (θ : ℝ) (R : ℕ → ℕ) (hR : ∀ H, IsMinimum θ H (R H)) : SeedFamily where
  feasible := Feasible θ
  positive := fun h => h.1
  nonempty := fun H => ⟨R H, (hR H).1⟩
  prefix_closed := fun hKH h => feasible_prefix hKH h

theorem family_least_eq {θ : ℝ} (R : ℕ → ℕ) (hR : ∀ H, IsMinimum θ H (R H)) (H : ℕ) :
    (familyOfMinima θ R hR).least H = R H := by
  apply Nat.le_antisymm
  · exact (familyOfMinima θ R hR).least_le (hR H).1
  · exact (hR H).2 _ ((familyOfMinima θ R hR).least_spec H)

theorem bounded_minima_gives_unbounded_ordinary_orbit {θ : ℝ}
    (R : ℕ → ℕ) (hR : ∀ H, IsMinimum θ H (R H))
    (hbounded : ∃ B, ∀ H, R H ≤ B) :
    ∃ z, 0 < z - 1 ∧ ∀ B, ∃ m, B < collatzStep^[m] (z - 1) := by
  let F := familyOfMinima θ R hR
  have hcert : ∀ H z, F.feasible H z → ∃ t y, BlockPrefix H (z - 1) t y := by
    intro H z hz
    exact feasible_certified hz
  obtain ⟨B, hB⟩ := hbounded
  apply ordinary_unbounded_of_bounded_least F hcert
  refine ⟨B, ?_⟩
  intro H
  change (familyOfMinima θ R hR).least H ≤ B
  rw [family_least_eq R hR]
  exact hB H

/-- This stronger finite-prefix exclusion covers any genuine infinite clock tail. -/
theorem unbounded_minima_excludes_all_depths {θ : ℝ}
    (R : ℕ → ℕ) (hR : ∀ H, IsMinimum θ H (R H))
    (hunbounded : ∀ B, ∃ H, B < R H) :
    ¬ ∃ z, ∀ H, Feasible θ H z := by
  rintro ⟨z, hz⟩
  obtain ⟨H, hH⟩ := hunbounded z
  have := (hR H).2 z (hz H)
  omega

/-- The exhaustive enumeration lower bound is explicitly required. -/
theorem depth56_rank_exclusion {θ : ℝ} {R : ℕ} (hR : IsMinimum θ 56 R)
    (hcert : 39169591149745646878991045340875699733413568995943558679703664 ≤ R) :
    ∀ M ≤ 204, ∀ z ≤ 2 ^ M, ¬ Feasible θ 56 z := by
  intro M hM z hz hf
  have hp : 2 ^ M ≤ (2 : ℕ) ^ 204 := Nat.pow_le_pow_right (by decide) hM
  have hn := reported_depth56_number_gt_two_pow_204
  have hmin := hR.2 z hf
  omega

#print axioms Allowed.shape
#print axioms clockBlock_of_one_even
#print axioms PhasePrefix.toBlockPrefix
#print axioms PhasePrefix.truncate
#print axioms feasible_prefix
#print axioms exists_minimum_of_feasible
#print axioms minima_monotone
#print axioms rank_exclusion
#print axioms family_least_eq
#print axioms bounded_minima_gives_unbounded_ordinary_orbit
#print axioms unbounded_minima_excludes_all_depths
#print axioms depth56_rank_exclusion

end CollatzConjecture.LeastShifted.R2
