import Collatz.Ledger.ShortcutStationarySurvival
import Collatz.Ledger.LastExit
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Summable ancestor weights at late shortcut exits -/

namespace CollatzConjecture

open Filter Function
open scoped Topology

/-- Two starts belong to the same shortcut component when they have a common iterate. -/
def shortcutSharesFuture (u a : ℕ) : Prop :=
  ∃ i j : ℕ, shortcutStep^[i] u = shortcutStep^[j] a

/-- The signed sum of the source weights that eventually reach `y`. -/
noncomputable def shortcutAncestorWeight (w : ℕ → ℝ) (y : ℕ) : ℝ := by
  classical
  exact ∑' u : ℕ, if ∃ i : ℕ, shortcutStep^[i] u = y then w u else 0

/-- The signed sum of the sources in the shortcut component of `a`. -/
noncomputable def shortcutComponentWeight (w : ℕ → ℝ) (a : ℕ) : ℝ := by
  classical
  exact ∑' u : ℕ, if shortcutSharesFuture u a then w u else 0

theorem shortcutSharesFuture_iff_eventually_reaches (u a : ℕ) :
    shortcutSharesFuture u a ↔ ∀ᶠ j : ℕ in atTop, ∃ i : ℕ,
      shortcutStep^[i] u = shortcutStep^[j] a := by
  constructor
  · rintro ⟨i, j, hij⟩
    filter_upwards [eventually_ge_atTop j] with t ht
    refine ⟨t - j + i, ?_⟩
    rw [iterate_add_apply, hij, ← iterate_add_apply, Nat.sub_add_cancel ht]
  · intro h
    obtain ⟨j, i, hij⟩ := h.exists
    exact ⟨i, j, hij⟩

/-- Summable signed weights of the ancestors along an orbit converge to the
total weight of its entire component. -/
theorem tendsto_shortcutAncestorWeight_along_orbit {w : ℕ → ℝ}
    (hw : Summable (fun u => ‖w u‖)) (a : ℕ) :
    Tendsto (fun j : ℕ => shortcutAncestorWeight w (shortcutStep^[j] a)) atTop
      (𝓝 (shortcutComponentWeight w a)) := by
  classical
  unfold shortcutAncestorWeight shortcutComponentWeight
  apply tendsto_tsum_of_dominated_convergence hw
  · intro u
    by_cases h : shortcutSharesFuture u a
    · rw [ite_eq_left h]
      have he := (shortcutSharesFuture_iff_eventually_reaches u a).mp h
      apply tendsto_const_nhds.congr'
      exact he.mono fun _ hj => (ite_eq_left hj).symm
    · rw [ite_eq_right h]
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun j => (ite_eq_right (fun ⟨i, hi⟩ => h ⟨i, j, hi⟩)).symm
  · exact Eventually.of_forall fun _ u => by
      split_ifs <;> simp

/-- Each sufficiently large cutoff has a true last exit whose ancestor weight
is arbitrarily close to the full signed component weight from below. -/
theorem exists_shortcutTrueExit_with_ancestorWeight_gt {w : ℕ → ℝ}
    (hw : Summable (fun u => ‖w u‖)) {a : ℕ}
    (hu : ∀ B, ∃ j, B < shortcutStep^[j] a) {c : ℝ}
    (hc : c < shortcutComponentWeight w a) :
    ∃ R₀ : ℕ, ∀ R ≥ R₀, ∃ y : ℕ, y ≤ R ∧
      (∀ t : ℕ, R < shortcutStep^[t + 1] y) ∧ c < shortcutAncestorWeight w y := by
  have hEventually : ∀ᶠ j : ℕ in atTop, c < shortcutAncestorWeight w (shortcutStep^[j] a) :=
    (tendsto_shortcutAncestorWeight_along_orbit hw a).eventually (Ioi_mem_nhds hc)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hEventually
  refine ⟨max a (shortcutStep^[j₀] a), ?_⟩
  intro R hR
  obtain ⟨j, hj, hlast⟩ := exists_last_visit_of_unbounded ((le_max_left _ _).trans hR) hu
  have hlate : j₀ ≤ j := by
    by_contra! h
    exact (not_lt_of_ge ((le_max_right _ _).trans hR)) (hlast _ h)
  refine ⟨shortcutStep^[j] a, hj, ?_, hj₀ j hlate⟩
  intro t
  rw [← iterate_add_apply]
  exact hlast _ (by omega)

#print axioms shortcutSharesFuture_iff_eventually_reaches
#print axioms tendsto_shortcutAncestorWeight_along_orbit
#print axioms exists_shortcutTrueExit_with_ancestorWeight_gt

end CollatzConjecture
