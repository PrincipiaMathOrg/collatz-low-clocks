import Collatz.Ledger.MazurPredecessorDensity

/-!
# Late exceedance contains every divergent basin

`LateExceed K t n`: some step `i ≥ t n` of the Collatz orbit of `n` exceeds `K * n`.
Every start whose orbit is unbounded is a late exceeder, for every `K` and every time
threshold `t`. With the landed predecessor-density theorem, one unbounded orbit forces
the late-exceedance set to have positive lower density. Contrapositive: if that set has
lower density zero (along any subsequence), there is no divergent orbit.

This is the Lean half (iii) ⇒ (i) of Corollary C in note n-fee940505f. The other half
(noDivergentOrbit ⇒ log-density zero) rests on Tao's Prop. 1.11 and is paper only.
-/

namespace CollatzConjecture
namespace LateExceedDivergence

open Function

/-- Some step at or after time `t n` exceeds `K * n`. -/
def LateExceed (K : ℕ) (t : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ i, t n ≤ i ∧ K * n < collatzStep^[i] n

/-- An unbounded orbit exceeds every bound after every finite time. -/
theorem exceeds_after {x : ℕ} (hdiv : ∀ B, ∃ i, B < collatzStep^[i] x) (J B : ℕ) :
    ∃ i, J ≤ i ∧ B < collatzStep^[i] x := by
  classical
  let m := (Finset.range J).sup (fun k => collatzStep^[k] x)
  obtain ⟨i, hi⟩ := hdiv (max B m)
  have hJ : J ≤ i := by
    by_contra hlt
    push Not at hlt
    have hle : collatzStep^[i] x ≤ m :=
      Finset.le_sup (f := fun k => collatzStep^[k] x) (Finset.mem_range.mpr hlt)
    exact absurd hi (not_lt.mpr (le_trans hle (le_max_right _ _)))
  exact ⟨i, hJ, lt_of_le_of_lt (le_max_left _ _) hi⟩

/-- Every later state of an unbounded orbit has an unbounded orbit. -/
theorem unbounded_iterate {x : ℕ} (hdiv : ∀ B, ∃ i, B < collatzStep^[i] x) (J : ℕ) :
    ∀ B, ∃ i, B < collatzStep^[i] (collatzStep^[J] x) := by
  intro B
  obtain ⟨i, hJ, hi⟩ := exceeds_after hdiv J B
  refine ⟨i - J, ?_⟩
  rw [← iterate_add_apply, Nat.sub_add_cancel hJ]
  exact hi

/-- A predecessor of a state with unbounded orbit has unbounded orbit. -/
theorem unbounded_of_reaches {a n : ℕ} (h : reachesTarget a n)
    (ha : ∀ B, ∃ i, B < collatzStep^[i] a) : ∀ B, ∃ i, B < collatzStep^[i] n := by
  obtain ⟨j, hj⟩ := h
  intro B
  obtain ⟨i, hi⟩ := ha B
  exact ⟨i + j, by rw [iterate_add_apply, hj]; exact hi⟩

/-- Every start with unbounded orbit is a late exceeder, for all `K` and `t`. -/
theorem lateExceed_of_unbounded (K : ℕ) (t : ℕ → ℕ) {n : ℕ}
    (hn : ∀ B, ∃ i, B < collatzStep^[i] n) : LateExceed K t n := by
  obtain ⟨i, hi, hB⟩ := exceeds_after hn (t n) (K * n)
  exact ⟨i, hi, hB⟩

/-- One unbounded positive orbit gives the late-exceedance set positive lower density. -/
theorem lateExceed_positive_lower_density (K : ℕ) (t : ℕ → ℕ) {x : ℕ} (hx : 0 < x)
    (hdiv : ∀ B, ∃ i, B < collatzStep^[i] x) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      δ ≤ positiveStartsFraction (LateExceed K t) N := by
  obtain ⟨δ, hδ, J, N₀, h⟩ :=
    late_predecessorFraction_uniform_lower_bound positiveUnitPredecessorMass_fromMazur hx
  refine ⟨δ, hδ, N₀, fun N hN => (h J le_rfl N hN).trans ?_⟩
  apply positiveStartsFraction_mono
  intro n hn
  exact lateExceed_of_unbounded K t (unbounded_of_reaches hn (unbounded_iterate hdiv J))

/-- Contrapositive: if the late-exceedance fraction drops below every `δ > 0`
infinitely often, every positive orbit is bounded. -/
theorem bounded_of_lateExceed_frequently_small (K : ℕ) (t : ℕ → ℕ)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      positiveStartsFraction (LateExceed K t) N < δ) :
    ∀ x : ℕ, 0 < x → ∃ B, ∀ i, collatzStep^[i] x ≤ B := by
  intro x hx
  by_contra hcon
  push Not at hcon
  obtain ⟨δ, hδ, N₀, h⟩ := lateExceed_positive_lower_density K t hx hcon
  obtain ⟨N, hN, hlt⟩ := hsmall δ hδ N₀
  exact absurd (h N hN) (not_le.mpr hlt)

#print axioms lateExceed_positive_lower_density
#print axioms bounded_of_lateExceed_frequently_small

end LateExceedDivergence
end CollatzConjecture
