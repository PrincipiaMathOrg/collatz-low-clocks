import Collatz.Ledger.LastExit
import Collatz.Ledger.MazurPredecessorDensity
import Collatz.Community.Ledger.SmallExitWeightEquivalence

/-!
# The liminf predecessor weight on the Last Exit route

`predWeight a` is the lower asymptotic density of the starts whose orbit visits `a`:
`liminf_N predecessorFraction a N`.

* `predWeight_le_step`, `predWeight_le_iterate`: the weight does not decrease along an orbit
  (from `predecessorFraction_le_iterate`).
* `predWeight_tail_pos`: on every positive orbit one `δ > 0` bounds the weight from below
  at all late states (from `late_predecessorFraction_uniform_lower_bound` and Mazur's
  `positiveUnitPredecessorMass_fromMazur`).
* `noDivergentOrbit_of_small_predWeight`: if, along cutoffs `X → ∞`, every exit candidate
  `ExitCandidate X (H X) z` has `predWeight z < ε`, then there is no divergent orbit
  (through `noDivergentOrbit_of_smallExitWeights`).
* `noDivergentOrbit_of_exitFractions_frequently_small`: the common weakening of this and of
  the landed `noDivergentOrbit_of_smallExitPredecessorFractions`, in which each exit
  candidate may use its own source cutoff (`frequently_small_of_uniform`,
  `frequently_small_of_small_predWeight`).

The abstract `SmallExitWeight.Statement` is equivalent to `NoDivergentOrbit` already with
`w = 0` (`SmallExitWeight.statement_iff_noDivergentOrbit`). Fixing `w = predWeight` turns the
remaining input into a concrete estimate on predecessor densities of exit candidates. This
file proves that reduction only; the estimate itself is open, and nothing here bears on
`noNontrivialCycle`.
-/

namespace CollatzConjecture
namespace PredWeightLiminf

open Filter

/-- Lower density of the starts in `[1, N]` whose orbit visits `a`. -/
noncomputable def predWeight (a : ℕ) : ℝ :=
  liminf (fun N => predecessorFraction a N) atTop

theorem pf_nonneg (a N : ℕ) : 0 ≤ predecessorFraction a N := by
  unfold predecessorFraction positiveStartsFraction
  positivity

theorem pf_le_one (a N : ℕ) : predecessorFraction a N ≤ 1 := by
  classical
  by_cases hN : N = 0
  · simp [hN, predecessorFraction, positiveStartsFraction]
  have hpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  unfold predecessorFraction positiveStartsFraction
  apply (div_le_iff₀ hpos).2
  rw [one_mul]
  exact_mod_cast (Finset.card_filter_le (Finset.range N) _).trans_eq (Finset.card_range N)

theorem isBoundedUnder_ge (a : ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (fun N => predecessorFraction a N) :=
  isBoundedUnder_of ⟨0, fun N => pf_nonneg a N⟩

theorem isCoboundedUnder_ge (a : ℕ) :
    IsCoboundedUnder (· ≥ ·) atTop (fun N => predecessorFraction a N) :=
  isCoboundedUnder_ge_of_le atTop (fun N => pf_le_one a N)

theorem predWeight_nonneg (a : ℕ) : 0 ≤ predWeight a :=
  le_liminf_of_le (isCoboundedUnder_ge a)
    (Eventually.of_forall fun N => pf_nonneg a N)

theorem predWeight_le_one (a : ℕ) : predWeight a ≤ 1 :=
  liminf_le_of_le (isBoundedUnder_ge a) fun b hb => by
    obtain ⟨N, hN⟩ := hb.exists
    exact hN.trans (pf_le_one a N)

/-- An eventual lower bound on the predecessor fractions bounds the weight. -/
theorem le_predWeight_of_eventually {a : ℕ} {δ : ℝ} {N₀ : ℕ}
    (h : ∀ N ≥ N₀, δ ≤ predecessorFraction a N) : δ ≤ predWeight a :=
  le_liminf_of_le (isCoboundedUnder_ge a) (eventually_atTop.2 ⟨N₀, h⟩)

/-- The weight does not decrease along an orbit. -/
theorem predWeight_le_iterate (a i : ℕ) : predWeight a ≤ predWeight (collatzStep^[i] a) :=
  liminf_le_liminf (Eventually.of_forall fun N => predecessorFraction_le_iterate a i N)
    (isBoundedUnder_ge a) (isCoboundedUnder_ge _)

theorem predWeight_le_step (a : ℕ) : predWeight a ≤ predWeight (collatzStep a) :=
  predWeight_le_iterate a 1

/-- Under a positive predecessor mass at units, every positive orbit has one `δ > 0`
below the weight of all its late states. -/
theorem predWeight_tail_pos_of_mass (hpred : PositiveUnitPredecessorMass) {x : ℕ}
    (hx : 0 < x) : ∃ δ : ℝ, 0 < δ ∧ ∃ J : ℕ, ∀ i ≥ J, δ ≤ predWeight (collatzStep^[i] x) := by
  obtain ⟨δ, hδ, J, N₀, h⟩ := late_predecessorFraction_uniform_lower_bound hpred hx
  exact ⟨δ, hδ, J, fun i hi => le_predWeight_of_eventually (h i hi)⟩

/-- Mazur's positive predecessor density makes the weight uniformly positive along the tail
of every positive orbit, bounded or not. -/
theorem predWeight_tail_pos {x : ℕ} (hx : 0 < x) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ J : ℕ, ∀ i ≥ J, δ ≤ predWeight (collatzStep^[i] x) :=
  predWeight_tail_pos_of_mass positiveUnitPredecessorMass_fromMazur hx

/-- In particular the positivity hypothesis of `noDivergentOrbit_of_smallExitWeights`. -/
theorem predWeight_positive_on_unbounded (n : ℕ) (hn : 0 < n)
    (_hu : ∀ B, ∃ m, B < collatzStep^[m] n) : ∃ i, 0 < predWeight (collatzStep^[i] n) := by
  obtain ⟨δ, hδ, J, h⟩ := predWeight_tail_pos hn
  exact ⟨J, hδ.trans_le (h J le_rfl)⟩

/-- **Glue.** If, for some horizon function `H`, the exit candidates at arbitrarily large
cutoffs all have small liminf predecessor density, there is no divergent orbit. -/
theorem noDivergentOrbit_of_small_predWeight (H : ℕ → ℕ)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ R : ℕ,
      ∃ X, R ≤ X ∧ ∀ z, ExitCandidate X (H X) z → predWeight z < ε) : NoDivergentOrbit :=
  noDivergentOrbit_of_smallExitWeights predWeight H predWeight_le_step
    predWeight_positive_on_unbounded hsmall

/-- The same input, packaged as the route's `SmallExitWeight.Statement` with `w = predWeight`. -/
theorem statement_of_small_predWeight (H : ℕ → ℕ)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ R : ℕ,
      ∃ X, R ≤ X ∧ ∀ z, ExitCandidate X (H X) z → predWeight z < ε) :
    SmallExitWeight.Statement :=
  ⟨predWeight, H, predWeight_le_step, predWeight_positive_on_unbounded, hsmall⟩

/-! ### Comparison with the uniform-cutoff form

`noDivergentOrbit_of_smallExitPredecessorFractions` (LastExit) asks for one source cutoff `N`
shared by all exit candidates at `X`; the `predWeight` form lets every candidate use its own
cutoffs. Both imply the per-candidate form below, which therefore weakens each of them. -/

/-- A weight below `δ` is witnessed at arbitrarily large source cutoffs. -/
theorem exists_lt_of_predWeight_lt {z : ℕ} {δ : ℝ} (h : predWeight z < δ) (N₀ : ℕ) :
    ∃ N ≥ N₀, predecessorFraction z N < δ := by
  by_contra! hge
  exact (not_lt_of_ge (le_predWeight_of_eventually hge)) h

/-- Conversely, fractions below `δ` at arbitrarily large cutoffs give weight at most `δ`. -/
theorem predWeight_le_of_frequently {z : ℕ} {δ : ℝ}
    (h : ∀ N₀, ∃ N ≥ N₀, predecessorFraction z N < δ) : predWeight z ≤ δ :=
  liminf_le_of_frequently_le
    (frequently_atTop.2 fun N₀ => by
      obtain ⟨N, hN, hlt⟩ := h N₀
      exact ⟨N, hN, hlt.le⟩)
    (isBoundedUnder_ge z)

/-- Per-candidate source cutoffs suffice: no divergent orbit if at arbitrarily large `X` every
exit candidate has a small predecessor fraction at some cutoff beyond any given `N₀`. -/
theorem noDivergentOrbit_of_exitFractions_frequently_small (H : ℕ → ℕ)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∀ R N₀ : ℕ, ∃ X ≥ R, ∀ z, ExitCandidate X (H X) z →
      ∃ N ≥ N₀, predecessorFraction z N < δ) : NoDivergentOrbit := by
  intro a ha
  by_contra! hUnbounded
  obtain ⟨δ, hδ, R, N₀, hexit⟩ :=
    exists_highPredecessorMass_lastExit positiveUnitPredecessorMass_fromMazur ha hUnbounded
  obtain ⟨X, hX, hlow⟩ := hsmall δ hδ R N₀
  obtain ⟨z, hExit, hz⟩ := hexit X hX
  obtain ⟨N, hN, hlt⟩ := hlow z (hExit (H X))
  exact (not_lt_of_ge (hz N hN)) hlt

/-- The uniform-cutoff hypothesis of `noDivergentOrbit_of_smallExitPredecessorFractions`
implies the per-candidate one. -/
theorem frequently_small_of_uniform (H : ℕ → ℕ)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∀ R N₀ : ℕ, ∃ X ≥ R, ∃ N ≥ N₀,
      ∀ z, ExitCandidate X (H X) z → predecessorFraction z N < δ) :
    ∀ δ : ℝ, 0 < δ → ∀ R N₀ : ℕ, ∃ X ≥ R, ∀ z, ExitCandidate X (H X) z →
      ∃ N ≥ N₀, predecessorFraction z N < δ := fun δ hδ R N₀ => by
  obtain ⟨X, hX, N, hN, h⟩ := hsmall δ hδ R N₀
  exact ⟨X, hX, fun z hz => ⟨N, hN, h z hz⟩⟩

/-- The `predWeight` hypothesis implies the per-candidate one. -/
theorem frequently_small_of_small_predWeight (H : ℕ → ℕ)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ R : ℕ,
      ∃ X, R ≤ X ∧ ∀ z, ExitCandidate X (H X) z → predWeight z < ε) :
    ∀ δ : ℝ, 0 < δ → ∀ R N₀ : ℕ, ∃ X ≥ R, ∀ z, ExitCandidate X (H X) z →
      ∃ N ≥ N₀, predecessorFraction z N < δ := fun δ hδ R N₀ => by
  obtain ⟨X, hX, h⟩ := hsmall δ hδ R
  exact ⟨X, hX, fun z hz => exists_lt_of_predWeight_lt (h z hz) N₀⟩

#print axioms predWeight_le_step
#print axioms predWeight_tail_pos
#print axioms noDivergentOrbit_of_small_predWeight
#print axioms statement_of_small_predWeight
#print axioms predWeight_le_of_frequently
#print axioms noDivergentOrbit_of_exitFractions_frequently_small
#print axioms frequently_small_of_uniform
#print axioms frequently_small_of_small_predWeight
#print axioms SmallExitWeight.statement_iff_noDivergentOrbit

end PredWeightLiminf
end CollatzConjecture
