import Collatz.Community.Ledger.Row314ResidualBuyerRank
import Collatz.Community.Ledger.Row314SemanticSourceNonreaching
import Collatz.Community.Ledger.Row314BatchSeedCriterion

/-!
# Global Source emptiness is exactly the open steps

For `Row314ResidualBuyerRank.Source` (the 15-field residual source at
`Row314ResidualBuyerRank.rank`), emptiness of the whole Source family is
equivalent to the two open steps together:

  `(∀ h, ¬ Source h) ↔ NoNontrivialCycle ∧ NoDivergentOrbit`.

Forward: if no `Source h` exists, `Row314ResidualBuyerRank.Remaining`
is vacuous, and `Row314ResidualBuyerRank.open_steps_iff` gives the open
steps.

Reverse: the open steps give `ReachesOne n` for every positive `n`
(through `Row314BatchSeedCriterion.open_steps_iff` and
`Row314BatchSeedCriterion.collatz_iff`).  For a putative `Source h`,
`live_facts` gives `parent h % 576 = 82`, so `h` is even; both arms
`parent h` and `9 * parent h - 1` then reach `{1, 2}`, and the landed
seed theorem `Row314SemanticSourceNonreaching.covered_of_reach`
(witness `a = h`, no largeness hypothesis) yields
`Row314BatchSeedCriterion.Covered h`, contradicting the `seed` field
of `Source h`.

This discharges neither row-314 callback by itself: it identifies the
strength of global Source emptiness as exactly Collatz-strength, no
more and no less.  No rank transfer is claimed; the rank throughout is
`Row314ResidualBuyerRank.rank`.
-/

namespace CollatzConjecture.Row314SourceEmptinessIff

open Row314CommonRank (parent)

/-- Reaching `{1, 2}` under `shortcutStep` pulls back one shortcut step. -/
theorem reach_of_reach_shortcut {n : ℕ}
    (hn : Row314SemanticSourceNonreaching.Reach (shortcutStep n)) :
    Row314SemanticSourceNonreaching.Reach n := by
  obtain ⟨j, hj⟩ := hn
  exact ⟨j + 1, by simpa only [Function.iterate_succ_apply] using hj⟩

/-- Reaching `{1, 2}` is preserved by one forward `shortcutStep`
(`{1, 2}` is stable, and a hitting time `j + 1` drops to `j`). -/
theorem reach_shortcut_of_reach {n : ℕ}
    (hn : Row314SemanticSourceNonreaching.Reach n) :
    Row314SemanticSourceNonreaching.Reach (shortcutStep n) := by
  obtain ⟨j, hj⟩ := hn
  cases j with
  | zero =>
      rcases hj with rfl | rfl
      · exact ⟨0, Or.inr (by norm_num [shortcutStep])⟩
      · exact ⟨0, Or.inl (by norm_num [shortcutStep])⟩
  | succ j =>
      exact ⟨j, by simpa only [Function.iterate_succ_apply] using hj⟩

/-- One `collatzStep` is either one `shortcutStep` (even input) or two
`collatzStep`s compressed to one `shortcutStep` (odd input: the shortcut
step from `n` equals the shortcut step from `3n + 1`).  Hence reaching
`{1, 2}` after a `collatzStep` implies reaching it from the input. -/
theorem reach_of_reach_collatz {n : ℕ}
    (hn : Row314SemanticSourceNonreaching.Reach (collatzStep n)) :
    Row314SemanticSourceNonreaching.Reach n := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hstep : shortcutStep (m + m) = collatzStep (m + m) := by
      have he : Even (m + m) := ⟨m, rfl⟩
      simp [shortcutStep, collatzStep, he]
    exact reach_of_reach_shortcut (hstep.symm ▸ hn)
  · have hstep : shortcutStep (2 * m + 1) =
        shortcutStep (collatzStep (2 * m + 1)) := by
      have hodd : ¬ Even (2 * m + 1) :=
        Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
      have he : Even (3 * (2 * m + 1) + 1) := ⟨3 * m + 2, by ring⟩
      simp [shortcutStep, collatzStep, hodd, he]
    have hreach : Row314SemanticSourceNonreaching.Reach
        (shortcutStep (2 * m + 1)) :=
      hstep.symm ▸ reach_shortcut_of_reach hn
    exact reach_of_reach_shortcut hreach

/-- `ReachesOne` (the `collatzStep` orbit hits `1`) gives the semantic
`Reach` predicate (the `shortcutStep` orbit hits `{1, 2}`), by induction
on the hitting time. -/
theorem reach_of_reachesOne {n : ℕ} (hn : ReachesOne n) :
    Row314SemanticSourceNonreaching.Reach n := by
  obtain ⟨k, hk⟩ := hn
  induction k generalizing n with
  | zero =>
      have : n = 1 := hk
      subst this
      exact Row314SemanticSourceNonreaching.reach_one
  | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      exact reach_of_reach_collatz (ih hk)

/-- A `Source h` forces `h` even: `parent h = 82 + 288 * h` and
`parent h % 576 = 82`. -/
theorem even_of_source {h : ℕ} (src : Row314ResidualBuyerRank.Source h) :
    h % 2 = 0 := by
  have h576 : parent h % 576 = 82 :=
    (Row314ResidualBuyerRank.live_facts ⟨h, rfl, src⟩).1
  unfold parent at h576
  omega

/-- If both open steps hold, there is no residual Source at any height:
both arms reach, so the seed field is contradicted. -/
theorem not_source_of_open_steps
    (openSteps : NoNontrivialCycle ∧ NoDivergentOrbit) (h : ℕ) :
    ¬ Row314ResidualBuyerRank.Source h := by
  intro src
  have allReach : ∀ n : ℕ, 0 < n → ReachesOne n :=
    Row314BatchSeedCriterion.collatz_iff.mpr
      (Row314BatchSeedCriterion.open_steps_iff.mp openSteps)
  have hB : Row314SemanticSourceNonreaching.Reach (parent h) :=
    reach_of_reachesOne (allReach _ (by unfold parent; omega))
  have hU : Row314SemanticSourceNonreaching.Reach (9 * parent h - 1) :=
    reach_of_reachesOne (allReach _ (by unfold parent; omega))
  exact src.seed
    (Row314SemanticSourceNonreaching.covered_of_reach
      (even_of_source src) hB hU)

/-- If the Source family is empty, `Remaining` is vacuous and the open
steps follow. -/
theorem open_steps_of_not_source
    (empty : ∀ h, ¬ Row314ResidualBuyerRank.Source h) :
    NoNontrivialCycle ∧ NoDivergentOrbit :=
  Row314ResidualBuyerRank.open_steps_iff.mpr
    (fun h src _ _ => absurd src (empty h))

/-- Global Source emptiness is exactly the conjunction of the two open
steps. -/
theorem source_empty_iff_open_steps :
    (∀ h, ¬ Row314ResidualBuyerRank.Source h) ↔
      NoNontrivialCycle ∧ NoDivergentOrbit :=
  ⟨open_steps_of_not_source, fun openSteps h =>
    not_source_of_open_steps openSteps h⟩

/-- The same equivalence stated against `Remaining ReachesOne` at the
residual buyer rank. -/
theorem source_empty_iff_remaining :
    (∀ h, ¬ Row314ResidualBuyerRank.Source h) ↔
      Row314ResidualBuyerRank.Remaining ReachesOne :=
  source_empty_iff_open_steps.trans
    Row314ResidualBuyerRank.open_steps_iff

#print axioms reach_of_reach_shortcut
#print axioms reach_shortcut_of_reach
#print axioms reach_of_reach_collatz
#print axioms reach_of_reachesOne
#print axioms even_of_source
#print axioms not_source_of_open_steps
#print axioms open_steps_of_not_source
#print axioms source_empty_iff_open_steps
#print axioms source_empty_iff_remaining

end CollatzConjecture.Row314SourceEmptinessIff
