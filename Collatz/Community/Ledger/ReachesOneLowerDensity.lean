import Collatz.Community.Ledger.AffineCriterionBasin

/-!
# Both reach-one colours have positive LOWER density if the conjecture fails

Input for part m-d609fdcf20e2 (`collatz_of_adjChanges_sqrt_saving`, source @anton
n-221245c85d pp. 2, 4, 5; review n-2dac814cbb). The last step of that argument needs
positive LOWER densities of both colours of `reachesOneBool`; the landed
`reachesOneBool_both_pos_upper_density_of_not_collatz` (AffineCriterionBasin.lean) builds
exactly these from Mazur's predecessor density and then weakens them with `.toUpper`.
This file exposes the lower-density form, with the same proof.
-/

namespace CollatzConjecture.AffineCriterion

private lemma adjSqrt_rob_true_iff (n : ℕ) :
    reachesOneBool n = true ↔ ReachesOne n := by
  classical
  unfold reachesOneBool
  by_cases h : ReachesOne n <;> simp [h]

private lemma adjSqrt_rob_false_iff (n : ℕ) :
    reachesOneBool n = false ↔ ¬ReachesOne n := by
  classical
  unfold reachesOneBool
  by_cases h : ReachesOne n <;> simp [h]

/-- If the conjecture fails, both colours of `reachesOneBool` have positive LOWER density
(Mazur's predecessor density at 1 and at a bad start). Same proof as the landed
`reachesOneBool_both_pos_upper_density_of_not_collatz`, stopped before `.toUpper`. -/
theorem reachesOneBool_both_pos_lower_density_of_not_collatz
    (hbad : ¬ (NoNontrivialCycle ∧ NoDivergentOrbit)) :
    HasPosLowerDensity reachesOneBool true ∧ HasPosLowerDensity reachesOneBool false := by
  classical
  have hnot_all : ¬ ∀ n : ℕ, n > 0 → ∃ m, collatzStep^[m] n = 1 :=
    fun hall => hbad (open_steps_of_collatz hall)
  push Not at hnot_all
  obtain ⟨n₀, hn₀, hfail⟩ := hnot_all
  have hnot_reach : ¬ReachesOne n₀ := by
    rintro ⟨m, hm⟩
    exact hfail m hm
  constructor
  · obtain ⟨δ, hδ, N₀, hmass⟩ := positiveUnitPredecessorMass_fromMazur 1 (by decide) (by decide)
    refine ⟨δ, hδ, N₀, fun N hN => ?_⟩
    rcases N with _ | N'
    · simp
    · have hN_pos : (0 : ℝ) < ((N' + 1 : ℕ) : ℝ) := by positivity
      have h := hmass (N' + 1) hN
      unfold predecessorFraction positiveStartsFraction at h
      have hmul := (le_div_iff₀ hN_pos).mp h
      refine hmul.trans_eq (congrArg (fun n : ℕ => (n : ℝ)) (congrArg Finset.card ?_))
      ext i
      simp only [Finset.mem_filter, adjSqrt_rob_true_iff, ReachesOne]
  · obtain ⟨δ, hδ, N₀, hmass⟩ :=
      badStartFraction_eventually_lower_bound positiveUnitPredecessorMass_fromMazur hn₀ hnot_reach
    refine ⟨δ, hδ, N₀, fun N hN => ?_⟩
    rcases N with _ | N'
    · simp
    · have hN_pos : (0 : ℝ) < ((N' + 1 : ℕ) : ℝ) := by positivity
      have h := hmass (N' + 1) hN
      unfold badStartFraction positiveStartsFraction at h
      have hmul := (le_div_iff₀ hN_pos).mp h
      refine hmul.trans_eq (congrArg (fun n : ℕ => (n : ℝ)) (congrArg Finset.card ?_))
      ext i
      simp only [Finset.mem_filter, adjSqrt_rob_false_iff]

#print axioms reachesOneBool_both_pos_lower_density_of_not_collatz

end CollatzConjecture.AffineCriterion
