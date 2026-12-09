import Collatz.Community.Ledger.JointFourfoldFailure

/-! # The first-landing floor on every unit label of a full alternate arm

Under the explicit hypothesis `UniformLowLandingLowerBound`, the mass of the
full alternate arm `4z` at an exponent-one odd edge `p ↦ z` of an unbounded
orbit, plus its two entry starts, is eventually at least `c / z` times the
number of own-height bypass labels prime to three. The label `z` itself is one
of them, so this strengthens `ownHeight_floor_le_fourfold_arm`.
-/

namespace CollatzConjecture
namespace JointFourfoldFailure

open Filter Function

private theorem mem_unitLabels {M x y a : ℕ} :
    a ∈ bypassLandingLabels M x y ↔
      a ≤ M ∧ Odd a ∧ reachesTarget y a ∧ ¬reachesTarget x a := by
  classical
  simp [bypassLandingLabels]

private theorem cell_nonneg (R a N : ℕ) :
    0 ≤ positiveStartsFraction (fun n => firstOddLanding R n = some a) N := by
  unfold positiveStartsFraction
  positivity

/-- **Floor on all unit labels.** Under the uniform first-landing floor, every
full alternate arm at an exponent-one odd edge of an unbounded orbit has mass,
up to its two entry starts, at least `c / z` times the number of odd labels
at most `z`, prime to three, that reach `z` and miss `p`. -/
theorem unit_label_floor_le_fourfold_arm (hfloor : UniformLowLandingLowerBound) :
    ∃ c : ℝ, 0 < c ∧ ∀ r i : ℕ, (∀ B, ∃ j, B < collatzStep^[j] r) →
      Odd (collatzStep^[i] r) → Odd (collatzStep^[i+2] r) →
      ∀ᶠ N in atTop,
        c * (((bypassLandingLabels (collatzStep^[i+2] r) (collatzStep^[i] r)
          (collatzStep^[i+2] r)).filter (fun a => ¬3 ∣ a)).card : ℝ) /
            (collatzStep^[i+2] r : ℝ) ≤
          predecessorFraction (4 * collatzStep^[i+2] r) N +
            positiveStartsFraction
              (fun n => n = collatzStep^[i+2] r ∨ n = 2 * collatzStep^[i+2] r) N := by
  obtain ⟨c, hc, hAtoms⟩ := hfloor
  refine ⟨c, hc, fun r i hescape hp hz => ?_⟩
  have hzpos : 0 < collatzStep^[i+2] r := hz.pos
  filter_upwards [hAtoms _ hzpos] with N hN
  have hconst : (∑ _a ∈ (bypassLandingLabels (collatzStep^[i+2] r) (collatzStep^[i] r)
      (collatzStep^[i+2] r)).filter (fun a => ¬3 ∣ a), c / (collatzStep^[i+2] r : ℝ)) =
      c * (((bypassLandingLabels (collatzStep^[i+2] r) (collatzStep^[i] r)
        (collatzStep^[i+2] r)).filter (fun a => ¬3 ∣ a)).card : ℝ) /
          (collatzStep^[i+2] r : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hfloorSum : (∑ _a ∈ (bypassLandingLabels (collatzStep^[i+2] r) (collatzStep^[i] r)
      (collatzStep^[i+2] r)).filter (fun a => ¬3 ∣ a), c / (collatzStep^[i+2] r : ℝ)) ≤
      ∑ a ∈ (bypassLandingLabels (collatzStep^[i+2] r) (collatzStep^[i] r)
        (collatzStep^[i+2] r)).filter (fun a => ¬3 ∣ a),
        positiveStartsFraction
          (fun n => firstOddLanding (collatzStep^[i+2] r) n = some a) N := by
    apply Finset.sum_le_sum
    intro a ha
    obtain ⟨hmem, hunit⟩ := Finset.mem_filter.mp ha
    obtain ⟨hle, hodd, _, _⟩ := mem_unitLabels.mp hmem
    exact hN a hodd.pos hle hodd hunit
  have hsub : (∑ a ∈ (bypassLandingLabels (collatzStep^[i+2] r) (collatzStep^[i] r)
      (collatzStep^[i+2] r)).filter (fun a => ¬3 ∣ a),
      positiveStartsFraction
        (fun n => firstOddLanding (collatzStep^[i+2] r) n = some a) N) ≤
      ∑ a ∈ bypassLandingLabels (collatzStep^[i+2] r) (collatzStep^[i] r)
        (collatzStep^[i+2] r),
        positiveStartsFraction
          (fun n => firstOddLanding (collatzStep^[i+2] r) n = some a) N :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun a _ _ => cell_nonneg _ a N)
  have hcells := fourfold_arm_add_entry_eq_sum_ownHeight_cells hescape hp hz N
  linarith only [hconst, hfloorSum, hsub, hcells]

/-- **Unit-label count as a lower bound for the joint fraction.** Under the
uniform first-landing floor, the joint failed-landing fraction of a window is
eventually at least the sum over its arms without a visitor at most `M` of
`c / z_i` times the number of unit own-height labels of the arm, up to the
entry starts. -/
theorem unit_label_floor_sum_le_joint (hfloor : UniformLowLandingLowerBound) :
    ∃ c : ℝ, 0 < c ∧ ∀ (r M : ℕ) (S U : Finset ℕ), (∀ B, ∃ j, B < collatzStep^[j] r) →
      U ⊆ S →
      (∀ i ∈ U, Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r)) →
      (∀ i ∈ U, ∀ t, M < collatzStep^[t] (collatzStep^[i+2] r)) →
      (∀ i ∈ U, ∀ a ≤ M, ¬reachesTarget (4 * collatzStep^[i+2] r) a) →
      ∀ᶠ N in atTop,
        (∑ i ∈ U, c * (((bypassLandingLabels (collatzStep^[i+2] r) (collatzStep^[i] r)
          (collatzStep^[i+2] r)).filter (fun a => ¬3 ∣ a)).card : ℝ) /
            (collatzStep^[i+2] r : ℝ)) ≤
          positiveStartsFraction (jointArmFailure r M S) N +
            ∑ i ∈ U, positiveStartsFraction
              (fun n => n = collatzStep^[i+2] r ∨ n = 2 * collatzStep^[i+2] r) N := by
  obtain ⟨c, hc, hfl⟩ := unit_label_floor_le_fourfold_arm hfloor
  refine ⟨c, hc, fun r M S U hescape hUS hodd hhigh hno => ?_⟩
  have hall : ∀ᶠ N in atTop, ∀ i ∈ U,
      c * (((bypassLandingLabels (collatzStep^[i+2] r) (collatzStep^[i] r)
        (collatzStep^[i+2] r)).filter (fun a => ¬3 ∣ a)).card : ℝ) /
          (collatzStep^[i+2] r : ℝ) ≤
      predecessorFraction (4 * collatzStep^[i+2] r) N +
        positiveStartsFraction
          (fun n => n = collatzStep^[i+2] r ∨ n = 2 * collatzStep^[i+2] r) N :=
    (eventually_all_finset U).mpr
      (fun i hi => hfl r i hescape (hodd i hi).1 (hodd i hi).2)
  filter_upwards [hall] with N hN
  have h1 := Finset.sum_le_sum hN
  rw [Finset.sum_add_distrib] at h1
  have h2 := sum_arms_without_low_visitor_le_joint hescape S U hUS hodd hhigh hno N
  linarith only [h1, h2]

end JointFourfoldFailure
end CollatzConjecture
