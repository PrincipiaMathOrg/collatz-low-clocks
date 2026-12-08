import Collatz.Community.Ledger.JointFourfoldFailure

/-! # Own-height labels forced by a large full alternate arm (HV03)

The setwise first-landing ceiling enters only as an explicit hypothesis at one
sample size, in the same shape as in
`bypassLandingLabels_card_lower_of_gain`. At the arm's own height there is no
failed-landing term: a gain `G` forces at least `(G / A - q) (z + 1)` odd labels
at most `z` that reach `z` and miss `p`.
-/

namespace CollatzConjecture
namespace JointFourfoldFailure

open Filter Function

private theorem mem_ownLabels {M x y a : ℕ} :
    a ∈ bypassLandingLabels M x y ↔
      a ≤ M ∧ Odd a ∧ reachesTarget y a ∧ ¬reachesTarget x a := by
  classical
  simp [bypassLandingLabels]

/-- Under a setwise ceiling for first landings at cutoff `z`, a gain from `p`
to `z` forces proportionally many own-height bypass labels. -/
theorem ownHeight_labels_card_lower_of_gain {p z N : ℕ} (hp : Odd p) (hz : Odd z)
    (hpz : p ≤ z) (hreach : reachesTarget z p) {G A q : ℝ}
    (hGain : G ≤ predecessorFraction z N - predecessorFraction p N)
    (hSet : ∀ B : Finset ℕ, (∀ a ∈ B, a ≤ z ∧ Odd a) →
      positiveStartsFraction (fun n => (firstOddLanding z n).getD 0 ∈ B) N ≤
        A * ((B.card : ℝ) / ((z : ℝ) + 1) + q)) :
    (G - A * q) * ((z : ℝ) + 1) ≤ A * (bypassLandingLabels z p z).card := by
  rw [gain_eq_ownHeight_label_fraction hp hz hpz hreach N] at hGain
  have ha := hSet (bypassLandingLabels z p z) (fun a ha =>
    ⟨(mem_ownLabels.mp ha).1, (mem_ownLabels.mp ha).2.1⟩)
  have hmul : G - A * q ≤ A * ((bypassLandingLabels z p z).card : ℝ) / ((z : ℝ) + 1) := by
    rw [mul_div_assoc]
    linarith only [hGain, ha]
  exact (le_div_iff₀ (by positivity)).1 hmul

/-- **A large arm needs many visitors below its own height.** At an
exponent-one odd edge `p ↦ z` of an unbounded orbit, if the full alternate arm
`4z` has finite-sample mass at least `ε` and first landings at cutoff `z` obey
a setwise ceiling with constants `A, q`, then at least `(ε / A - q) (z + 1)`
odd labels at most `z` reach `z` and miss `p`. Every such label other than `z`
itself is a start below `z` inside the arm. -/
theorem large_fourfold_arm_forces_ownHeight_labels {r i N : ℕ}
    (hescape : ∀ B, ∃ j, B < collatzStep^[j] r)
    (hp : Odd (collatzStep^[i] r)) (hz : Odd (collatzStep^[i+2] r)) {ε A q : ℝ}
    (hlarge : ε ≤ predecessorFraction (4 * collatzStep^[i+2] r) N)
    (hSet : ∀ B : Finset ℕ, (∀ a ∈ B, a ≤ collatzStep^[i+2] r ∧ Odd a) →
      positiveStartsFraction
        (fun n => (firstOddLanding (collatzStep^[i+2] r) n).getD 0 ∈ B) N ≤
        A * ((B.card : ℝ) / ((collatzStep^[i+2] r : ℝ) + 1) + q)) :
    (ε - A * q) * ((collatzStep^[i+2] r : ℝ) + 1) ≤
      A * (bypassLandingLabels (collatzStep^[i+2] r) (collatzStep^[i] r)
        (collatzStep^[i+2] r)).card := by
  have h1 := fourfold_arm_add_entry_eq_sum_ownHeight_cells hescape hp hz N
  have hnonneg : 0 ≤ positiveStartsFraction
      (fun n => n = collatzStep^[i+2] r ∨ n = 2 * collatzStep^[i+2] r) N := by
    unfold positiveStartsFraction
    positivity
  have h2 : (∑ a ∈ bypassLandingLabels (collatzStep^[i+2] r) (collatzStep^[i] r)
      (collatzStep^[i+2] r),
      positiveStartsFraction (fun n => firstOddLanding (collatzStep^[i+2] r) n = some a) N) ≤
      positiveStartsFraction (fun n => (firstOddLanding (collatzStep^[i+2] r) n).getD 0 ∈
        bypassLandingLabels (collatzStep^[i+2] r) (collatzStep^[i] r) (collatzStep^[i+2] r)) N :=
    sum_firstOddLandingFractions_le _ _ (fun n a ha hn => by
      show (firstOddLanding (collatzStep^[i+2] r) n).getD 0 ∈
        bypassLandingLabels (collatzStep^[i+2] r) (collatzStep^[i] r) (collatzStep^[i+2] r)
      rw [hn]
      exact ha)
  have h3 := hSet (bypassLandingLabels (collatzStep^[i+2] r) (collatzStep^[i] r)
    (collatzStep^[i+2] r)) (fun a ha =>
    ⟨(mem_ownLabels.mp ha).1, (mem_ownLabels.mp ha).2.1⟩)
  have hmul : ε - A * q ≤ A * ((bypassLandingLabels (collatzStep^[i+2] r)
      (collatzStep^[i] r) (collatzStep^[i+2] r)).card : ℝ) /
      ((collatzStep^[i+2] r : ℝ) + 1) := by
    rw [mul_div_assoc]
    linarith only [hlarge, h1, hnonneg, h2, h3]
  exact (le_div_iff₀ (by positivity)).1 hmul

/-- Every own-height bypass label other than `z` is a start below `z` inside
the full alternate arm `4z`. -/
theorem ownHeight_label_eq_or_mem_arm {p z a : ℕ} (hp : Odd p) (hz : Odd z)
    (hpz : 3 * p + 1 = 2 * z) (hnon : ∀ k > 0, collatzStep^[k] z ≠ z)
    (ha : a ∈ bypassLandingLabels z p z) :
    a = z ∨ (a < z ∧ reachesTarget (4 * z) a) := by
  obtain ⟨haz, hao, hreach, hmiss⟩ := mem_ownLabels.mp ha
  rcases (ordinary_bypass_iff_fourfold_branch_or_entry hp hz hpz hnon).1 ⟨hreach, hmiss⟩ with
    harm | hEq | hEq
  · rcases Nat.lt_or_ge a z with hlt | hge
    · exact Or.inr ⟨hlt, harm⟩
    · exact Or.inl (le_antisymm haz hge)
  · exact Or.inl hEq
  · obtain ⟨k, hk⟩ := hao
    omega

end JointFourfoldFailure
end CollatzConjecture
