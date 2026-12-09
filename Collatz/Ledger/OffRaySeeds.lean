import Collatz.Ledger.ExitAttachment

/-! # Reciprocal sums over distinct branches into one orbit -/

namespace CollatzConjecture

open Filter Function

/-- An odd state outside the ray from `r` that enters it with only even intervening iterates. -/
def OffRayOddParent (r u : ℕ) : Prop :=
  Odd u ∧ ¬reachesTarget u r ∧
    ∃ t, 0 < t ∧ reachesTarget (collatzStep^[t] u) r ∧
      ∀ j, 0 < j → j < t → Even (collatzStep^[j] u)

/-- Distinct odd parents entering a ray cannot reach one another. -/
theorem offRayOddParent_not_reaches {r a b : ℕ} (ha : OffRayOddParent r a)
    (hb : OffRayOddParent r b) (hne : a ≠ b) : ¬reachesTarget b a := by
  rintro ⟨i, hi⟩
  obtain ⟨t, ht, ⟨j, hj⟩, heven⟩ := ha.2.2
  by_cases hzero : i = 0
  · subst i
    exact hne (by simpa using hi)
  by_cases hit : i < t
  · exact (Nat.not_even_iff_odd.mpr hb.1) (hi ▸ heven i (Nat.pos_of_ne_zero hzero) hit)
  · refine hb.2.1 ⟨(i - t) + j, ?_⟩
    rw [iterate_add_apply, hj, ← iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_not_gt hit), hi]

/-- A common predecessor of two odd parents into the same ray forces equality. -/
theorem offRayOddParent_eq_of_commonPredecessor {r a b n : ℕ}
    (ha : OffRayOddParent r a) (hb : OffRayOddParent r b)
    (hna : reachesTarget a n) (hnb : reachesTarget b n) : a = b := by
  by_contra hne
  obtain ⟨i, hi⟩ := hna
  obtain ⟨j, hj⟩ := hnb
  rcases le_total i j with hij | hij
  · exact offRayOddParent_not_reaches ha hb hne
      ⟨j - i, by rw [← hi, ← iterate_add_apply, Nat.sub_add_cancel hij, hj]⟩
  · exact offRayOddParent_not_reaches hb ha (Ne.symm hne)
      ⟨i - j, by rw [← hj, ← iterate_add_apply, Nat.sub_add_cancel hij, hi]⟩

/-- Under a uniform landing floor, choosing one unit predecessor per off-ray odd parent
gives a uniformly bounded sum of reciprocal predecessors across the entire ray. -/
theorem offRayOddParent_reciprocal_sum_le (hfloor : UniformLowLandingLowerBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (S : Finset ℕ) (seed : ℕ → ℕ),
      (∀ u ∈ S, OffRayOddParent r u) →
      (∀ u ∈ S, 0 < seed u ∧ Odd (seed u) ∧ ¬3 ∣ seed u ∧ reachesTarget u (seed u)) →
      (∑ u ∈ S, 1 / (seed u : ℝ)) ≤ C := by
  obtain ⟨c, hc, hf⟩ := hfloor
  refine ⟨1 / c, by positivity, ?_⟩
  intro r S seed hS hseed
  have hall : ∀ᶠ N in atTop, ∀ u ∈ S, c / (seed u : ℝ) ≤ predecessorFraction u N := by
    apply (eventually_all_finset S).2
    intro u hu
    obtain ⟨hpos, hodd, hunit, hreach⟩ := hseed u hu
    filter_upwards [hf (seed u) hpos] with N hN
    exact (hN (seed u) hpos le_rfl hodd hunit).trans
      (positiveStartsFraction_mono (fun _ h => reachesTarget_of_firstOddLanding h hreach) N)
  obtain ⟨N, hN⟩ := hall.exists
  have hprob : positiveStartsFraction (fun _ => True) N ≤ 1 := by
    by_cases hzero : N = 0
    · simp [positiveStartsFraction, hzero]
    · simp [positiveStartsFraction, Nat.cast_ne_zero.mpr hzero]
  have hsum : (∑ u ∈ S, c / (seed u : ℝ)) ≤ 1 := calc
    _ ≤ ∑ u ∈ S, predecessorFraction u N := Finset.sum_le_sum hN
    _ ≤ positiveStartsFraction (fun _ => True) N :=
      sum_positiveStartsFractions_le_of_disjoint S reachesTarget _ (fun _ _ _ _ => trivial)
        (fun _ a b ha hb hna hnb => offRayOddParent_eq_of_commonPredecessor (hS a ha) (hS b hb) hna hnb)
    _ ≤ 1 := hprob
  apply (le_div_iff₀ hc).2
  simpa only [Finset.sum_mul, div_mul_eq_mul_div, one_mul] using hsum

/-- A divergent reciprocal sum for distinct branches entering any escaping ray rules out
divergence under the uniform first-landing floor. No rate at a particular height is needed. -/
theorem noDivergentOrbit_of_unboundedOffRaySeedReciprocals
    (hfloor : UniformLowLandingLowerBound)
    (hrecip : ∀ r : ℕ, 0 < r → (∀ B, ∃ j, B < collatzStep^[j] r) → ∀ C : ℝ,
      ∃ (S : Finset ℕ) (seed : ℕ → ℕ), (∀ u ∈ S, OffRayOddParent r u) ∧
        (∀ u ∈ S, 0 < seed u ∧ Odd (seed u) ∧ ¬3 ∣ seed u ∧ reachesTarget u (seed u)) ∧
        C < ∑ u ∈ S, 1 / (seed u : ℝ)) : NoDivergentOrbit := by
  obtain ⟨C, _, hC⟩ := offRayOddParent_reciprocal_sum_le hfloor
  intro r hr
  by_contra! hdiv
  obtain ⟨S, seed, hS, hseed, hmass⟩ := hrecip r hr hdiv C
  exact (not_lt_of_ge (hC r S seed hS hseed)) hmass

end CollatzConjecture
