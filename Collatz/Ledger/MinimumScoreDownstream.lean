import Collatz.Ledger.MinimumShortcutScore
import Mathlib.Data.Nat.Factorization.Basic

/-! # Maximizing the incoming gain at downstream states -/

namespace CollatzConjecture

open Finset Function

private theorem unbounded_of_common_hit_for_gain {y u j t : ℕ} (hy : HasUnboundedOrbit y)
    (hhit : shortcutStep^[t] u = shortcutStep^[j] y) : HasUnboundedOrbit u := by
  apply (hasUnboundedOrbit_iff_not_hasBoundedOrbit u).2
  intro hu
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit y).1 hy
    ((hasBoundedOrbit_iff_of_commonShortcutEndpoint hhit).1 hu)

private theorem shortcut_hit_positive_for_gain {y : ℕ} (hy : 0 < y) (j : ℕ) :
    0 < shortcutStep^[j] y := by
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate j y
  exact hi ▸ iterate_collatzStep_pos hy i

private theorem shortcut_hit_unbounded_for_gain {y : ℕ} (hy : HasUnboundedOrbit y) (j : ℕ) :
    HasUnboundedOrbit (shortcutStep^[j] y) := by
  apply unbounded_of_common_hit_for_gain hy (t := 0) (j := j)
  simp

/-- At a common downstream state, eventual score order is exactly the
reverse order of the incoming gains. The comparison is integral. -/
theorem shortcutLimitScore_le_iff_gain_le_of_common_hit {y u j t : ℕ}
    (hy : 0 < y) (hyu : HasUnboundedOrbit y) (hu : 0 < u)
    (hhit : shortcutStep^[t] u = shortcutStep^[j] y) :
    shortcutLimitScore y ≤ shortcutLimitScore u ↔
      2 ^ j * 3 ^ shortcutOddCount t u ≤ 2 ^ t * 3 ^ shortcutOddCount j y := by
  have huu := unbounded_of_common_hit_for_gain hyu hhit
  have hz := shortcut_hit_positive_for_gain hy j
  have hzu := shortcut_hit_unbounded_for_gain hyu j
  have hscore : 0 < shortcutLimitScore (shortcutStep^[j] y) :=
    lt_of_lt_of_le (by exact_mod_cast hz) (shortcutLimitScore_ge_start hz hzu)
  rw [shortcutLimitScore_iterate hy hyu j, shortcutLimitScore_iterate hu huu t, hhit]
  constructor
  · intro h
    exact (shortcutEndpointMultiplier_le_iff t j u y).1 (le_of_mul_le_mul_right h hscore)
  · intro h
    exact mul_le_mul_of_nonneg_right ((shortcutEndpointMultiplier_le_iff t j u y).2 h) hscore.le

/-- The actual path from a least-score start has maximal incoming gain at
every downstream state among all paths from positive units. -/
theorem shortcut_downstream_gain_le_of_minimizing_limitScore {y u j t : ℕ}
    (hy : 0 < y) (hyu : HasUnboundedOrbit y)
    (hmin : ∀ v, 0 < v → ¬ 3 ∣ v → HasUnboundedOrbit v → shortcutLimitScore y ≤ shortcutLimitScore v)
    (hu : 0 < u) (huunit : ¬ 3 ∣ u) (hhit : shortcutStep^[t] u = shortcutStep^[j] y) :
    2 ^ j * 3 ^ shortcutOddCount t u ≤ 2 ^ t * 3 ^ shortcutOddCount j y := by
  exact (shortcutLimitScore_le_iff_gain_le_of_common_hit hy hyu hu hhit).1
    (hmin u hu huunit (unbounded_of_common_hit_for_gain hyu hhit))

/-- An even unit arriving after a positive number of steps has at most
half the maximal gain, because its first halving can be removed. -/
theorem shortcut_even_downstream_gain_le_half_of_minimizing_limitScore {y u j t : ℕ}
    (hy : 0 < y) (hyu : HasUnboundedOrbit y)
    (hmin : ∀ v, 0 < v → ¬ 3 ∣ v → HasUnboundedOrbit v → shortcutLimitScore y ≤ shortcutLimitScore v)
    (hu : 0 < u) (huunit : ¬ 3 ∣ u) (he : Even u) (ht : 0 < t)
    (hhit : shortcutStep^[t] u = shortcutStep^[j] y) :
    2 * (2 ^ j * 3 ^ shortcutOddCount t u) ≤ 2 ^ t * 3 ^ shortcutOddCount j y := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [iterate_succ_apply] at hhit
  have hv : 0 < shortcutStep u := by simpa using shortcut_hit_positive_for_gain hu 1
  have hvunit : ¬ 3 ∣ shortcutStep u := by
    rw [shortcutStep, ite_eq_left he, Nat.dvd_iff_mod_eq_zero]
    rw [Nat.dvd_iff_mod_eq_zero] at huunit
    rw [Nat.even_iff] at he
    omega
  have h := shortcut_downstream_gain_le_of_minimizing_limitScore hy hyu hmin hv hvunit hhit
  have hmul := Nat.mul_le_mul_left 2 h
  simpa only [shortcutOddCount, ite_eq_left he, add_zero, pow_succ (2 : ℕ),
    mul_left_comm, mul_assoc, mul_comm] using hmul

private theorem two_pow_mul_three_pow_eq_iff {j t a b : ℕ} :
    2 ^ j * 3 ^ a = 2 ^ t * 3 ^ b ↔ j = t ∧ a = b := by
  have htwo (r k : ℕ) : (2 ^ r * 3 ^ k).factorization 2 = r := by
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two]
    simp [Nat.prime_three.factorization_pow]
  have hthree (r k : ℕ) : (2 ^ r * 3 ^ k).factorization 3 = k := by
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_three]
    simp [Nat.prime_two.factorization_pow]
  constructor
  · intro h
    exact ⟨by simpa only [htwo] using congrArg (fun n : ℕ => n.factorization 2) h,
      by simpa only [hthree] using congrArg (fun n : ℕ => n.factorization 3) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Equal gains fix both the incoming clock and the odd count, by the
valuations at two and three. -/
theorem shortcut_incoming_gain_cross_eq_iff (j t u y : ℕ) :
    2 ^ j * 3 ^ shortcutOddCount t u = 2 ^ t * 3 ^ shortcutOddCount j y ↔
      j = t ∧ shortcutOddCount t u = shortcutOddCount j y :=
  two_pow_mul_three_pow_eq_iff

/-- Equal eventual scores at a common hit fix both incoming counts. -/
theorem shortcutLimitScore_eq_iff_profile_eq_of_common_hit {y u j t : ℕ}
    (hy : 0 < y) (hyu : HasUnboundedOrbit y) (hu : 0 < u)
    (hhit : shortcutStep^[t] u = shortcutStep^[j] y) :
    shortcutLimitScore y = shortcutLimitScore u ↔
      j = t ∧ shortcutOddCount t u = shortcutOddCount j y := by
  have hleft := shortcutLimitScore_le_iff_gain_le_of_common_hit hy hyu hu hhit
  have hright := shortcutLimitScore_le_iff_gain_le_of_common_hit hu
    (unbounded_of_common_hit_for_gain hyu hhit) hy hhit.symm
  rw [← shortcut_incoming_gain_cross_eq_iff]
  exact ⟨fun h => le_antisymm (hleft.1 h.le) (hright.1 h.ge),
    fun h => le_antisymm (hleft.2 h.le) (hright.2 h.ge)⟩

/-- A shorter competing path into the same downstream state must use
strictly fewer odd inputs than the maximizing path. -/
theorem shortcut_downstream_oddCount_lt_of_shorter_clock {y u j t : ℕ}
    (ht : t < j) (hgain : 2 ^ j * 3 ^ shortcutOddCount t u ≤ 2 ^ t * 3 ^ shortcutOddCount j y) :
    shortcutOddCount t u < shortcutOddCount j y := by
  by_contra! hcount
  have hpow : (2 : ℕ) ^ t < 2 ^ j := pow_lt_pow_right₀ (by decide) ht
  exact (Nat.not_lt_of_ge hgain) (calc
    2 ^ t * 3 ^ shortcutOddCount j y < 2 ^ j * 3 ^ shortcutOddCount j y :=
      Nat.mul_lt_mul_of_pos_right hpow (by positivity)
    _ ≤ 2 ^ j * 3 ^ shortcutOddCount t u :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hcount))

/-- The eventual score at the end of an escaping prefix is its incoming
gain times the starting score. -/
theorem shortcutLimitScore_iterate_eq_gain_mul {y : ℕ} (hy : 0 < y)
    (hyu : HasUnboundedOrbit y) (j : ℕ) :
    shortcutLimitScore (shortcutStep^[j] y) = ((3 : ℝ) ^ shortcutOddCount j y / (2 : ℝ) ^ j) *
      shortcutLimitScore y := by
  rw [shortcutLimitScore_iterate hy hyu j]
  field_simp

/-- The gain of an escaping path is at least its downstream height divided
by its initial eventual score. -/
theorem shortcut_downstream_height_le_gain_mul_limitScore {y : ℕ} (hy : 0 < y)
    (hyu : HasUnboundedOrbit y) (j : ℕ) :
    (shortcutStep^[j] y : ℝ) ≤ ((3 : ℝ) ^ shortcutOddCount j y / (2 : ℝ) ^ j) *
      shortcutLimitScore y := by
  calc
    _ ≤ shortcutLimitScore (shortcutStep^[j] y) := shortcutLimitScore_ge_start
      (shortcut_hit_positive_for_gain hy j) (shortcut_hit_unbounded_for_gain hyu j)
    _ = _ := shortcutLimitScore_iterate_eq_gain_mul hy hyu j

/-- Scores of escaping positive starts cannot accumulate from above at any
finite level, since each such score is at least its integer label. -/
theorem exists_shortcutLimitScore_gap_above (a : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : ℕ, 0 < v → HasUnboundedOrbit v →
      a < shortcutLimitScore v → a + δ ≤ shortcutLimitScore v := by
  classical
  obtain ⟨B, hB⟩ := exists_nat_gt (a + 1)
  let A := (range (B + 1)).filter (fun v => 0 < v ∧ HasUnboundedOrbit v ∧ a < shortcutLimitScore v)
  have hmem (v : ℕ) (hv : 0 < v) (hvu : HasUnboundedOrbit v) (hscore : a < shortcutLimitScore v)
      (hvB : v ≤ B) : v ∈ A := mem_filter.mpr ⟨mem_range.mpr (by omega), hv, hvu, hscore⟩
  have hfar (v : ℕ) (hv : 0 < v) (hvu : HasUnboundedOrbit v) (hvB : ¬ v ≤ B) :
      a + 1 ≤ shortcutLimitScore v := by
    have hvR : (B : ℝ) ≤ v := by exact_mod_cast (lt_of_not_ge hvB).le
    exact hB.le.trans (hvR.trans (shortcutLimitScore_ge_start hv hvu))
  by_cases hA : A.Nonempty
  · obtain ⟨w, hw, hleast⟩ := Finset.exists_min_image A shortcutLimitScore hA
    have hwa : a < shortcutLimitScore w := ((mem_filter.mp hw).2).2.2
    let δ := min 1 (shortcutLimitScore w - a)
    have hδ : 0 < δ := lt_min (by norm_num) (sub_pos.mpr hwa)
    refine ⟨δ, hδ, ?_⟩
    intro v hv hvu hscore
    by_cases hvB : v ≤ B
    · have hδw : δ ≤ shortcutLimitScore w - a := min_le_right ..
      exact (show a + δ ≤ shortcutLimitScore w by linarith).trans
        (hleast v (hmem v hv hvu hscore hvB))
    · have hδ1 : δ ≤ 1 := min_le_left ..
      exact (show a + δ ≤ a + 1 by linarith only [hδ1]).trans (hfar v hv hvu hvB)
  · refine ⟨1, by norm_num, ?_⟩
    intro v hv hvu hscore
    exact hfar v hv hvu (fun hvB => hA ⟨v, hmem v hv hvu hscore hvB⟩)

/-- One strict relative gap separates the maximizing gain from all non-tied
unit arrivals at every state of the minimizing start's orbit. -/
theorem exists_uniform_relative_downstream_gain_gap_of_minimizing_limitScore {y : ℕ}
    (hy : 0 < y) (hyu : HasUnboundedOrbit y)
    (hmin : ∀ v, 0 < v → ¬ 3 ∣ v → HasUnboundedOrbit v → shortcutLimitScore y ≤ shortcutLimitScore v) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ j t u : ℕ, 0 < u → ¬ 3 ∣ u →
      shortcutStep^[t] u = shortcutStep^[j] y →
      (j = t ∧ shortcutOddCount t u = shortcutOddCount j y) ∨
      (3 : ℝ) ^ shortcutOddCount t u / (2 : ℝ) ^ t ≤
        c * ((3 : ℝ) ^ shortcutOddCount j y / (2 : ℝ) ^ j) := by
  obtain ⟨δ, hδ, hgap⟩ := exists_shortcutLimitScore_gap_above (shortcutLimitScore y)
  have hscore : 0 < shortcutLimitScore y :=
    lt_of_lt_of_le (by exact_mod_cast hy) (shortcutLimitScore_ge_start hy hyu)
  have hsum : 0 < shortcutLimitScore y + δ := add_pos hscore hδ
  refine ⟨shortcutLimitScore y / (shortcutLimitScore y + δ), div_pos hscore hsum,
    (div_lt_one hsum).2 (by linarith), ?_⟩
  intro j t u hu hunit hhit
  have huu := unbounded_of_common_hit_for_gain hyu hhit
  rcases eq_or_lt_of_le (hmin u hu hunit huu) with heq | hlt
  · exact Or.inl ((shortcutLimitScore_eq_iff_profile_eq_of_common_hit hy hyu hu hhit).1 heq)
  · right
    let Wu := (3 : ℝ) ^ shortcutOddCount t u / (2 : ℝ) ^ t
    let Wy := (3 : ℝ) ^ shortcutOddCount j y / (2 : ℝ) ^ j
    change Wu ≤ (shortcutLimitScore y / (shortcutLimitScore y + δ)) * Wy
    have hWu : 0 ≤ Wu := by dsimp [Wu]; positivity
    calc
      Wu ≤ Wy * shortcutLimitScore y / (shortcutLimitScore y + δ) := by
        apply (le_div_iff₀ hsum).2
        calc
          Wu * (shortcutLimitScore y + δ) ≤ Wu * shortcutLimitScore u :=
            mul_le_mul_of_nonneg_left (hgap u hu huu hlt) hWu
          _ = shortcutLimitScore (shortcutStep^[t] u) :=
            (shortcutLimitScore_iterate_eq_gain_mul hu huu t).symm
          _ = Wy * shortcutLimitScore y := by
            rw [hhit]
            exact shortcutLimitScore_iterate_eq_gain_mul hy hyu j
      _ = _ := by ring

end CollatzConjecture
