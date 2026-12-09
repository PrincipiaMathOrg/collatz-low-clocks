import Collatz.Ledger.ShortcutTernaryOffsets
import Collatz.Ledger.ShortcutCriticalFork
import Collatz.Ledger.ExitAttachment

/-! # Bounding the finite inverse mass before reaching a low label -/

namespace CollatzConjecture

open Filter Function

/-- The source hits `z` while every odd state seen so far is above `R`. -/
def reachesTargetBeforeLow (R z n : ℕ) : Prop :=
  ∃ t, collatzStep^[t] n = z ∧
    ∀ j ≤ t, ¬ (collatzStep^[j] n ≤ R ∧ Odd (collatzStep^[j] n))

/-- A first-landing cell at a high label enters the prescribed high path before seeing
any low odd state. -/
theorem reachesTargetBeforeLow_of_firstOddLanding {R z u n : ℕ} (hu : R < u)
    (hland : firstOddLanding u n = some u) (hpath : reachesTargetBeforeLow R z u) :
    reachesTargetBeforeLow R z n := by
  classical
  have h : ∃ i, collatzStep^[i] n ≤ u ∧ Odd (collatzStep^[i] n) := by
    by_cases h : ∃ i, collatzStep^[i] n ≤ u ∧ Odd (collatzStep^[i] n)
    · exact h
    · simp [firstOddLanding, h] at hland
  let i := Nat.find h
  have hi : collatzStep^[i] n = u := by
    simpa only [firstOddLanding, dite_eq_left h, Option.some.injEq] using hland
  obtain ⟨t, ht, hguard⟩ := hpath
  refine ⟨t + i, by rwa [iterate_add_apply, hi], ?_⟩
  intro j hj hbad
  by_cases hij : i ≤ j
  · have he : collatzStep^[j - i] u = collatzStep^[j] n := by
      rw [← hi, ← iterate_add_apply, Nat.sub_add_cancel hij]
    exact hguard (j - i) (by omega) (he.symm ▸ hbad)
  · exact hij (Nat.find_min' h ⟨hbad.1.trans hu.le, hbad.2⟩)

private theorem equal_heads_of_same_odd_depth {z u v k ju jv t : ℕ}
    (hz : HasUnboundedOrbit z) (hu : Odd u)
    (huZ : shortcutStep^[ju] u = z) (hvZ : shortcutStep^[jv] v = z)
    (hku : shortcutOddCount ju u = k) (hkv : shortcutOddCount jv v = k)
    (h : shortcutStep^[t] u = v) : u = v := by
  cases t with
  | zero => simpa using h
  | succ t =>
    have hpath : shortcutStep^[t + 1 + jv] u = z := by
      rw [Nat.add_comm (t + 1), iterate_add_apply, h, hvZ]
    have he := (shortcutWitnessLags_eq (a := z) hz (j := 0) (j' := 0)
      (by simpa using huZ) (by simpa using hpath)).2
    have hsum := shortcutOddCount_add (t + 1) jv u
    rw [h, hkv] at hsum
    have hpositive : 0 < shortcutOddCount (t + 1) u := by
      simp [shortcutOddCount, Nat.not_even_iff_odd.2 hu]
    rw [hsum, hku] at he
    omega

/-- Two different odd sources at the same odd depth into an escaping target cannot have
a common predecessor. -/
theorem odd_leaf_eq_of_common_predecessor {z u v n k ju jv : ℕ}
    (hz : HasUnboundedOrbit z) (hu : Odd u) (hv : Odd v)
    (huZ : shortcutStep^[ju] u = z) (hvZ : shortcutStep^[jv] v = z)
    (hku : shortcutOddCount ju u = k) (hkv : shortcutOddCount jv v = k)
    (hnu : reachesTarget u n) (hnv : reachesTarget v n) : u = v := by
  obtain ⟨i, hi⟩ := (shortcutReachesTarget_iff_reachesTarget_of_odd hu).2 hnu
  obtain ⟨j, hj⟩ := (shortcutReachesTarget_iff_reachesTarget_of_odd hv).2 hnv
  rcases le_total i j with hij | hji
  · apply equal_heads_of_same_odd_depth hz hu huZ hvZ hku hkv (t := j - i)
    rw [← hi, ← iterate_add_apply, Nat.sub_add_cancel hij, hj]
  · symm
    apply equal_heads_of_same_odd_depth hz hv hvZ huZ hkv hku (t := i - j)
    rw [← hj, ← iterate_add_apply, Nat.sub_add_cancel hji, hi]

/-- At a common finite odd depth, genuinely high unit leaves have disjoint landing
cells. Their total affine weight is bounded by the actual before-low source mass. -/
theorem finite_unit_inverse_weight_le_beforeLow
    (hfloor : UniformLowLandingLowerBound) : ∃ c : ℝ, 0 < c ∧
      ∀ (R z k : ℕ) (S : Finset ℕ) (clock : ℕ → ℕ), HasUnboundedOrbit z →
      (∀ u ∈ S, R < u ∧ Odd u ∧ ¬3 ∣ u ∧ reachesTargetBeforeLow R z u ∧
        shortcutStep^[clock u] u = z ∧ shortcutOddCount (clock u) u = k) →
      ∀ᶠ N : ℕ in atTop,
        c * (∑ u ∈ S, (3 : ℝ)^k / (2 : ℝ)^(clock u)) ≤
          (z : ℝ) * positiveStartsFraction (reachesTargetBeforeLow R z) N := by
  classical
  obtain ⟨c, hc, hf⟩ := hfloor
  refine ⟨c, hc, ?_⟩
  intro R z k S clock hz hS
  have hall : ∀ᶠ N : ℕ in atTop, ∀ u ∈ S,
      c / (u : ℝ) ≤ positiveStartsFraction (fun n => firstOddLanding u n = some u) N := by
    apply (eventually_all_finset S).2
    intro u hu
    obtain ⟨_, ho, hunit, _, _, _⟩ := hS u hu
    filter_upwards [hf u ho.pos] with N hN
    exact hN u ho.pos le_rfl ho hunit
  filter_upwards [hall] with N hN
  have hsum := sum_positiveStartsFractions_le_of_disjoint (N := N) S
    (fun u n => firstOddLanding u n = some u) (reachesTargetBeforeLow R z)
    (fun n u hu hn => reachesTargetBeforeLow_of_firstOddLanding (hS u hu).1 hn (hS u hu).2.2.2.1)
    (by
      intro n u v hu hv hnu hnv
      obtain ⟨_, huo, _, _, huz, huk⟩ := hS u hu
      obtain ⟨_, hvo, _, _, hvz, hvk⟩ := hS v hv
      exact odd_leaf_eq_of_common_predecessor hz huo hvo huz hvz huk hvk
        (firstOddLanding_some_spec hnu).2.2 (firstOddLanding_some_spec hnv).2.2)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ u ∈ S, (z : ℝ) * positiveStartsFraction (fun n => firstOddLanding u n = some u) N := by
      apply Finset.sum_le_sum
      intro u hu
      obtain ⟨_, hou, _, _, he, hk⟩ := hS u hu
      obtain ⟨as, _, _, ha⟩ := exists_shortcut_ternary_offset_word (j := clock u) hou
      rw [he, hk] at ha
      have han : 3^k * u ≤ 2^(clock u) * z := by omega
      have har : (3 : ℝ)^k * u ≤ (2 : ℝ)^(clock u) * z := by exact_mod_cast han
      have hw : (3 : ℝ)^k / (2 : ℝ)^(clock u) ≤ (z : ℝ) / u := by
        apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast hou.pos)).2
        simpa only [mul_comm (z : ℝ)] using har
      calc
        _ ≤ c * ((z : ℝ) / u) := mul_le_mul_of_nonneg_left hw hc.le
        _ = (z : ℝ) * (c / u) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hN u hu) (Nat.cast_nonneg _)
    _ = (z : ℝ) * ∑ u ∈ S,
        positiveStartsFraction (fun n => firstOddLanding u n = some u) N := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)

#print axioms reachesTargetBeforeLow_of_firstOddLanding
#print axioms odd_leaf_eq_of_common_predecessor
#print axioms finite_unit_inverse_weight_le_beforeLow

end CollatzConjecture
