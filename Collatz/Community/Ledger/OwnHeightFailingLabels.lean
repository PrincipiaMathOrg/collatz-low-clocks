import Collatz.Community.Ledger.JointFourfoldFailure

/-! # The joint failed-landing fraction of one arm as own-height cells of failing labels

For odd `p ≤ z` with `z` odd and a cutoff `M ≤ z`, a start fails to land at `M`,
reaches `z` and misses `p` exactly when its first odd landing at cutoff `z` is
a label with those same three properties. For a full alternate arm of an
unbounded orbit whose tail stays above `M`, this expresses the joint
failed-landing fraction of that single arm, plus its two entry starts, as the
sum of the first-landing cells at cutoff `z` over the own-height bypass labels
whose own orbit never lands at `M`.
-/

namespace CollatzConjecture
namespace JointFourfoldFailure

open Filter Function

private theorem mem_failLabels {M x y a : ℕ} :
    a ∈ bypassLandingLabels M x y ↔
      a ≤ M ∧ Odd a ∧ reachesTarget y a ∧ ¬reachesTarget x a := by
  classical
  simp [bypassLandingLabels]

private theorem st_even {x : ℕ} (h : Even x) : collatzStep x = x/2 := by
  unfold collatzStep
  rw [ite_eq_left h]

private theorem st_odd {x : ℕ} (h : Odd x) : collatzStep x = 3*x+1 := by
  unfold collatzStep
  rw [ite_eq_right (Nat.not_even_iff_odd.mpr h)]

private theorem st_double (x : ℕ) : collatzStep (2*x) = x := by
  rw [st_even (even_two_mul x)]
  omega

private theorem st_four (z : ℕ) : collatzStep^[2] (4*z) = z := by
  have h4 : collatzStep (4*z) = 2*z := by
    rw [show 4*z = 2*(2*z) by omega]
    exact st_double (2*z)
  show collatzStep (collatzStep (4*z)) = z
  rw [h4, st_double]

private theorem edge_eq2 {r i : ℕ} (hp : Odd (collatzStep^[i] r)) :
    3 * collatzStep^[i] r + 1 = 2 * collatzStep^[i+2] r := by
  have hnext : collatzStep^[i+1] r = 3 * collatzStep^[i] r + 1 := by
    rw [iterate_succ_apply', st_odd hp]
  have heven : Even (collatzStep^[i+1] r) := by
    rw [hnext]
    obtain ⟨k, hk⟩ := hp
    exact ⟨3*k+2, by omega⟩
  have hnext₂ : collatzStep^[i+2] r = collatzStep^[i+1] r / 2 := by
    rw [show i+2 = (i+1)+1 from rfl, iterate_succ_apply', st_even heven]
  obtain ⟨k, hk⟩ := heven
  omega

private theorem tail_nonper2 {r : ℕ} (hescape : ∀ B, ∃ j, B < collatzStep^[j] r) (i : ℕ)
    (k : ℕ) (hk : k > 0) : collatzStep^[k] (collatzStep^[i] r) ≠ collatzStep^[i] r := by
  intro hret
  rw [← iterate_add_apply] at hret
  obtain ⟨B, hB⟩ := orbit_bounded_of_repeat (show i < k+i by omega) hret.symm
  obtain ⟨j, hj⟩ := hescape B
  exact (not_lt_of_ge (hB j)) hj

private theorem frac_or_of_disjoint {P Q : ℕ → Prop} (h : ∀ n, P n → ¬Q n) (N : ℕ) :
    positiveStartsFraction (fun n => P n ∨ Q n) N =
      positiveStartsFraction P N + positiveStartsFraction Q N := by
  rw [positiveStartsFraction_inter_add_inter_not (fun n => P n ∨ Q n) P N]
  congr 1
  · exact le_antisymm (positiveStartsFraction_mono (fun n hn => hn.2) N)
      (positiveStartsFraction_mono (fun n hn => ⟨Or.inl hn, hn⟩) N)
  · exact le_antisymm (positiveStartsFraction_mono (fun n hn => hn.1.resolve_left hn.2) N)
      (positiveStartsFraction_mono (fun n hn => ⟨Or.inr hn, fun hp => h n hp hn⟩) N)

/-- A failed landing is inherited by every later state of the orbit. -/
theorem firstOddLanding_none_of_reaches {M n a : ℕ} (hreach : reachesTarget a n)
    (h : firstOddLanding M n = none) : firstOddLanding M a = none := by
  rw [firstOddLanding_eq_none_iff] at h ⊢
  obtain ⟨t, ht⟩ := hreach
  intro s ho
  have hlt := h (s + t) (by rw [iterate_add_apply, ht]; exact ho)
  rwa [iterate_add_apply, ht] at hlt

/-- **Own-height landing with a failure cutoff.** For odd `p ≤ z`, `z` odd and
`M ≤ z`: a start fails to land at `M`, reaches `z` and misses `p` exactly when
its first odd landing at cutoff `z` is a label that fails to land at `M`,
reaches `z` and misses `p`. -/
theorem failing_bypass_iff_ownHeight_failing_label {p z M n : ℕ} (hp : Odd p) (hz : Odd z)
    (hpz : p ≤ z) (hM : M ≤ z) :
    (firstOddLanding M n = none ∧ reachesTarget z n ∧ ¬reachesTarget p n) ↔
      ∃ a, firstOddLanding z n = some a ∧ firstOddLanding M a = none ∧
        reachesTarget z a ∧ ¬reachesTarget p a := by
  constructor
  · rintro ⟨hfail, hreach, hmiss⟩
    obtain ⟨a, ha, haz, hap⟩ := (bypass_iff_ownHeight_landing hp hz hpz).mp ⟨hreach, hmiss⟩
    exact ⟨a, ha, firstOddLanding_none_of_reaches (firstOddLanding_some_spec ha).2.2 hfail,
      haz, hap⟩
  · rintro ⟨a, ha, hafail, haz, hap⟩
    obtain ⟨hreach, hmiss⟩ := (bypass_iff_ownHeight_landing hp hz hpz).mpr ⟨a, ha, haz, hap⟩
    refine ⟨?_, hreach, hmiss⟩
    obtain ⟨t, ht, _, _, hmin⟩ := firstOddLanding_eq_some_iff.mp ha
    rw [firstOddLanding_eq_none_iff] at hafail ⊢
    intro s ho
    rcases lt_or_ge s t with hst | hts
    · by_contra hle
      exact hmin s hst ⟨(not_lt.mp hle).trans hM, ho⟩
    · have hs : collatzStep^[s] n = collatzStep^[s - t] a := by
        rw [← ht, ← iterate_add_apply, Nat.sub_add_cancel hts]
      rw [hs] at ho ⊢
      exact hafail (s - t) ho

/-- The failing part of a full alternate arm, plus the two entry starts, is the
sum of the own-height cells over the failing bypass labels. -/
theorem failing_arm_add_entry_eq_sum_failing_cells {p z M : ℕ} (hp : Odd p) (hzo : Odd z)
    (hpz : 3 * p + 1 = 2 * z) (hnon : ∀ k > 0, collatzStep^[k] z ≠ z)
    (hhigh : ∀ t, M < collatzStep^[t] z) (N : ℕ) :
    positiveStartsFraction (fun n => firstOddLanding M n = none ∧ reachesTarget (4 * z) n) N +
        positiveStartsFraction (fun n => n = z ∨ n = 2 * z) N =
      ∑ a ∈ (bypassLandingLabels z p z).filter (fun a => firstOddLanding M a = none),
        positiveStartsFraction (fun n => firstOddLanding z n = some a) N := by
  have hMz : M < z := by simpa using hhigh 0
  have hM : M ≤ z := hMz.le
  have hpz' : p ≤ z := by omega
  have hzfail : firstOddLanding M z = none := by
    rw [firstOddLanding_eq_none_iff]
    exact fun t _ => hhigh t
  have h2zfail : firstOddLanding M (2 * z) = none := by
    rw [firstOddLanding_eq_none_iff]
    intro t _
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0
      simpa using (by omega : M < 2 * z)
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      rw [iterate_succ_apply, st_double]
      exact hhigh s
  have hQ : ∀ n, (firstOddLanding M n = none ∧ reachesTarget z n ∧ ¬reachesTarget p n) ↔
      ((firstOddLanding M n = none ∧ reachesTarget (4 * z) n) ∨ (n = z ∨ n = 2 * z)) := by
    intro n
    constructor
    · rintro ⟨hf, hr, hm⟩
      rcases (ordinary_bypass_iff_fourfold_branch_or_entry hp hzo hpz hnon).1 ⟨hr, hm⟩ with h | h
      · exact Or.inl ⟨hf, h⟩
      · exact Or.inr h
    · rintro (⟨hf, harm⟩ | hent)
      · obtain ⟨hr, hm⟩ :=
          (ordinary_bypass_iff_fourfold_branch_or_entry hp hzo hpz hnon).2 (Or.inl harm)
        exact ⟨hf, hr, hm⟩
      · obtain ⟨hr, hm⟩ :=
          (ordinary_bypass_iff_fourfold_branch_or_entry hp hzo hpz hnon).2 (Or.inr hent)
        refine ⟨?_, hr, hm⟩
        rcases hent with h | h
        · rw [h]
          exact hzfail
        · rw [h]
          exact h2zfail
  have hdisj : ∀ n, (firstOddLanding M n = none ∧ reachesTarget (4 * z) n) →
      ¬(n = z ∨ n = 2 * z) := by
    rintro n ⟨_, j, hj⟩ (h | h)
    · rw [h] at hj
      exact hnon (2 + j) (by omega) (by rw [iterate_add_apply, hj, st_four])
    · rw [h] at hj
      have h1 : collatzStep^[2 + j] (2 * z) = z := by rw [iterate_add_apply, hj, st_four]
      have h2 : collatzStep^[2 + j] (2 * z) = collatzStep^[1 + j] z := by
        rw [show 2 + j = (1 + j) + 1 by omega, iterate_succ_apply, st_double]
      exact hnon (1 + j) (by omega) (by rw [← h2, h1])
  have h1 : positiveStartsFraction
      (fun n => firstOddLanding M n = none ∧ reachesTarget z n ∧ ¬reachesTarget p n) N =
      positiveStartsFraction (fun n => (firstOddLanding M n = none ∧ reachesTarget (4 * z) n) ∨
        (n = z ∨ n = 2 * z)) N :=
    le_antisymm (positiveStartsFraction_mono (fun n => (hQ n).mp) N)
      (positiveStartsFraction_mono (fun n => (hQ n).mpr) N)
  have h2 := frac_or_of_disjoint hdisj N
  have h3 : positiveStartsFraction
      (fun n => firstOddLanding M n = none ∧ reachesTarget z n ∧ ¬reachesTarget p n) N =
      ∑ a ∈ (bypassLandingLabels z p z).filter (fun a => firstOddLanding M a = none),
        positiveStartsFraction (fun n => firstOddLanding z n = some a) N := by
    apply le_antisymm
    · refine (positiveStartsFraction_mono (Q := fun n => ∃ a ∈ (bypassLandingLabels z p z).filter
        (fun a => firstOddLanding M a = none), firstOddLanding z n = some a)
        (fun n hn => ?_) N).trans
        (positiveStartsFraction_exists_le_sum _ (fun a n => firstOddLanding z n = some a) N)
      obtain ⟨a, ha, haf, haz, hap⟩ :=
        (failing_bypass_iff_ownHeight_failing_label hp hzo hpz' hM).mp hn
      exact ⟨a, Finset.mem_filter.mpr ⟨mem_failLabels.mpr
        ⟨(firstOddLanding_some_spec ha).1, (firstOddLanding_some_spec ha).2.1, haz, hap⟩, haf⟩, ha⟩
    · apply sum_firstOddLandingFractions_le
      intro n a ha hn
      exact (failing_bypass_iff_ownHeight_failing_label hp hzo hpz' hM).mpr
        ⟨a, hn, (Finset.mem_filter.mp ha).2, (mem_failLabels.mp (Finset.mem_filter.mp ha).1).2.2⟩
  linarith only [h1, h2, h3]

/-- **One arm of an unbounded orbit.** If the tail beyond `z = collatzStep^[i+2] r`
stays above `M`, the joint failed-landing fraction of the single arm `4z`, plus
its two entry starts, equals the sum of the first-landing cells at cutoff `z`
over the own-height bypass labels that themselves fail to land at `M`. -/
theorem jointArmFailure_singleton_add_entry_eq_sum_failing_cells {r M i : ℕ}
    (hescape : ∀ B, ∃ j, B < collatzStep^[j] r)
    (hp : Odd (collatzStep^[i] r)) (hz : Odd (collatzStep^[i+2] r))
    (hhigh : ∀ t, M < collatzStep^[t] (collatzStep^[i+2] r)) (N : ℕ) :
    positiveStartsFraction (jointArmFailure r M {i}) N +
        positiveStartsFraction
          (fun n => n = collatzStep^[i+2] r ∨ n = 2 * collatzStep^[i+2] r) N =
      ∑ a ∈ (bypassLandingLabels (collatzStep^[i+2] r) (collatzStep^[i] r)
          (collatzStep^[i+2] r)).filter (fun a => firstOddLanding M a = none),
        positiveStartsFraction
          (fun n => firstOddLanding (collatzStep^[i+2] r) n = some a) N := by
  have hJ : positiveStartsFraction (jointArmFailure r M {i}) N =
      positiveStartsFraction (fun n => firstOddLanding M n = none ∧
        reachesTarget (4 * collatzStep^[i+2] r) n) N := by
    apply le_antisymm
    · apply positiveStartsFraction_mono
      rintro n ⟨hf, j, hj, hA⟩
      rw [Finset.mem_singleton.mp hj] at hA
      exact ⟨hf, hA⟩
    · apply positiveStartsFraction_mono
      rintro n ⟨hf, hA⟩
      exact ⟨hf, i, Finset.mem_singleton_self i, hA⟩
  rw [hJ]
  exact failing_arm_add_entry_eq_sum_failing_cells hp hz (edge_eq2 hp)
    (tail_nonper2 hescape (i+2)) hhigh N

end JointFourfoldFailure
end CollatzConjecture
