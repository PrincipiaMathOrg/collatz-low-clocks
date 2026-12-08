import Collatz.Ledger.ExitBypassLanding

/-! # Counting stages carrying a substantial last-exit gain -/

namespace CollatzConjecture

open Function

/-- Gains from distinct legs of a nested chain have disjoint source sets. -/
theorem nestedExitBypass_index_eq {z : ℕ → ℕ}
    (hOrder : ∀ i j, i ≤ j → reachesTarget (z j) (z i))
    {i j n : ℕ} (hi : reachesTarget (z (i+1)) n ∧ ¬reachesTarget (z i) n)
    (hj : reachesTarget (z (j+1)) n ∧ ¬reachesTarget (z j) n) : i = j := by
  have hnot {u v : ℕ} (huv : u < v)
      (hu : reachesTarget (z (u+1)) n) (hv : ¬reachesTarget (z v) n) : False := by
    obtain ⟨s, hs⟩ := hu
    obtain ⟨t, ht⟩ := hOrder (u+1) v (Nat.succ_le_of_lt huv)
    exact hv ⟨t+s, by rwa [iterate_add_apply, hs]⟩
  rcases lt_trichotomy i j with hij | he | hji
  · exact (hnot hij hi.1 hj.2).elim
  · exact he
  · exact (hnot hji hj.1 hi.2).elim

/-- Over any finite collection of last-exit legs, stages with gain at least
`ε` either have a successful low label or collectively use the same
failed-landing mass. -/
theorem card_largeExitGains_le_nonemptyLabels_add_failure {M N : ℕ}
    (z : ℕ → ℕ) (F : Finset ℕ) {ε : ℝ} (hε : 0 < ε)
    (hOrder : ∀ i j, i ≤ j → reachesTarget (z j) (z i))
    (hStep : ∀ k ∈ F, ∃ t > 0, collatzStep^[t] (z k) = z (k+1))
    (hTail : ∀ k ∈ F, ∀ t > 0, M < collatzStep^[t] (z k)) :
    ((F.filter fun k => ε ≤ predecessorFraction (z (k+1)) N -
      predecessorFraction (z k) N).card : ℝ) ≤
      ((F.filter fun k => (bypassLandingLabels M (z k) (z (k+1))).Nonempty).card : ℝ) +
      positiveStartsFraction (fun n => firstOddLanding M n = none) N / ε := by
  classical
  let H := F.filter fun k => ε ≤ predecessorFraction (z (k+1)) N - predecessorFraction (z k) N
  let Q := fun k => (bypassLandingLabels M (z k) (z (k+1))).Nonempty
  let L := H.filter Q
  let U := H.filter fun k => ¬Q k
  let B := fun k n => reachesTarget (z (k+1)) n ∧ ¬reachesTarget (z k) n
  have hfail (n k : ℕ) (hk : k ∈ U) (hn : B k n) : firstOddLanding M n = none := by
    obtain ⟨hkH, hkL⟩ := Finset.mem_filter.mp hk
    have hkF := (Finset.mem_filter.mp hkH).1
    obtain ⟨t, ht, he⟩ := hStep k hkF
    cases hl : firstOddLanding M n with
    | none => rfl
    | some a =>
      have ha := (firstOddLanding_mem_bypassLandingLabels_iff he ht (hTail k hkF) hl).mpr hn
      exact (hkL ⟨a, ha⟩).elim
  have hsum := sum_positiveStartsFractions_le_of_disjoint (N := N) U B
    (fun n => firstOddLanding M n = none) hfail
    (fun _ _ _ _ _ hi hj => nestedExitBypass_index_eq hOrder hi hj)
  have hlarge : ε * (U.card : ℝ) ≤ positiveStartsFraction (fun n => firstOddLanding M n = none) N := by
    calc
      _ = ∑ _k ∈ U, ε := by simp [mul_comm]
      _ ≤ ∑ k ∈ U, positiveStartsFraction (B k) N := by
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨hkF, hgain⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hk).1
        rw [← predecessorFraction_sub_eq_addedPredecessors (hOrder k (k+1) (Nat.le_succ k)) N]
        exact hgain
      _ ≤ _ := hsum
  have hsmall : (L.card : ℝ) ≤ ((F.filter Q).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (s := L) (t := F.filter Q) (by
      intro k hk
      obtain ⟨hkH, hkQ⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hkH).1, hkQ⟩)
  have hpartition : (L.card : ℝ) + U.card = H.card := by
    have he : L.card + U.card = H.card := Finset.card_filter_add_card_filter_not Q
    exact_mod_cast he
  have hu := (le_div_iff₀ hε).2 (by simpa only [mul_comm] using hlarge)
  change (H.card : ℝ) ≤ ((F.filter Q).card : ℝ) + _
  linarith only [hpartition, hsmall, hu]

/-- A low label is allocated to at most one stage, so the number of stages
with a nonempty low-label set is at most the size of the cutoff. -/
theorem card_nonemptyExitBypassLabels_le {M : ℕ} (z : ℕ → ℕ) (F : Finset ℕ)
    (hOrder : ∀ i j, i ≤ j → reachesTarget (z j) (z i)) :
    (F.filter fun k => (bypassLandingLabels M (z k) (z (k+1))).Nonempty).card ≤ M + 1 := by
  classical
  let S := fun k => bypassLandingLabels M (z k) (z (k+1))
  let Q := fun k => (S k).Nonempty
  let choice (k : ℕ) := if h : Q k then (S k).min' h else 0
  have hmem (k : ℕ) (hk : k ∈ F.filter Q) : choice k ∈ S k := by
    have hQ := (Finset.mem_filter.mp hk).2
    simp only [choice, dite_eq_left hQ]
    exact Finset.min'_mem _ _
  have hp (k : ℕ) (hk : k ∈ F.filter Q) :
      choice k ≤ M ∧ reachesTarget (z (k+1)) (choice k) ∧ ¬reachesTarget (z k) (choice k) := by
    have hm := Finset.mem_filter.mp (hmem k hk)
    exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1), hm.2.2⟩
  rw [← Finset.card_range (M+1)]
  apply Finset.card_le_card_of_injOn choice
  · intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hp k hk).1)
  · intro i hi j hj he
    exact nestedExitBypass_index_eq hOrder (hp i hi).2
      (by simpa only [he] using (hp j hj).2)

/-- With the same low cutoff for all the legs, the mass of failed landings
is charged once across all stages, and the successful labels cost at most
one stage per available label. -/
theorem card_largeExitGains_le_cutoff_add_failure {M N : ℕ}
    (z : ℕ → ℕ) (F : Finset ℕ) {ε : ℝ} (hε : 0 < ε)
    (hOrder : ∀ i j, i ≤ j → reachesTarget (z j) (z i))
    (hStep : ∀ k ∈ F, ∃ t > 0, collatzStep^[t] (z k) = z (k+1))
    (hTail : ∀ k ∈ F, ∀ t > 0, M < collatzStep^[t] (z k)) :
    ((F.filter fun k => ε ≤ predecessorFraction (z (k+1)) N -
      predecessorFraction (z k) N).card : ℝ) ≤
      (M : ℝ) + 1 + positiveStartsFraction (fun n => firstOddLanding M n = none) N / ε := by
  apply (card_largeExitGains_le_nonemptyLabels_add_failure z F hε hOrder hStep hTail).trans
  have hcard := card_nonemptyExitBypassLabels_le (M := M) z F hOrder
  gcongr
  exact_mod_cast hcard

end CollatzConjecture
