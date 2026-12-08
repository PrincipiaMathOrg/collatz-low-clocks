import Collatz.Community.Ledger.BasinPhaseAudit
import Collatz.Ledger.BasinDensityBridge
import Collatz.Community.Ledger.FiniteConvergence6725

/-!
# Exact finite first-low-landing basin mass
The labels below are actual first shortcut landings. No estimate for their
distribution, and no analytic convergence assertion, is assumed or proved.
-/

namespace CollatzConjecture.FirstLandingMass

open scoped BigOperators
open BasinPhaseAudit

attribute [local instance] Classical.propDecidable

def HasLanding (R n : ℕ) : Prop := ∃ y, FirstSmallOdd R n y

noncomputable def landingCount (S : Finset ℕ) (R y : ℕ) : ℕ := by
  classical
  exact (S.filter fun n => FirstSmallOdd R n y).card

noncomputable def failureCount (S : Finset ℕ) (R : ℕ) : ℕ := by
  classical
  exact (S.filter fun n => ¬HasLanding R n).card

noncomputable def goodCount (S : Finset ℕ) : ℕ := by
  classical
  exact (S.filter ReachesOne).card

noncomputable def badCount (S : Finset ℕ) : ℕ := by
  classical
  exact (S.filter fun n => ¬ReachesOne n).card

theorem reachesOne_iff_shortcut_iterate (k n : ℕ) :
    ReachesOne (shortcutStep^[k] n) ↔ ReachesOne n := by
  obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate k n
  rw [← hj]
  exact reachesOne_iff_iterate j n

theorem first_landing_status {R n y : ℕ} (h : FirstSmallOdd R n y) :
    ReachesOne y ↔ ReachesOne n := by
  obtain ⟨k, hk, _, _⟩ := h
  rw [← hk]
  exact reachesOne_iff_shortcut_iterate k n

theorem first_landing_small {R n y : ℕ} (h : FirstSmallOdd R n y) :
    0 < y ∧ y % 2 = 1 ∧ y ≤ R := by
  obtain ⟨_, _, hs, _⟩ := h
  dsimp [SmallOdd] at hs
  omega

theorem hasLanding_iff (R n : ℕ) :
    HasLanding R n ↔ ∃ k, SmallOdd R (shortcutStep^[k] n) := by
  constructor
  · rintro ⟨y, k, hk, hs, _⟩
    exact ⟨k, hk ▸ hs⟩
  · intro h
    exact ⟨shortcutStep^[Nat.find h] n, Nat.find h, rfl,
      Nat.find_spec h, fun j hj => Nat.find_min h hj⟩

theorem hasLanding_of_reachesOne {R n : ℕ} (hR : 1 ≤ R)
    (hn : ReachesOne n) : HasLanding R n := by
  apply (hasLanding_iff R n).mpr
  obtain ⟨k, hk⟩ := (reachesOne_iff_shortcut n).mp hn
  refine ⟨k, ?_⟩
  rw [hk]
  exact ⟨by decide, hR⟩

theorem failure_not_reachesOne {R n : ℕ} (hR : 1 ≤ R)
    (hn : ¬HasLanding R n) : ¬ReachesOne n :=
  fun h => hn (hasLanding_of_reachesOne hR h)

/-- A finite collection of label fibres counts exactly its labelled sources. -/
theorem sum_landingCount (S T : Finset ℕ) (R : ℕ) :
    (∑ y ∈ T, landingCount S R y) =
      (S.filter fun n => ∃ y ∈ T, FirstSmallOdd R n y).card := by
  classical
  calc
    _ = ∑ y ∈ T, ∑ n ∈ S, if FirstSmallOdd R n y then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      simp [landingCount]
    _ = ∑ n ∈ S, ∑ y ∈ T, if FirstSmallOdd R n y then 1 else 0 :=
      Finset.sum_comm
    _ = ∑ n ∈ S, if (∃ y ∈ T, FirstSmallOdd R n y) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro n _
      by_cases h : ∃ y ∈ T, FirstSmallOdd R n y
      · rw [ite_eq_left h]
        obtain ⟨y, hyT, hny⟩ := h
        calc
          _ = if FirstSmallOdd R n y then 1 else 0 := by
            apply Finset.sum_eq_single y
            · intro z _ hzy
              exact ite_eq_right (fun hnz => hzy (firstSmallOdd_unique hnz hny))
            · intro hy
              exact (hy hyT).elim
          _ = 1 := ite_eq_left hny
      · rw [ite_eq_right h]
        apply Finset.sum_eq_zero
        intro y hy
        exact ite_eq_right (fun hny => h ⟨y, hy, hny⟩)
    _ = _ := by simp

theorem bounded_labels_iff (R n : ℕ) :
    (∃ y ∈ Finset.range (R + 1), FirstSmallOdd R n y) ↔ HasLanding R n := by
  constructor
  · rintro ⟨y, _, hy⟩
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, Finset.mem_range.mpr (by
      have := (first_landing_small hy).2.2
      omega), hy⟩

theorem total_count (S : Finset ℕ) (R : ℕ) :
    S.card = failureCount S R + ∑ y ∈ Finset.range (R + 1), landingCount S R y := by
  classical
  rw [sum_landingCount]
  simp_rw [bounded_labels_iff]
  unfold failureCount
  have h := Finset.card_filter_add_card_filter_not
    (s := S) (fun n => HasLanding R n)
  omega

theorem good_labels_iff {R n : ℕ} (hR : 1 ≤ R) :
    (∃ y ∈ (Finset.range (R + 1)).filter ReachesOne,
      FirstSmallOdd R n y) ↔ ReachesOne n := by
  classical
  constructor
  · rintro ⟨y, hy, hny⟩
    exact (first_landing_status hny).mp (Finset.mem_filter.mp hy).2
  · intro hn
    obtain ⟨y, hny⟩ := hasLanding_of_reachesOne hR hn
    refine ⟨y, Finset.mem_filter.mpr ⟨?_, (first_landing_status hny).mpr hn⟩, hny⟩
    exact Finset.mem_range.mpr (by
      have := (first_landing_small hny).2.2
      omega)

theorem bad_labels_iff (R n : ℕ) :
    (∃ y ∈ (Finset.range (R + 1)).filter (fun y => ¬ReachesOne y),
      FirstSmallOdd R n y) ↔ HasLanding R n ∧ ¬ReachesOne n := by
  classical
  constructor
  · rintro ⟨y, hy, hny⟩
    exact ⟨⟨y, hny⟩, fun hn =>
      (Finset.mem_filter.mp hy).2 ((first_landing_status hny).mpr hn)⟩
  · rintro ⟨⟨y, hny⟩, hn⟩
    refine ⟨y, Finset.mem_filter.mpr ⟨?_, ?_⟩, hny⟩
    · exact Finset.mem_range.mpr (by
        have := (first_landing_small hny).2.2
        omega)
    · exact fun hy => hn ((first_landing_status hny).mp hy)

theorem good_count (S : Finset ℕ) {R : ℕ} (hR : 1 ≤ R) :
    goodCount S =
      ∑ y ∈ (Finset.range (R + 1)).filter ReachesOne, landingCount S R y := by
  classical
  rw [sum_landingCount]
  simp_rw [good_labels_iff hR]
  rfl

theorem bad_count (S : Finset ℕ) {R : ℕ} (hR : 1 ≤ R) :
    badCount S = failureCount S R +
      ∑ y ∈ (Finset.range (R + 1)).filter (fun y => ¬ReachesOne y),
        landingCount S R y := by
  classical
  rw [sum_landingCount]
  simp_rw [bad_labels_iff]
  unfold badCount failureCount
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := S.filter fun n => ¬ReachesOne n) (fun n => HasLanding R n)
  have heq :
      ((S.filter fun n => ¬ReachesOne n).filter fun n => HasLanding R n) =
        S.filter (fun n => HasLanding R n ∧ ¬ReachesOne n) := by
    ext n
    simp only [Finset.mem_filter]
    tauto
  have heq' :
      ((S.filter fun n => ¬ReachesOne n).filter fun n => ¬HasLanding R n) =
        S.filter (fun n => ¬HasLanding R n) := by
    ext n
    simp only [Finset.mem_filter]
    constructor
    · tauto
    · rintro ⟨hnS, hn⟩
      exact ⟨⟨hnS, failure_not_reachesOne hR hn⟩, hn⟩
  rw [heq, heq'] at hsplit
  omega

theorem reachesOne_iff_hasLanding_of_certified {R : ℕ} (hR : 1 ≤ R)
    (hcert : ∀ y, 0 < y → y % 2 = 1 → y ≤ R → ReachesOne y) (n : ℕ) :
    ReachesOne n ↔ HasLanding R n := by
  constructor
  · exact hasLanding_of_reachesOne hR
  · rintro ⟨y, hny⟩
    obtain ⟨hy0, hyodd, hyR⟩ := first_landing_small hny
    exact (first_landing_status hny).mp (hcert y hy0 hyodd hyR)

theorem bad_count_eq_failure_of_certified (S : Finset ℕ) {R : ℕ} (hR : 1 ≤ R)
    (hcert : ∀ y, 0 < y → y % 2 = 1 → y ≤ R → ReachesOne y) :
    badCount S = failureCount S R := by
  classical
  unfold badCount failureCount
  congr 1
  ext n
  simp only [Finset.mem_filter]
  rw [reachesOne_iff_hasLanding_of_certified hR hcert]

/-- Every nonconvergent source avoids all odd states up to any certified cutoff. -/
theorem reachesOne_iff_hasLanding_le_6725 {R : ℕ} (hR : 1 ≤ R)
    (hB : R ≤ 6725) (n : ℕ) : ReachesOne n ↔ HasLanding R n :=
  reachesOne_iff_hasLanding_of_certified hR
    (fun y hy _ hyR => FiniteConvergence6725.reachesOne_le_6725 y hy (hyR.trans hB)) n

/-- A direct specialization using the published finite convergence certificate. -/
theorem bad_count_eq_failure_le_6725 (S : Finset ℕ) {R : ℕ}
    (hR : 1 ≤ R) (hB : R ≤ 6725) : badCount S = failureCount S R :=
  bad_count_eq_failure_of_certified S hR
    (fun y hy _ hyR => FiniteConvergence6725.reachesOne_le_6725 y hy (hyR.trans hB))

#print axioms reachesOne_iff_shortcut_iterate
#print axioms hasLanding_of_reachesOne
#print axioms sum_landingCount
#print axioms total_count
#print axioms good_count
#print axioms bad_count
#print axioms bad_count_eq_failure_of_certified
#print axioms bad_count_eq_failure_le_6725

end CollatzConjecture.FirstLandingMass
