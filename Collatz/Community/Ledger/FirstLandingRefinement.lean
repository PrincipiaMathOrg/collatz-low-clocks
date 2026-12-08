import Collatz.Community.Ledger.FirstLandingMass

/-!
# Exact refinement between two actual first-low-landing cutoffs
Only nesting of the two cutoff sets is used. All source sets are finite.
No landing-probability or convergence estimate is assumed.
-/

namespace CollatzConjecture.FirstLandingRefinement

open Function
open scoped BigOperators
open BasinPhaseAudit FirstLandingMass

attribute [local instance] Classical.propDecidable

theorem smallOdd_mono {Q R n : ℕ} (hQR : Q ≤ R) (hn : SmallOdd Q n) :
    SmallOdd R n :=
  ⟨hn.1, hn.2.trans hQR⟩

/-- Stop first at the larger threshold, then at the smaller threshold. -/
theorem firstSmallOdd_comp {Q R n z : ℕ} (hQR : Q ≤ R) :
    FirstSmallOdd Q n z ↔
      ∃ y, FirstSmallOdd R n y ∧ FirstSmallOdd Q y z := by
  constructor
  · rintro ⟨t, ht, hz, hbefore⟩
    have hex : ∃ i, SmallOdd R (shortcutStep^[i] n) :=
      ⟨t, ht.symm ▸ smallOdd_mono hQR hz⟩
    let i := Nat.find hex
    let y := shortcutStep^[i] n
    have hi : i ≤ t := Nat.find_min' hex (ht.symm ▸ smallOdd_mono hQR hz)
    refine ⟨y, ⟨i, rfl, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩, ?_⟩
    refine ⟨t - i, ?_, hz, ?_⟩
    · dsimp [y]
      rw [← iterate_add_apply, Nat.sub_add_cancel hi]
      exact ht
    · intro j hj
      dsimp [y]
      rw [← iterate_add_apply]
      exact hbefore (j + i) (by omega)
  · rintro ⟨y, ⟨i, hi, _, hbeforeR⟩, ⟨j, hj, hz, hbeforeQ⟩⟩
    refine ⟨j + i, ?_, hz, ?_⟩
    · rw [iterate_add_apply, hi, hj]
    · intro t ht
      by_cases hti : t < i
      · exact fun h => hbeforeR t hti (smallOdd_mono hQR h)
      · have hit : i ≤ t := by omega
        have hstate : shortcutStep^[t] n = shortcutStep^[t - i] y := by
          rw [← hi, ← iterate_add_apply, Nat.sub_add_cancel hit]
        rw [hstate]
        exact hbeforeQ (t - i) (by omega)

theorem hasLanding_mono {Q R n : ℕ} (hQR : Q ≤ R) :
    HasLanding Q n → HasLanding R n := by
  rintro ⟨z, hz⟩
  obtain ⟨y, hy, _⟩ := (firstSmallOdd_comp hQR).mp hz
  exact ⟨y, hy⟩

/-- Once the first upper label is fixed, lower-landing existence is a property of that label. -/
theorem hasLanding_at_first_landing_iff {Q R n y : ℕ}
    (hQR : Q ≤ R) (hny : FirstSmallOdd R n y) :
    HasLanding Q n ↔ HasLanding Q y := by
  constructor
  · rintro ⟨z, hnz⟩
    obtain ⟨y', hny', hyz⟩ := (firstSmallOdd_comp hQR).mp hnz
    have heq : y' = y := firstSmallOdd_unique hny' hny
    subst y'
    exact ⟨z, hyz⟩
  · rintro ⟨z, hyz⟩
    exact ⟨z, (firstSmallOdd_comp hQR).mpr ⟨y, hny, hyz⟩⟩

theorem failure_at_first_landing_iff {Q R n y : ℕ}
    (hQR : Q ≤ R) (hny : FirstSmallOdd R n y) :
    (¬HasLanding Q n) ↔ ¬HasLanding Q y :=
  not_congr (hasLanding_at_first_landing_iff hQR hny)

theorem lower_labels_iff {Q R n z : ℕ} (hQR : Q ≤ R) :
    (∃ y ∈ (Finset.range (R + 1)).filter (fun y => FirstSmallOdd Q y z),
      FirstSmallOdd R n y) ↔ FirstSmallOdd Q n z := by
  constructor
  · rintro ⟨y, hy, hny⟩
    exact (firstSmallOdd_comp hQR).mpr ⟨y, hny, (Finset.mem_filter.mp hy).2⟩
  · intro hnz
    obtain ⟨y, hny, hyz⟩ := (firstSmallOdd_comp hQR).mp hnz
    refine ⟨y, Finset.mem_filter.mpr ⟨?_, hyz⟩, hny⟩
    have hyR := (first_landing_small hny).2.2
    exact Finset.mem_range.mpr (by omega)

/-- Exact finite-source refinement of every lower landing atom. -/
theorem landingCount_refinement (S : Finset ℕ) {Q R : ℕ} (hQR : Q ≤ R) (z : ℕ) :
    landingCount S Q z =
      ∑ y ∈ Finset.range (R + 1),
        landingCount S R y * (if FirstSmallOdd Q y z then 1 else 0) := by
  classical
  let T := (Finset.range (R + 1)).filter (fun y => FirstSmallOdd Q y z)
  convert (sum_landingCount S T R).symm using 1
  · unfold landingCount
    congr 1
    ext n
    simp only [Finset.mem_filter, T]
    constructor
    · rintro ⟨hnS, hnz⟩
      obtain ⟨y, hny, hyz⟩ := (firstSmallOdd_comp hQR).mp hnz
      refine ⟨hnS, y, ⟨?_, hyz⟩, hny⟩
      have hyR := (first_landing_small hny).2.2
      exact Finset.mem_range.mpr (by omega)
    · rintro ⟨hnS, y, ⟨_, hyz⟩, hny⟩
      exact ⟨hnS, (firstSmallOdd_comp hQR).mpr ⟨y, hny, hyz⟩⟩
  · dsimp only [T]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : FirstSmallOdd Q y z <;> simp [hy]

theorem failed_lower_labels_iff {Q R n : ℕ} (hQR : Q ≤ R) :
    (∃ y ∈ (Finset.range (R + 1)).filter (fun y => ¬HasLanding Q y),
      FirstSmallOdd R n y) ↔ HasLanding R n ∧ ¬HasLanding Q n := by
  constructor
  · rintro ⟨y, hy, hny⟩
    refine ⟨⟨y, hny⟩, ?_⟩
    intro hQn
    exact (Finset.mem_filter.mp hy).2 ((hasLanding_at_first_landing_iff hQR hny).mp hQn)
  · rintro ⟨⟨y, hny⟩, hn⟩
    refine ⟨y, Finset.mem_filter.mpr ⟨?_, ?_⟩, hny⟩
    · have hyR := (first_landing_small hny).2.2
      exact Finset.mem_range.mpr (by omega)
    · exact fun hQy => hn ((hasLanding_at_first_landing_iff hQR hny).mpr hQy)

/-- Upper failures and upper cells failing at the lower cutoff partition lower failures. -/
theorem failureCount_refinement (S : Finset ℕ) {Q R : ℕ} (hQR : Q ≤ R) :
    failureCount S Q = failureCount S R +
      ∑ y ∈ Finset.range (R + 1),
        landingCount S R y * (if ¬HasLanding Q y then 1 else 0) := by
  classical
  have hsum :
      (∑ y ∈ Finset.range (R + 1),
        landingCount S R y * (if ¬HasLanding Q y then 1 else 0)) =
      (S.filter fun n => HasLanding R n ∧ ¬HasLanding Q n).card := by
    let T := (Finset.range (R + 1)).filter (fun y => ¬HasLanding Q y)
    convert sum_landingCount S T R using 1
    · dsimp only [T]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : HasLanding Q y <;> simp [hy]
    · congr 1
      ext n
      simp only [Finset.mem_filter, T]
      constructor
      · rintro ⟨hnS, ⟨y, hny⟩, hnQ⟩
        refine ⟨hnS, y, ⟨?_, ?_⟩, hny⟩
        · have hyR := (first_landing_small hny).2.2
          exact Finset.mem_range.mpr (by omega)
        · exact fun hyQ => hnQ ((hasLanding_at_first_landing_iff hQR hny).mpr hyQ)
      · rintro ⟨hnS, y, ⟨_, hyQ⟩, hny⟩
        refine ⟨hnS, ⟨y, hny⟩, ?_⟩
        exact fun hnQ => hyQ ((hasLanding_at_first_landing_iff hQR hny).mp hnQ)
  rw [hsum]
  unfold failureCount
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := S.filter fun n => ¬HasLanding Q n) (fun n => HasLanding R n)
  have heq :
      ((S.filter fun n => ¬HasLanding Q n).filter fun n => HasLanding R n) =
      S.filter (fun n => HasLanding R n ∧ ¬HasLanding Q n) := by
    ext n
    simp only [Finset.mem_filter]
    tauto
  have heq' :
      ((S.filter fun n => ¬HasLanding Q n).filter fun n => ¬HasLanding R n) =
      S.filter (fun n => ¬HasLanding R n) := by
    ext n
    simp only [Finset.mem_filter]
    constructor
    · tauto
    · rintro ⟨hnS, hnR⟩
      exact ⟨⟨hnS, fun hnQ => hnR (hasLanding_mono hQR hnQ)⟩, hnR⟩
  rw [heq, heq'] at hsplit
  omega

/-- Enlarging the landing cutoff can only reduce the finite failure count. -/
theorem failureCount_antitone (S : Finset ℕ) {Q R : ℕ} (hQR : Q ≤ R) :
    failureCount S R ≤ failureCount S Q := by
  rw [failureCount_refinement S hQR]
  omega

end CollatzConjecture.FirstLandingRefinement
