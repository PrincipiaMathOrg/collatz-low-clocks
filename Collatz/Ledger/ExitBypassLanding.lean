import Collatz.Ledger.ExitAttachment

/-! # The unfiltered mass of new last-exit branches on low landing labels -/

namespace CollatzConjecture

open Filter Function

/-- A successful low landing precedes every hit to a target whose positive
future stays above the cutoff, even when the target itself is high. -/
theorem reachesTarget_iff_from_firstOddLanding_of_tail_above {M n a x : ℕ}
    (ha : firstOddLanding M n = some a)
    (hx : ∀ j > 0, M < collatzStep^[j] x) :
    reachesTarget x n ↔ reachesTarget x a := by
  classical
  by_cases h : ∃ i, collatzStep^[i] n ≤ M ∧ Odd (collatzStep^[i] n)
  · have ha' : collatzStep^[Nat.find h] n = a := by simpa [firstOddLanding, h] using ha
    refine ⟨?_, reachesTarget_of_firstOddLanding ha⟩
    rintro ⟨i, hi⟩
    have hle : Nat.find h ≤ i := by
      by_contra! hlt
      have hhigh := hx (Nat.find h - i) (by omega)
      rw [← hi, ← iterate_add_apply, Nat.sub_add_cancel hlt.le] at hhigh
      exact (not_lt_of_ge (Nat.find_spec h).1) hhigh
    exact ⟨i - Nat.find h, by rw [← ha', ← iterate_add_apply, Nat.sub_add_cancel hle, hi]⟩
  · simp [firstOddLanding, h] at ha

/-- Low labels whose actual continuations visit the later target and miss
the earlier one. The cutoff can be much lower than either target. -/
noncomputable def bypassLandingLabels (M x y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (M + 1)).filter
    (fun a => Odd a ∧ reachesTarget y a ∧ ¬reachesTarget x a)

private theorem mem_bypassLandingLabels {M x y a : ℕ} :
    a ∈ bypassLandingLabels M x y ↔ a ≤ M ∧ Odd a ∧ reachesTarget y a ∧ ¬reachesTarget x a := by
  classical
  simp [bypassLandingLabels]

/-- On a successful first low landing, the original start and its label
agree on whether they belong to the new predecessor cohort. -/
theorem firstOddLanding_mem_bypassLandingLabels_iff {M x y n a j : ℕ}
    (hxy : collatzStep^[j] x = y) (hj : 0 < j)
    (hx : ∀ t > 0, M < collatzStep^[t] x)
    (ha : firstOddLanding M n = some a) :
    a ∈ bypassLandingLabels M x y ↔ reachesTarget y n ∧ ¬reachesTarget x n := by
  have hy (t : ℕ) : M < collatzStep^[t] y := by
    rw [← hxy, ← iterate_add_apply]
    exact hx (t+j) (by omega)
  have hl := firstOddLanding_some_spec ha
  rw [mem_bypassLandingLabels,
    ← reachesTarget_iff_from_firstOddLanding_of_tail_above ha (fun t _ => hy t),
    ← reachesTarget_iff_from_firstOddLanding_of_tail_above ha hx]
  simp only [hl.1, hl.2.1, true_and]

/-- All the gain between nested targets on a last-exit leg is accounted
for by low labels and a single no-landing event, on every finite sample. -/
theorem predecessorFraction_gain_eq_bypassLandings_add_failure {M x y j : ℕ}
    (hxy : collatzStep^[j] x = y) (hj : 0 < j)
    (hx : ∀ t > 0, M < collatzStep^[t] x) (N : ℕ) :
    predecessorFraction y N - predecessorFraction x N =
      positiveStartsFraction (fun n =>
        (firstOddLanding M n).getD 0 ∈ bypassLandingLabels M x y) N +
      positiveStartsFraction (fun n =>
        reachesTarget y n ∧ ¬reachesTarget x n ∧ firstOddLanding M n = none) N := by
  let P := fun n => reachesTarget y n ∧ ¬reachesTarget x n
  let Q := fun n => firstOddLanding M n ≠ none
  let L := fun n => (firstOddLanding M n).getD 0 ∈ bypassLandingLabels M x y
  have hL (n : ℕ) : P n ∧ Q n ↔ L n := by
    have hzero : 0 ∉ bypassLandingLabels M x y := fun h =>
      (by decide : ¬Odd (0 : ℕ)) (mem_bypassLandingLabels.mp h).2.1
    cases h : firstOddLanding M n with
    | none => simp [Q, L, h, hzero]
    | some a =>
      simpa [P, Q, L, h] using (firstOddLanding_mem_bypassLandingLabels_iff hxy hj hx h).symm
  have he : positiveStartsFraction (fun n => P n ∧ Q n) N = positiveStartsFraction L N := by
    apply le_antisymm
    · exact positiveStartsFraction_mono (fun n => (hL n).mp) N
    · exact positiveStartsFraction_mono (fun n => (hL n).mpr) N
  rw [predecessorFraction_sub_eq_addedPredecessors ⟨j,hxy⟩ N,
    show (fun n => reachesTarget y n ∧ ¬reachesTarget x n) = P from rfl,
    positiveStartsFraction_inter_add_inter_not P Q N, he]
  simp [P, Q, L, and_assoc]

/-- A first-landing floor at a small cutoff supplies gain even when both
exit targets are above that cutoff. -/
theorem bypassLandingLabels_card_mul_floor_le_gain {M x y j N : ℕ}
    (hxy : collatzStep^[j] x = y) (hj : 0 < j)
    (hx : ∀ t > 0, M < collatzStep^[t] x) {c : ℝ}
    (hFloor : ∀ a ∈ bypassLandingLabels M x y,
      c ≤ positiveStartsFraction (fun n => firstOddLanding M n = some a) N) :
    c * (bypassLandingLabels M x y).card ≤ predecessorFraction y N - predecessorFraction x N := by
  rw [predecessorFraction_sub_eq_addedPredecessors ⟨j,hxy⟩ N]
  calc
    _ = ∑ _a ∈ bypassLandingLabels M x y, c := by simp [mul_comm]
    _ ≤ ∑ a ∈ bypassLandingLabels M x y,
        positiveStartsFraction (fun n => firstOddLanding M n = some a) N :=
      Finset.sum_le_sum hFloor
    _ ≤ _ := sum_firstOddLandingFractions_le _ _ (fun _ _ ha h =>
      (firstOddLanding_mem_bypassLandingLabels_iff hxy hj hx h).mp ha)

/-- A setwise upper bound for low landings and a failure bound turn any
new mass into a lower bound on the number of eligible low labels. -/
theorem bypassLandingLabels_card_lower_of_gain {M x y j N : ℕ}
    (hxy : collatzStep^[j] x = y) (hj : 0 < j)
    (hx : ∀ t > 0, M < collatzStep^[t] x)
    {G E A q : ℝ}
    (hGain : G ≤ predecessorFraction y N - predecessorFraction x N)
    (hFail : positiveStartsFraction (fun n => firstOddLanding M n = none) N ≤ E)
    (hSet : ∀ B : Finset ℕ, (∀ a ∈ B, a ≤ M ∧ Odd a) →
      positiveStartsFraction (fun n => (firstOddLanding M n).getD 0 ∈ B) N ≤
        A * ((B.card : ℝ) / (M + 1) + q)) :
    (G - E - A * q) * (M + 1) ≤ A * (bypassLandingLabels M x y).card := by
  rw [predecessorFraction_gain_eq_bypassLandings_add_failure hxy hj hx N] at hGain
  have hf : positiveStartsFraction (fun n =>
      reachesTarget y n ∧ ¬reachesTarget x n ∧ firstOddLanding M n = none) N ≤ E := by
    apply le_trans _ hFail
    apply positiveStartsFraction_mono
    exact fun _ h => h.2.2
  have ha := hSet (bypassLandingLabels M x y) (fun a ha =>
    ⟨(mem_bypassLandingLabels.mp ha).1, (mem_bypassLandingLabels.mp ha).2.1⟩)
  have hmul : G - E - A * q ≤
      A * ((bypassLandingLabels M x y).card : ℝ) / (M + 1) := by
    rw [mul_div_assoc]
    linarith only [hGain, hf, ha]
  exact (le_div_iff₀ (by positivity)).1 hmul

/-- A qualifying low landing forces the bypass even using just the finite
connecting segment, provided the later target cannot repeat. -/
theorem reaches_bypass_of_lowLanding_of_nonperiodicExitSegment {M R x y n a : ℕ}
    (hMR : M ≤ R) (hseg : exitSegmentAbove R x y)
    (hy : ∀ t, 0 < t → collatzStep^[t] y ≠ y)
    (ha : a ∈ bypassLandingLabels M x y) (hland : firstOddLanding M n = some a) :
    reachesTarget y n ∧ ¬reachesTarget x n := by
  obtain ⟨halow, _, hay, hax⟩ := mem_bypassLandingLabels.mp ha
  refine ⟨reachesTarget_of_firstOddLanding hland hay, ?_⟩
  rintro ⟨i, hi⟩
  obtain ⟨l, hl⟩ := (firstOddLanding_some_spec hland).2.2
  obtain ⟨t, ht, htAbove⟩ := hseg
  have hil : i < l := by
    by_contra! hle
    exact hax ⟨i-l, by rw [← hl, ← iterate_add_apply, Nat.sub_add_cancel hle, hi]⟩
  have htil : t + i < l := by
    by_contra! hle
    have hp := htAbove (l-i) (by omega) (by omega)
    rw [← hi, ← iterate_add_apply, Nat.sub_add_cancel hil.le, hl] at hp
    exact (not_lt_of_ge (halow.trans hMR)) hp
  obtain ⟨d, hd⟩ := hay
  have hfirst : collatzStep^[t+i] n = y := by rw [iterate_add_apply, hi, ht]
  have hlast : collatzStep^[d+l] n = y := by rw [iterate_add_apply, hl, hd]
  apply hy (d+l-(t+i)) (by omega)
  calc
    _ = collatzStep^[d+l] n := by
      rw [← hfirst, ← iterate_add_apply, Nat.sub_add_cancel (by omega : t+i ≤ d+l)]
    _ = _ := hlast

/-- Nonsummably many normalized alternative unit labels at cutoffs below
the last exits suffice, with no assumption about their forward clock. -/
theorem noDivergentOrbit_of_smallCutoffLowLabelCounts
    (hpred : PositiveUnitPredecessorMass) (hfloor : UniformLowLandingLowerBound)
    (H : ℕ → ℕ)
    (hcount : ∀ δ : ℝ, 0 < δ → ∀ C : ℝ, 0 < C → ∀ R : ℕ,
      ∃ (X M : ℕ → ℕ) (g : ℕ → ℝ),
        R ≤ X 0 ∧ Monotone X ∧ (∀ k, 0 < M k ∧ M k ≤ X k) ∧
        (∃ K : ℕ, C < ∑ k ∈ Finset.range K, g k) ∧
        ∀ k a b : ℕ, ExitCandidate (X k) (H (X k)) a →
          ExitCandidate (X (k + 1)) (H (X (k + 1))) b → exitSegmentAbove (X k) a b →
          (∀ t, 0 < t → collatzStep^[t] b ≠ b) →
          ∀ᶠ N in atTop, δ ≤ predecessorFraction a N →
            g k ≤ ((alternativeLowLabels (M k) a b).card : ℝ) / (M k : ℝ)) :
    NoDivergentOrbit := by
  obtain ⟨c, hc, hAtoms⟩ := hfloor
  apply noDivergentOrbit_of_nonperiodicExitAttachmentLowerBounds hpred H
  intro δ hδ R
  obtain ⟨X, M, g, hX, hmono, hM, ⟨K, hK⟩, hg⟩ := hcount δ hδ (1/c) (by positivity) R
  refine ⟨X, fun k => c * g k, hX, hmono, ⟨K, ?_⟩, ?_⟩
  · rw [← Finset.mul_sum]
    have hprod := (div_lt_iff₀ hc).1 hK
    rw [mul_comm] at hprod
    linarith only [hprod, hδ]
  · intro k a b ha hb hseg haper
    filter_upwards [hg k a b ha hb hseg haper, hAtoms (M k) (hM k).1] with N hN hFloor
    intro hMass
    let B := alternativeLowLabels (M k) a b
    have hmem (u : ℕ) (hu : u ∈ B) :
        (1 ≤ u ∧ u ≤ M k) ∧ Odd u ∧ ¬3 ∣ u ∧ reachesTarget b u ∧ ¬reachesTarget a u := by
      simpa only [B, alternativeLowLabels, Finset.mem_filter, Finset.mem_Icc] using hu
    calc
      c * g k ≤ c * ((B.card : ℝ) / (M k : ℝ)) :=
        mul_le_mul_of_nonneg_left (hN hMass) hc.le
      _ = (c / (M k : ℝ)) * (B.card : ℝ) := by ring
      _ = ∑ _u ∈ B, c / (M k : ℝ) := by simp [mul_comm]
      _ ≤ ∑ u ∈ B, positiveStartsFraction (fun n => firstOddLanding (M k) n = some u) N := by
        apply Finset.sum_le_sum
        intro u hu
        obtain ⟨⟨hup, huM⟩, huOdd, huUnit, _⟩ := hmem u hu
        exact hFloor u hup huM huOdd huUnit
      _ ≤ _ := by
        apply sum_firstOddLandingFractions_le B
        intro n u hu hn
        obtain ⟨⟨_, huM⟩, huOdd, _, hub, hua⟩ := hmem u hu
        exact reaches_bypass_of_lowLanding_of_nonperiodicExitSegment (hM k).2 hseg haper
          (mem_bypassLandingLabels.mpr ⟨huM, huOdd, hub, hua⟩) hn

end CollatzConjecture
