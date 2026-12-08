import Collatz.Ledger.ExitAttachment

/-! # Below-cutoff entrances to a later exit -/

namespace CollatzConjecture

open Filter Function

/-- The start visits `a` at or below `R`, then reaches `y` without another low visit. -/
def reachesByLowEntrance (R y n a : ℕ) : Prop :=
  a ≤ R ∧ reachesTarget a n ∧ exitSegmentAbove R a y

private theorem reachesTarget_of_lowEntrance {R y n a : ℕ}
    (h : reachesByLowEntrance R y n a) : reachesTarget y n := by
  obtain ⟨_, ⟨i, hi⟩, t, ht, _⟩ := h
  exact ⟨t + i, by rwa [iterate_add_apply, hi]⟩

/-- A nonperiodic target has at most one below-cutoff entrance along any source orbit. -/
theorem lowEntrance_eq {R y n a b : ℕ}
    (hy : ∀ t, 0 < t → collatzStep^[t] y ≠ y)
    (ha : reachesByLowEntrance R y n a) (hb : reachesByLowEntrance R y n b) :
    a = b := by
  obtain ⟨haR, ⟨i, hi⟩, t, ht, hta⟩ := ha
  obtain ⟨hbR, ⟨j, hj⟩, s, hs, hsb⟩ := hb
  have hay : collatzStep^[t + i] n = y := by rwa [iterate_add_apply, hi]
  have hby : collatzStep^[s + j] n = y := by rwa [iterate_add_apply, hj]
  have hitTime_eq {p q : ℕ} (hp : collatzStep^[p] n = y)
      (hq : collatzStep^[q] n = y) : p ≤ q := by
    by_contra! hlt
    apply hy (p - q) (Nat.sub_pos_of_lt hlt)
    rw [← hq, ← iterate_add_apply, Nat.sub_add_cancel hlt.le, hp]
    exact hq.symm
  have htime := le_antisymm (hitTime_eq hay hby) (hitTime_eq hby hay)
  rcases lt_trichotomy i j with hij | hij | hij
  · have hlt := hta (j - i) (by omega) (by omega)
    rw [← hi, ← iterate_add_apply, Nat.sub_add_cancel hij.le, hj] at hlt
    exact (not_lt_of_ge hbR hlt).elim
  · rw [← hi, ← hj, hij]
  · have hlt := hsb (i - j) (by omega) (by omega)
    rw [← hj, ← iterate_add_apply, Nat.sub_add_cancel hij.le, hi] at hlt
    exact (not_lt_of_ge haR hlt).elim

/-- Reaching the lower exit is exactly entering the upper exit through it. -/
theorem reachesByLowEntrance_iff_reachesTarget {R x y n : ℕ}
    (hx : x ≤ R) (hxy : exitSegmentAbove R x y) :
    reachesByLowEntrance R y n x ↔ reachesTarget x n :=
  ⟨fun h => h.2.1, fun h => ⟨hx, h, hxy⟩⟩

/-- Among starts reaching the upper exit, the fraction missing the designated entrance is
the difference of the two predecessor fractions. -/
theorem predecessorFraction_sub_eq_offEntrance {R x y : ℕ}
    (hx : x ≤ R) (hxy : exitSegmentAbove R x y) (N : ℕ) :
    predecessorFraction y N - predecessorFraction x N =
      positiveStartsFraction (fun n => reachesTarget y n ∧ ¬reachesByLowEntrance R y n x) N := by
  have hyreach : reachesTarget y x := by
    obtain ⟨t, ht, _⟩ := hxy
    exact ⟨t, ht⟩
  simpa only [reachesByLowEntrance_iff_reachesTarget hx hxy] using
    predecessorFraction_sub_eq_addedPredecessors hyreach N

/-- If two starts enter the upper exit through different low states, at least one
belongs to the new predecessor mass between the two exits. -/
theorem addedPredecessor_of_distinctLowEntrances {R x y n m a b : ℕ}
    (hx : x ≤ R) (hxy : exitSegmentAbove R x y)
    (hy : ∀ t, 0 < t → collatzStep^[t] y ≠ y)
    (ha : reachesByLowEntrance R y n a) (hb : reachesByLowEntrance R y m b)
    (hab : a ≠ b) :
    (reachesTarget y n ∧ ¬reachesTarget x n) ∨
      (reachesTarget y m ∧ ¬reachesTarget x m) := by
  by_cases hn : reachesTarget x n
  · right
    refine ⟨reachesTarget_of_lowEntrance hb, fun hm => hab ?_⟩
    exact (lowEntrance_eq hy ha ((reachesByLowEntrance_iff_reachesTarget hx hxy).2 hn)).trans
      (lowEntrance_eq hy ((reachesByLowEntrance_iff_reachesTarget hx hxy).2 hm) hb)
  · exact Or.inl ⟨reachesTarget_of_lowEntrance ha, hn⟩

/-- The probability of distinct successful entrances given that both starts reach `y`. -/
noncomputable def distinctLowEntranceProbability (R y N : ℕ) : ℝ :=
  pairFraction (fun n m => ∃ a b, reachesByLowEntrance R y n a ∧
    reachesByLowEntrance R y m b ∧ a ≠ b) N / (predecessorFraction y N)^2

/-- Disagreement is bounded by twice the conditional probability of bypassing the lower exit. -/
theorem distinctLowEntranceProbability_le {R x y N : ℕ}
    (hx : x ≤ R) (hxy : exitSegmentAbove R x y)
    (hy : ∀ t, 0 < t → collatzStep^[t] y ≠ y)
    (hpos : 0 < predecessorFraction y N) :
    distinctLowEntranceProbability R y N ≤
      2 * (predecessorFraction y N - predecessorFraction x N) / predecessorFraction y N := by
  let A := fun n => reachesTarget y n ∧ ¬reachesTarget x n
  let B := reachesTarget y
  have hbound := pairFraction_le_add_of_or (A := fun n m => A n ∧ B m)
    (B := fun n m => B n ∧ A m)
    (P := fun n m => ∃ a b, reachesByLowEntrance R y n a ∧
      reachesByLowEntrance R y m b ∧ a ≠ b) N (by
        rintro n m ⟨a, b, ha, hb, hab⟩
        rcases addedPredecessor_of_distinctLowEntrances hx hxy hy ha hb hab with h | h
        · exact Or.inl ⟨h, reachesTarget_of_lowEntrance hb⟩
        · exact Or.inr ⟨reachesTarget_of_lowEntrance ha, h⟩)
  have hreach : reachesTarget y x := by
    obtain ⟨t, ht, _⟩ := hxy
    exact ⟨t, ht⟩
  have hA : positiveStartsFraction A N = predecessorFraction y N - predecessorFraction x N :=
    (predecessorFraction_sub_eq_addedPredecessors hreach N).symm
  rw [pairFraction_rect, pairFraction_rect, hA] at hbound
  change _ ≤ (predecessorFraction y N - predecessorFraction x N) * predecessorFraction y N +
    predecessorFraction y N * (predecessorFraction y N - predecessorFraction x N) at hbound
  unfold distinctLowEntranceProbability
  apply (div_le_iff₀ (sq_pos_of_pos hpos)).2
  convert hbound using 1
  field_simp [hpos.ne']
  ring

/-- Lower bounds on entrance disagreement whose cumulative sum is unbounded exclude divergence. -/
theorem noDivergentOrbit_of_exitDisagreementLowerBounds
    (hpred : PositiveUnitPredecessorMass) (H : ℕ → ℕ)
    (hgain : ∀ δ : ℝ, 0 < δ → ∀ C : ℝ, 0 < C → ∀ R : ℕ,
      ∃ (X : ℕ → ℕ) (g : ℕ → ℝ), R ≤ X 0 ∧ Monotone X ∧ (∀ k, 0 ≤ g k) ∧
        (∃ K : ℕ, C < ∑ k ∈ Finset.range K, g k) ∧
        ∀ k x y : ℕ, ExitCandidate (X k) (H (X k)) x →
          ExitCandidate (X (k + 1)) (H (X (k + 1))) y → exitSegmentAbove (X k) x y →
          (∀ t, 0 < t → collatzStep^[t] y ≠ y) →
          ∀ᶠ N in atTop, δ ≤ predecessorFraction x N →
            g k ≤ distinctLowEntranceProbability (X k) y N) :
    NoDivergentOrbit := by
  apply noDivergentOrbit_of_nonperiodicExitAttachmentLowerBounds hpred H
  intro δ hδ R
  obtain ⟨X, g, hX, hmono, hnonneg, ⟨K, hK⟩, hbound⟩ :=
    hgain δ hδ (2 / δ) (by positivity) R
  refine ⟨X, fun k => (δ / 2) * g k, hX, hmono, ⟨K, ?_⟩, ?_⟩
  · rw [← Finset.mul_sum]
    have hK' := (div_lt_iff₀ hδ).1 hK
    rw [mul_comm] at hK'
    linarith only [hδ, hK']
  · intro k x y hx hy hxy hnonperiodic
    filter_upwards [hbound k x y hx hy hxy hnonperiodic] with N hN
    intro hmass
    have hreach : reachesTarget y x := by
      obtain ⟨t, ht, _⟩ := hxy
      exact ⟨t, ht⟩
    have hdiff := predecessorFraction_sub_eq_addedPredecessors hreach N
    have hle : predecessorFraction x N ≤ predecessorFraction y N := by
      apply sub_nonneg.mp
      rw [hdiff]
      unfold positiveStartsFraction
      positivity
    have hpos := hδ.trans_le (hmass.trans hle)
    have hh := (le_div_iff₀ hpos).1
      ((hN hmass).trans (distinctLowEntranceProbability_le hx.1 hxy hnonperiodic hpos))
    have hscaled := mul_le_mul_of_nonneg_left (hmass.trans hle) (hnonneg k)
    rw [hdiff] at hh
    linarith only [hh, hscaled]

/-- The open harmonic lower bound for disagreement at successive exits. -/
def HarmonicExitDisagreementLowerBound (H : ℕ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ R : ℕ, ∃ (X : ℕ → ℕ) (c : ℝ) (k₀ : ℕ),
    R ≤ X 0 ∧ Monotone X ∧ 0 < c ∧
    ∀ k ≥ k₀, ∀ x y : ℕ, ExitCandidate (X k) (H (X k)) x →
      ExitCandidate (X (k + 1)) (H (X (k + 1))) y → exitSegmentAbove (X k) x y →
      (∀ t, 0 < t → collatzStep^[t] y ≠ y) →
      ∀ᶠ N in atTop, δ ≤ predecessorFraction x N →
        c / ((k : ℝ) + 1) ≤ distinctLowEntranceProbability (X k) y N

/-- A harmonic lower bound after any finite number of scales suffices. -/
theorem noDivergentOrbit_of_harmonicExitDisagreement (hpred : PositiveUnitPredecessorMass)
    (H : ℕ → ℕ) (hgain : HarmonicExitDisagreementLowerBound H) : NoDivergentOrbit := by
  apply noDivergentOrbit_of_exitDisagreementLowerBounds hpred H
  intro δ hδ C _ R
  obtain ⟨X, c, k₀, hX, hmono, hc, hprob⟩ := hgain δ hδ R
  let g := fun k : ℕ => if k₀ ≤ k then c / ((k : ℝ) + 1) else 0
  have hg (k : ℕ) : 0 ≤ g k := by dsimp [g]; split <;> positivity
  refine ⟨X, g, hX, hmono, hg, ?_, ?_⟩
  · by_contra! hC
    have hs : Summable g := summable_of_sum_range_le hg hC
    have htail := (summable_nat_add_iff (f := g) k₀).2 hs
    have hreciprocal : Summable (fun k : ℕ => 1 / ((k + (k₀ + 1) : ℕ) : ℝ)) := by
      convert htail.mul_left c⁻¹ using 1
      ext k
      simp only [g, ite_eq_left (by omega : k₀ ≤ k + k₀), Nat.cast_add, Nat.cast_one]
      field_simp [hc.ne']
      ring
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ)) (k₀ + 1)).1 hreciprocal)
  · intro k x y hx hy hxy hnonperiodic
    by_cases hk : k₀ ≤ k
    · simpa only [g, ite_eq_left hk] using hprob k hk x y hx hy hxy hnonperiodic
    · filter_upwards [] with N
      intro _
      rw [show g k = 0 by simp only [g, ite_eq_right hk]]
      apply div_nonneg _ (sq_nonneg _)
      unfold pairFraction
      apply div_nonneg _ (Nat.cast_nonneg _)
      apply Finset.sum_nonneg
      intro i _
      unfold positiveStartsFraction
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end CollatzConjecture
