import Collatz.Ledger.LastExit
import Collatz.Ledger.ExitLandingCount

/-! # Predecessor mass added between successive last exits -/

namespace CollatzConjecture

open Filter Function

/-- A segment from `a` to `b` stays above the lower cutoff after its initial state. -/
def exitSegmentAbove (X a b : ℕ) : Prop :=
  ∃ t, collatzStep^[t] a = b ∧ ∀ s, 0 < s → s ≤ t → X < collatzStep^[s] a

/-- If `a` reaches `b`, the gained mass is exactly the starts reaching `b` that miss `a`. -/
theorem predecessorFraction_sub_eq_addedPredecessors {a b : ℕ}
    (hab : reachesTarget b a) (N : ℕ) :
    predecessorFraction b N - predecessorFraction a N =
      positiveStartsFraction (fun n => reachesTarget b n ∧ ¬reachesTarget a n) N := by
  classical
  have hab' (n : ℕ) (hn : reachesTarget a n) : reachesTarget b n := by
    obtain ⟨i, hi⟩ := hn
    obtain ⟨j, hj⟩ := hab
    exact ⟨j + i, by rwa [iterate_add_apply, hi]⟩
  let s := (Finset.range N).filter (fun j => reachesTarget b (j + 1))
  let p := fun j => reachesTarget a (j + 1)
  have hp : s.filter p = (Finset.range N).filter p := by
    ext j
    simp only [s, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hab' _ h.2⟩, h.2⟩⟩
  have hc : ((s.filter p).card : ℝ) + ((s.filter fun j => ¬p j).card : ℝ) =
      (s.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not p
  have h₁ : predecessorFraction b N = (s.card : ℝ) / N := rfl
  have h₂ : predecessorFraction a N = ((s.filter p).card : ℝ) / N := by
    rw [hp]
    rfl
  have h₃ : positiveStartsFraction (fun n => reachesTarget b n ∧ ¬reachesTarget a n) N =
      ((s.filter fun j => ¬p j).card : ℝ) / N := by
    simp only [positiveStartsFraction, s, p, Finset.filter_filter, and_comm]
  rw [h₁, h₂, h₃, ← sub_div]
  congr 1
  linarith only [hc]

private theorem predecessorFraction_le_one (z N : ℕ) : predecessorFraction z N ≤ 1 := by
  classical
  by_cases hN : N = 0
  · simp [hN, predecessorFraction, positiveStartsFraction]
  have hpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  unfold predecessorFraction positiveStartsFraction
  apply (div_le_iff₀ hpos).2
  rw [one_mul]
  exact_mod_cast (Finset.card_filter_le (Finset.range N) _).trans_eq (Finset.card_range N)

/-- A lower bound forcing more total added predecessor mass than is available
along a sequence of nested exits excludes every divergent orbit. The source cutoff
may depend on the pair of exit candidates. -/
theorem noDivergentOrbit_of_nonperiodicExitAttachmentLowerBounds
    (hpred : PositiveUnitPredecessorMass) (H : ℕ → ℕ)
    (hgain : ∀ δ : ℝ, 0 < δ → ∀ R : ℕ, ∃ (X : ℕ → ℕ) (g : ℕ → ℝ),
      R ≤ X 0 ∧ Monotone X ∧ (∃ K : ℕ, 1 - δ < ∑ k ∈ Finset.range K, g k) ∧
      ∀ k a b : ℕ, ExitCandidate (X k) (H (X k)) a →
        ExitCandidate (X (k + 1)) (H (X (k + 1))) b → exitSegmentAbove (X k) a b →
        (∀ t, 0 < t → collatzStep^[t] b ≠ b) →
        ∀ᶠ N in atTop, δ ≤ predecessorFraction a N →
          g k ≤ positiveStartsFraction (fun n => reachesTarget b n ∧ ¬reachesTarget a n) N) :
    NoDivergentOrbit := by
  intro a ha
  by_contra! hUnbounded
  obtain ⟨δ, hδ, J, N₀, hmass⟩ := late_predecessorFraction_uniform_lower_bound hpred ha
  obtain ⟨X, g, hX₀, hXmono, ⟨K, hK⟩, hincrease⟩ :=
    hgain δ hδ (max a (collatzStep^[J] a))
  have hX (k : ℕ) : max a (collatzStep^[J] a) ≤ X k :=
    hX₀.trans (hXmono (Nat.zero_le k))
  have hExit (k : ℕ) : ∃ j, collatzStep^[j] a ≤ X k ∧
      ∀ i, j < i → X k < collatzStep^[i] a :=
    exists_last_visit_of_unbounded ((le_max_left _ _).trans (hX k)) hUnbounded
  choose j hj using hExit
  let z := fun k => collatzStep^[j k] a
  have hJ (k : ℕ) : J ≤ j k := by
    by_contra! hlt
    exact (not_lt_of_ge ((le_max_right _ _).trans (hX k))) ((hj k).2 J hlt)
  have hcand (k : ℕ) : ExitCandidate (X k) (H (X k)) (z k) := by
    apply exitCandidate_of_lastExit (ha.trans_le ((le_max_left _ _).trans (hX k))) (hj k).1
    intro t
    rw [← iterate_add_apply]
    exact (hj k).2 _ (by omega)
  have hjle (k : ℕ) : j k ≤ j (k + 1) := by
    by_contra! hlt
    exact (not_lt_of_ge ((hj k).1.trans (hXmono (Nat.le_succ k)))) ((hj (k + 1)).2 _ hlt)
  have hseg (k : ℕ) : exitSegmentAbove (X k) (z k) (z (k + 1)) := by
    refine ⟨j (k + 1) - j k, ?_, ?_⟩
    · dsimp [z]
      rw [← iterate_add_apply, Nat.sub_add_cancel (hjle k)]
    · intro s hs _
      dsimp [z]
      rw [← iterate_add_apply]
      exact (hj k).2 _ (by omega)
  have hnonperiodic (k t : ℕ) (ht : 0 < t) : collatzStep^[t] (z k) ≠ z k := by
    intro hrepeat
    have hre : collatzStep^[j k] a = collatzStep^[t + j k] a := by
      rw [iterate_add_apply]
      exact hrepeat.symm
    obtain ⟨B, hB⟩ := orbit_bounded_of_repeat (by omega) hre
    obtain ⟨i, hi⟩ := hUnbounded B
    exact (not_lt_of_ge (hB i)) hi
  have hstep (k : ℕ) : ∀ᶠ N in atTop,
      g k ≤ predecessorFraction (z (k + 1)) N - predecessorFraction (z k) N := by
    obtain ⟨t, ht, _⟩ := hseg k
    filter_upwards [hincrease k _ _ (hcand k) (hcand (k + 1)) (hseg k) (hnonperiodic (k + 1)),
      eventually_ge_atTop N₀] with N hN hNg
    rw [predecessorFraction_sub_eq_addedPredecessors ⟨t, ht⟩]
    exact hN (hmass (j k) (hJ k) N hNg)
  have hpartial (t : ℕ) : ∀ᶠ N in atTop,
      (∑ k ∈ Finset.range t, g k) ≤ predecessorFraction (z t) N - predecessorFraction (z 0) N := by
    induction t with
    | zero => exact Filter.Eventually.of_forall (by simp)
    | succ t ih =>
      filter_upwards [ih, hstep t] with N hprev hnext
      rw [Finset.sum_range_succ]
      linarith only [hprev, hnext]
  obtain ⟨N, hsum, hN⟩ := ((hpartial K).and (eventually_ge_atTop N₀)).exists
  have hstart := hmass (j 0) (hJ 0) N hN
  have hend := predecessorFraction_le_one (z K) N
  linarith only [hK, hsum, hstart, hend]

/-- Lower bounds for new predecessors exclude divergence if their sum exceeds the available mass. -/
theorem noDivergentOrbit_of_exitAttachmentLowerBounds
    (hpred : PositiveUnitPredecessorMass) (H : ℕ → ℕ)
    (hgain : ∀ δ : ℝ, 0 < δ → ∀ R : ℕ, ∃ (X : ℕ → ℕ) (g : ℕ → ℝ),
      R ≤ X 0 ∧ Monotone X ∧ (∃ K : ℕ, 1 - δ < ∑ k ∈ Finset.range K, g k) ∧
      ∀ k a b : ℕ, ExitCandidate (X k) (H (X k)) a →
        ExitCandidate (X (k + 1)) (H (X (k + 1))) b → exitSegmentAbove (X k) a b →
        ∀ᶠ N in atTop, δ ≤ predecessorFraction a N →
          g k ≤ positiveStartsFraction (fun n => reachesTarget b n ∧ ¬reachesTarget a n) N) :
    NoDivergentOrbit := by
  apply noDivergentOrbit_of_nonperiodicExitAttachmentLowerBounds hpred H
  intro δ hδ R
  obtain ⟨X, g, hX, hmono, hsum, hbound⟩ := hgain δ hδ R
  exact ⟨X, g, hX, hmono, hsum, fun k a b ha hb hseg _ => hbound k a b ha hb hseg⟩

/-- Odd unit labels below the lower cutoff that reach the upper exit and miss the lower one. -/
noncomputable def alternativeLowLabels (R x y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 R).filter (fun a => Odd a ∧ ¬3 ∣ a ∧
    reachesTarget y a ∧ ¬reachesTarget x a)

/-- The uniform first-landing floor, in the eventual form needed for nested exits. -/
def UniformLowLandingLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 0 < R → ∀ᶠ N in atTop, ∀ a : ℕ,
    0 < a → a ≤ R → Odd a → ¬3 ∣ a →
      c / (R : ℝ) ≤ positiveStartsFraction (fun n => firstOddLanding R n = some a) N

/-- Given the first-landing floor, a nonsummable lower bound on the normalized counts of
alternative low labels rules out every divergent orbit. -/
theorem noDivergentOrbit_of_alternativeLowLabelCounts
    (hpred : PositiveUnitPredecessorMass) (hfloor : UniformLowLandingLowerBound)
    (H : ℕ → ℕ)
    (hcount : ∀ δ : ℝ, 0 < δ → ∀ C : ℝ, 0 < C → ∀ R : ℕ,
      ∃ (X : ℕ → ℕ) (g : ℕ → ℝ),
        R ≤ X 0 ∧ Monotone X ∧ (∃ K : ℕ, C < ∑ k ∈ Finset.range K, g k) ∧
        ∀ k a b : ℕ, ExitCandidate (X k) (H (X k)) a →
          ExitCandidate (X (k + 1)) (H (X (k + 1))) b → exitSegmentAbove (X k) a b →
          ∀ᶠ N in atTop, δ ≤ predecessorFraction a N →
            g k ≤ ((alternativeLowLabels (X k) a b).card : ℝ) / (X k : ℝ)) :
    NoDivergentOrbit := by
  obtain ⟨c, hc, hAtoms⟩ := hfloor
  apply noDivergentOrbit_of_exitAttachmentLowerBounds hpred H
  intro δ hδ R
  obtain ⟨X, g, hX₀, hXmono, ⟨K, hK⟩, hg⟩ :=
    hcount δ hδ (1 / c) (by positivity) (max R 1)
  refine ⟨X, fun k => c * g k, (le_max_left _ _).trans hX₀, hXmono, ⟨K, ?_⟩, ?_⟩
  · rw [← Finset.mul_sum]
    have hprod := (div_lt_iff₀ hc).1 hK
    rw [mul_comm] at hprod
    linarith only [hprod, hδ]
  · intro k a b ha hb hseg
    have hXpos : 0 < X k :=
      (Nat.zero_lt_succ 0).trans_le ((le_max_right _ _).trans (hX₀.trans (hXmono (Nat.zero_le k))))
    have haodd : Odd a := by
      rw [Nat.odd_iff]
      have h := ha.2.1
      omega
    filter_upwards [hg k a b ha hb hseg, hAtoms (X k) hXpos] with N hN hNAtoms
    intro hMass
    let B := alternativeLowLabels (X k) a b
    have hmem (u : ℕ) (hu : u ∈ B) :
        (1 ≤ u ∧ u ≤ X k) ∧ Odd u ∧ ¬3 ∣ u ∧ reachesTarget b u ∧ ¬reachesTarget a u := by
      simpa only [B, alternativeLowLabels, Finset.mem_filter, Finset.mem_Icc] using hu
    have hlow := addedPredecessorFraction_ge_card_of_lowLandings B ha.1 haodd
      (fun u hu => (hmem u hu).2.2.2)
      (fun u hu => hNAtoms u (hmem u hu).1.1 (hmem u hu).1.2
        (hmem u hu).2.1 (hmem u hu).2.2.1)
    calc
      c * g k ≤ c * ((B.card : ℝ) / (X k : ℝ)) :=
        mul_le_mul_of_nonneg_left (hN hMass) hc.le
      _ = (c / (X k : ℝ)) * (B.card : ℝ) := by ring
      _ ≤ _ := hlow

/-- An eventual lower bound of order `1 / (k + 1)` on the normalized label counts
already violates the bounded total mass. -/
theorem noDivergentOrbit_of_harmonicLowLabelCounts
    (hpred : PositiveUnitPredecessorMass) (hfloor : UniformLowLandingLowerBound)
    (H : ℕ → ℕ)
    (hcount : ∀ δ : ℝ, 0 < δ → ∀ R : ℕ, ∃ (X : ℕ → ℕ) (c : ℝ) (k₀ : ℕ),
      R ≤ X 0 ∧ Monotone X ∧ 0 < c ∧
      ∀ k ≥ k₀, ∀ a b : ℕ, ExitCandidate (X k) (H (X k)) a →
        ExitCandidate (X (k + 1)) (H (X (k + 1))) b → exitSegmentAbove (X k) a b →
        ∀ᶠ N in atTop, δ ≤ predecessorFraction a N →
          c / ((k : ℝ) + 1) ≤ ((alternativeLowLabels (X k) a b).card : ℝ) / (X k : ℝ)) :
    NoDivergentOrbit := by
  apply noDivergentOrbit_of_alternativeLowLabelCounts hpred hfloor H
  intro δ hδ C _ R
  obtain ⟨X, c, k₀, hX₀, hmono, hc, hbound⟩ := hcount δ hδ R
  let Y := fun k => X (k + k₀)
  let ε := c / ((k₀ : ℝ) + 1)
  let g := fun k : ℕ => ε / ((k : ℝ) + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨Y, g, hX₀.trans (hmono (Nat.zero_le _)), ?_, ?_, ?_⟩
  · intro i j hij
    exact hmono (Nat.add_le_add_right hij _)
  · by_contra! hK
    have hs : Summable g := summable_of_sum_range_le (fun _ => by dsimp [g]; positivity) hK
    have hscaled : Summable (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ)) := by
      convert hs.mul_left ε⁻¹ using 1
      ext k
      dsimp [g]
      push_cast
      field_simp [hε.ne']
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).1 hscaled)
  · intro k a b ha hb hseg
    have hb' : ExitCandidate (X (k + k₀ + 1)) (H (X (k + k₀ + 1))) b := by
      simpa only [Y, show k + 1 + k₀ = k + k₀ + 1 by omega] using hb
    filter_upwards [hbound (k + k₀) (by omega) a b ha hb' hseg] with N hN
    intro hMass
    have hdenom : ((k : ℝ) + (k₀ : ℝ) + 1) ≤ ((k₀ : ℝ) + 1) * ((k : ℝ) + 1) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg k₀ : 0 ≤ (k₀ : ℝ))
        (Nat.cast_nonneg k : 0 ≤ (k : ℝ))]
    calc
      g k = c / (((k₀ : ℝ) + 1) * ((k : ℝ) + 1)) := div_div _ _ _
      _ ≤ c / (((k + k₀ : ℕ) : ℝ) + 1) := by
        apply div_le_div_of_nonneg_left hc.le (by positivity)
        push_cast
        exact hdenom
      _ ≤ _ := hN hMass

#print axioms predecessorFraction_sub_eq_addedPredecessors
#print axioms noDivergentOrbit_of_exitAttachmentLowerBounds
#print axioms noDivergentOrbit_of_alternativeLowLabelCounts
#print axioms noDivergentOrbit_of_harmonicLowLabelCounts

end CollatzConjecture
