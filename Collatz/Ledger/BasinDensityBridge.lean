import Collatz.Reduction
import Collatz.Ledger.MixedResiduesMore

/-!
# From basin density to the ordinary Collatz conjecture

The only external input is an explicit lower bound on the eventual
predecessor proportion of each positive target prime to three.
-/

namespace CollatzConjecture

open Filter Function Set
open scoped BigOperators Topology

def reachesTarget (a n : ℕ) : Prop := ∃ i, collatzStep^[i] n = a

def ReachesOne (n : ℕ) : Prop := reachesTarget 1 n

theorem reachesOne_iff_iterate (i n : ℕ) :
    ReachesOne (collatzStep^[i] n) ↔ ReachesOne n := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + i, by rwa [iterate_add_apply]⟩
  · intro h
    exact reaches_one_of_meeting (n := collatzStep^[i] n) (i := 0) (j := i) rfl h

private theorem exists_odd_collatzIterate {n : ℕ} (hn : 0 < n) :
    ∃ i, ¬Even (collatzStep^[i] n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : Even n
    · have hmod := Nat.even_iff.mp he
      have hm₀ : 0 < n / 2 := by omega
      have hmLt : n / 2 < n := by omega
      obtain ⟨i, hi⟩ := ih (n / 2) hmLt hm₀
      refine ⟨i + 1, ?_⟩
      rw [iterate_succ_apply, collatzStep, ite_eq_left he]
      exact hi
    · exact ⟨0, he⟩

private theorem exists_unit_collatzIterate {n : ℕ} (hn : 0 < n) :
    ∃ j, 0 < collatzStep^[j] n ∧ ¬3 ∣ collatzStep^[j] n := by
  obtain ⟨i, hi⟩ := exists_odd_collatzIterate hn
  refine ⟨i + 1, iterate_collatzStep_pos hn (i + 1), ?_⟩
  rw [iterate_succ_apply', collatzStep, ite_eq_right hi, Nat.dvd_iff_mod_eq_zero]
  omega

theorem exists_bad_unit_of_not_reachesOne {n : ℕ} (hn : 0 < n)
    (hbad : ¬ReachesOne n) :
    ∃ a, 0 < a ∧ ¬3 ∣ a ∧ reachesTarget a n ∧ ¬ReachesOne a := by
  obtain ⟨j, hpos, hunit⟩ := exists_unit_collatzIterate hn
  exact ⟨collatzStep^[j] n, hpos, hunit, ⟨j, rfl⟩,
    fun h => hbad ((reachesOne_iff_iterate j n).mp h)⟩

/-- The proportion of positive starts in `[1,N]` with the indicated property. -/
noncomputable def positiveStartsFraction (P : ℕ → Prop) (N : ℕ) : ℝ := by
  classical
  exact (((Finset.range N).filter fun j => P (j + 1)).card : ℝ) / N

noncomputable def basinOneFraction (N : ℕ) : ℝ :=
  positiveStartsFraction ReachesOne N

noncomputable def badStartFraction (N : ℕ) : ℝ :=
  positiveStartsFraction (fun n => ¬ReachesOne n) N

noncomputable def predecessorFraction (a N : ℕ) : ℝ :=
  positiveStartsFraction (reachesTarget a) N

noncomputable def basinOneIndicator (n : ℕ) : ℝ := by
  classical
  exact if ReachesOne n then 1 else 0

theorem basinOneFraction_eq_average (N : ℕ) :
    basinOneFraction N = (∑ j ∈ Finset.range N, basinOneIndicator (j + 1)) / N := by
  classical
  simp [basinOneFraction, positiveStartsFraction, basinOneIndicator]

theorem basinOneIndicator_nonneg (n : ℕ) : 0 ≤ basinOneIndicator n := by
  classical
  simp only [basinOneIndicator]
  split_ifs <;> norm_num

theorem basinOneIndicator_le_one (n : ℕ) : basinOneIndicator n ≤ 1 := by
  classical
  simp only [basinOneIndicator]
  split_ifs <;> norm_num

theorem basinOneFraction_add_badStartFraction {N : ℕ} (hN : 0 < N) :
    basinOneFraction N + badStartFraction N = 1 := by
  classical
  have hcard :
      ((Finset.range N).filter fun j => ReachesOne (j + 1)).card +
        ((Finset.range N).filter fun j => ¬ReachesOne (j + 1)).card = N := by
    simpa only [Finset.card_range] using
      (Finset.card_filter_add_card_filter_not (s := Finset.range N)
        (fun j => ReachesOne (j + 1)))
  simp only [basinOneFraction, badStartFraction, positiveStartsFraction]
  rw [← add_div, ← Nat.cast_add, hcard, div_self (by exact_mod_cast Nat.ne_of_gt hN)]

theorem positiveStartsFraction_mono {P Q : ℕ → Prop} (h : ∀ n, P n → Q n) (N : ℕ) :
    positiveStartsFraction P N ≤ positiveStartsFraction Q N := by
  classical
  unfold positiveStartsFraction
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsubset : (Finset.range N).filter (fun j => P (j + 1)) ⊆
      (Finset.range N).filter (fun j => Q (j + 1)) := by
    intro j hj
    obtain ⟨hjRange, hjP⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hjRange, h (j + 1) hjP⟩
  exact_mod_cast Finset.card_le_card hsubset

theorem predecessorFraction_le_badStartFraction {a : ℕ} (ha : ¬ReachesOne a) (N : ℕ) :
    predecessorFraction a N ≤ badStartFraction N := by
  apply positiveStartsFraction_mono
  rintro n ⟨i, hi⟩ hn
  apply ha
  rw [← hi]
  exact (reachesOne_iff_iterate i n).mpr hn

/-- An eventual positive predecessor proportion for every positive target prime to three. -/
def PositiveUnitPredecessorMass : Prop :=
  ∀ a : ℕ, 0 < a → ¬3 ∣ a →
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, δ ≤ predecessorFraction a N

/-- Forward iteration can only enlarge the set of predecessors. -/
theorem predecessorFraction_le_iterate (a i N : ℕ) :
    predecessorFraction a N ≤ predecessorFraction (collatzStep^[i] a) N := by
  apply positiveStartsFraction_mono
  rintro n ⟨j, hj⟩
  exact ⟨i + j, by rw [iterate_add_apply, hj]⟩

/-- A single predecessor-density input bounds the predecessor proportions of every
late state of a fixed positive orbit, with one common source cutoff. -/
theorem late_predecessorFraction_uniform_lower_bound (hpred : PositiveUnitPredecessorMass)
    {x : ℕ} (hx : 0 < x) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ J N₀ : ℕ, ∀ i ≥ J, ∀ N ≥ N₀,
      δ ≤ predecessorFraction (collatzStep^[i] x) N := by
  obtain ⟨j, hj₀, hj₃⟩ := exists_unit_collatzIterate hx
  let a := collatzStep^[j] x
  obtain ⟨δ, hδ, N₀, hmass⟩ := hpred a hj₀ hj₃
  refine ⟨δ, hδ, j, N₀, fun i hi N hN => ?_⟩
  have hshift : collatzStep^[i - j] a = collatzStep^[i] x := by
    rw [show a = collatzStep^[j] x from rfl, ← iterate_add_apply, Nat.sub_add_cancel hi]
  rw [← hshift]
  exact (hmass N hN).trans (predecessorFraction_le_iterate a _ N)

theorem badStartFraction_eventually_lower_bound (hpred : PositiveUnitPredecessorMass)
    {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, δ ≤ badStartFraction N := by
  obtain ⟨a, ha, hu, _, hfail⟩ := exists_bad_unit_of_not_reachesOne hn hbad
  obtain ⟨δ, hδ, N₀, hmass⟩ := hpred a ha hu
  exact ⟨δ, hδ, N₀, fun N hN =>
    le_trans (hmass N hN) (predecessorFraction_le_badStartFraction hfail N)⟩

theorem basinVariance_eventually_lower_bound (hpred : PositiveUnitPredecessorMass)
    {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, δ ≤ basinOneFraction N * (1 - basinOneFraction N) := by
  obtain ⟨a, ha, A, hA⟩ := hpred 1 (by decide) (by decide)
  obtain ⟨b, hb, B, hB⟩ := badStartFraction_eventually_lower_bound hpred hn hbad
  refine ⟨a * b, mul_pos ha hb, max 1 (max A B), ?_⟩
  intro N hN
  have hN₀ : 0 < N := by omega
  have h₁ : a ≤ basinOneFraction N := hA N (by omega)
  have h₂ : b ≤ badStartFraction N := hB N (by omega)
  have hEq : 1 - basinOneFraction N = badStartFraction N := by
    linarith [basinOneFraction_add_badStartFraction hN₀]
  rw [hEq]
  exact mul_le_mul h₁ h₂ hb.le (le_trans ha.le h₁)

private theorem not_eventually_pos_lower_of_tendsto_zero {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ)
    (hlo : ∀ᶠ N in atTop, δ ≤ f N) : False := by
  have hhi : ∀ᶠ N in atTop, f N < δ := hf.eventually (Iio_mem_nhds hδ)
  exact (hlo.and hhi).exists.elim fun _ h => (not_lt_of_ge h.1) h.2

/-- A bad-start proportion that becomes arbitrarily small along cofinal cutoffs suffices. -/
theorem collatz_of_arbitrarily_small_badStartFraction (hpred : PositiveUnitPredecessorMass)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∀ N₀ : ℕ, ∃ N ≥ N₀, badStartFraction N < δ)
    (n : ℕ) (hn : 0 < n) : ∃ i, collatzStep^[i] n = 1 := by
  by_contra hfail
  obtain ⟨δ, hδ, N₀, hmass⟩ := badStartFraction_eventually_lower_bound hpred hn hfail
  obtain ⟨N, hN, hlow⟩ := hsmall δ hδ N₀
  exact (not_lt_of_ge (hmass N hN)) hlow

theorem collatz_of_badStartFraction_tendsto_zero (hpred : PositiveUnitPredecessorMass)
    (hlim : Tendsto badStartFraction atTop (𝓝 0))
    (n : ℕ) (hn : 0 < n) : ∃ i, collatzStep^[i] n = 1 := by
  by_contra hfail
  obtain ⟨δ, hδ, N₀, hmass⟩ := badStartFraction_eventually_lower_bound hpred hn hfail
  exact not_eventually_pos_lower_of_tendsto_zero hlim hδ (eventually_atTop.mpr ⟨N₀, hmass⟩)

/-- An eventual vanishing upper bound for the Bernoulli basin variance suffices. -/
theorem collatz_of_basin_variance_le_vanishing (hpred : PositiveUnitPredecessorMass)
    {bound : ℕ → ℝ} (hbound : Tendsto bound atTop (𝓝 0))
    (hle : ∀ᶠ N in atTop, basinOneFraction N * (1 - basinOneFraction N) ≤ bound N)
    (n : ℕ) (hn : 0 < n) : ∃ i, collatzStep^[i] n = 1 := by
  by_contra hfail
  obtain ⟨δ, hδ, N₀, hmass⟩ := basinVariance_eventually_lower_bound hpred hn hfail
  have hevent : ∀ᶠ N in atTop, δ ≤ basinOneFraction N * (1 - basinOneFraction N) :=
    eventually_atTop.mpr ⟨N₀, hmass⟩
  exact not_eventually_pos_lower_of_tendsto_zero hbound hδ ((hevent.and hle).mono
    fun _ h => le_trans h.1 h.2)

theorem collatz_of_basin_variance_tendsto_zero (hpred : PositiveUnitPredecessorMass)
    (hlim : Tendsto (fun N => basinOneFraction N * (1 - basinOneFraction N)) atTop (𝓝 0))
    (n : ℕ) (hn : 0 < n) : ∃ i, collatzStep^[i] n = 1 :=
  collatz_of_basin_variance_le_vanishing hpred hlim (Eventually.of_forall fun _ => le_rfl) n hn

/-- Every odd ordinary iterate occurs at a shortcut clock. -/
theorem exists_shortcutIterate_eq_of_ordinary_odd (i n : ℕ)
    (hodd : ¬Even (collatzStep^[i] n)) :
    ∃ k, shortcutStep^[k] n = collatzStep^[i] n := by
  induction i using Nat.strong_induction_on generalizing n with
  | ind i ih =>
    by_cases hi : i = 0
    · subst i
      exact ⟨0, rfl⟩
    · by_cases he : Even n
      · let j := i - 1
        have hstep : collatzStep n = shortcutStep n := by simp [collatzStep, shortcutStep, he]
        have heq : collatzStep^[i] n = collatzStep^[j] (shortcutStep n) := by
          rw [show i = j + 1 by dsimp [j]; omega, iterate_succ_apply, hstep]
        obtain ⟨k, hk⟩ := ih j (by dsimp [j]; omega) (shortcutStep n) (by rwa [← heq])
        exact ⟨k + 1, by rw [iterate_succ_apply, hk, heq]⟩
      · have hi₁ : i ≠ 1 := by
          intro h
          apply hodd
          rw [h, iterate_one, collatzStep, ite_eq_right he, Nat.even_iff]
          rw [Nat.even_iff] at he
          omega
        let j := i - 2
        have hstep : collatzStep^[2] n = shortcutStep n := by
          rw [shortcutStep, ite_eq_right he]
          exact iterate_collatzStep_of_odd_affine (k := 1) he (by
            rw [Nat.even_iff] at he
            norm_num
            omega)
        have heq : collatzStep^[i] n = collatzStep^[j] (shortcutStep n) := by
          rw [show i = j + 2 by dsimp [j]; omega, iterate_add_apply, hstep]
        obtain ⟨k, hk⟩ := ih j (by dsimp [j]; omega) (shortcutStep n) (by rwa [← heq])
        exact ⟨k + 1, by rw [iterate_succ_apply, hk, heq]⟩

theorem reachesOne_iff_shortcut (n : ℕ) :
    ReachesOne n ↔ ∃ i, shortcutStep^[i] n = 1 := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨k, hk⟩ := exists_shortcutIterate_eq_of_ordinary_odd i n (by rw [hi]; decide)
    exact ⟨k, hk.trans hi⟩
  · rintro ⟨i, hi⟩
    obtain ⟨k, hk⟩ := exists_collatzIterate_eq_shortcutIterate i n
    exact ⟨k, hk.trans hi⟩

end CollatzConjecture
