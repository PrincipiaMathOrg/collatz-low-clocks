import Collatz.Ledger.ExitLowLanding

/-! # Counting alternative low landing labels for added predecessor mass -/

namespace CollatzConjecture

open Function

/-- An odd target below the cutoff is reached exactly when the tail from a successful
first odd landing reaches it. -/
theorem reachesTarget_iff_from_firstOddLanding {R n a x : ℕ}
    (ha : firstOddLanding R n = some a) (hx : x ≤ R) (hOdd : Odd x) :
    reachesTarget x n ↔ reachesTarget x a := by
  classical
  by_cases h : ∃ i, collatzStep^[i] n ≤ R ∧ Odd (collatzStep^[i] n)
  · have ha' : collatzStep^[Nat.find h] n = a := by simpa [firstOddLanding, h] using ha
    subst a
    constructor
    · rintro ⟨i, hi⟩
      have hle : Nat.find h ≤ i := Nat.find_min' h (by rw [hi]; exact ⟨hx, hOdd⟩)
      exact ⟨i - Nat.find h, by rw [← iterate_add_apply, Nat.sub_add_cancel hle, hi]⟩
    · rintro ⟨i, hi⟩
      exact ⟨i + Nat.find h, by rwa [iterate_add_apply]⟩
  · simp [firstOddLanding, h] at ha

/-- A target hit after a successful landing is also hit by the original source. -/
theorem reachesTarget_of_firstOddLanding {R n a y : ℕ}
    (ha : firstOddLanding R n = some a) (hy : reachesTarget y a) : reachesTarget y n := by
  obtain ⟨i, hi⟩ := (firstOddLanding_some_spec ha).2.2
  obtain ⟨j, hj⟩ := hy
  exact ⟨j + i, by rwa [iterate_add_apply, hi]⟩

private noncomputable def indicator (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

private theorem fraction_eq_indicator (P : ℕ → Prop) (N : ℕ) :
    positiveStartsFraction P N = (∑ j ∈ Finset.range N, indicator (P (j + 1))) / N := by
  classical
  simp [positiveStartsFraction, indicator]

/-- An event and its complement exhaust a nonempty positive source sample. -/
theorem positiveStartsFraction_not_add (P : ℕ → Prop) {N : ℕ} (hN : 0 < N) :
    positiveStartsFraction (fun n => ¬P n) N + positiveStartsFraction P N = 1 := by
  classical
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hsum : (∑ j ∈ Finset.range N, (indicator (¬P (j + 1)) + indicator (P (j + 1)))) =
      ∑ _j ∈ Finset.range N, (1 : ℝ) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : P (j + 1) <;> simp [indicator, hj]
  simp only [fraction_eq_indicator, ← add_div, ← Finset.sum_add_distrib, hsum]
  simp [hNR]

/-- A predicate splits an event into two disjoint finite source fractions. -/
theorem positiveStartsFraction_inter_add_inter_not (P Q : ℕ → Prop) (N : ℕ) :
    positiveStartsFraction P N = positiveStartsFraction (fun n => P n ∧ Q n) N +
      positiveStartsFraction (fun n => P n ∧ ¬Q n) N := by
  classical
  simp only [fraction_eq_indicator, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hp : P (j + 1) <;> by_cases hq : Q (j + 1) <;> simp [indicator, hp, hq]

/-- Restricting an event to `Q` loses at most the mass outside `Q`. -/
theorem positiveStartsFraction_le_inter_add_not (P Q : ℕ → Prop) (N : ℕ) :
    positiveStartsFraction P N ≤ positiveStartsFraction (fun n => P n ∧ Q n) N +
      positiveStartsFraction (fun n => ¬Q n) N := by
  have hle : positiveStartsFraction (fun n => P n ∧ ¬Q n) N ≤
      positiveStartsFraction (fun n => ¬Q n) N :=
    positiveStartsFraction_mono (P := fun n => P n ∧ ¬Q n) (Q := fun n => ¬Q n)
      (fun _ h => h.2) N
  rw [positiveStartsFraction_inter_add_inter_not P Q N]
  linarith only [hle]

/-- The mass of a finite set of values is the sum of the individual fibre masses. -/
theorem positiveStartsFraction_eq_sum_of_fibres (value : ℕ → ℕ) (A : Finset ℕ) (N : ℕ) :
    positiveStartsFraction (fun n => value n ∈ A) N =
      ∑ a ∈ A, positiveStartsFraction (fun n => value n = a) N := by
  classical
  simp only [fraction_eq_indicator, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : value (j + 1) ∈ A
  · rw [Finset.sum_eq_single_of_mem (value (j + 1)) hj]
    · simp [indicator, hj]
    · intro a _ hne
      simp [indicator, Ne.symm hne]
  · have hz : (∑ a ∈ A, indicator (value (j + 1) = a)) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      have hne : value (j + 1) ≠ a := fun he => hj (he.symm ▸ ha)
      simp [indicator, hne]
    rw [hz]
    simp [indicator, hj]

/-- A finite family of disjoint events contained in `P` has total fraction at most that of `P`. -/
theorem sum_positiveStartsFractions_le_of_disjoint {N : ℕ} (B : Finset ℕ)
    (A : ℕ → ℕ → Prop) (P : ℕ → Prop)
    (hP : ∀ n a, a ∈ B → A a n → P n)
    (hUnique : ∀ n a b, a ∈ B → b ∈ B → A a n → A b n → a = b) :
    (∑ a ∈ B, positiveStartsFraction (A a) N) ≤ positiveStartsFraction P N := by
  classical
  simp only [fraction_eq_indicator, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  by_cases h : ∃ a ∈ B, A a (j + 1)
  · obtain ⟨a, ha, he⟩ := h
    rw [Finset.sum_eq_single_of_mem a ha]
    · simp [indicator, he, hP _ _ ha he]
    · intro b hb hba
      have hne : ¬A b (j + 1) := fun hbe => hba (hUnique _ _ _ hb ha hbe he)
      simp [indicator, hne]
  · have hz : (∑ a ∈ B, indicator (A a (j + 1))) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      exact ite_eq_right (fun he => h ⟨a, ha, he⟩)
    rw [hz]
    by_cases hp : P (j + 1) <;> simp [indicator, hp]

/-- Distinct first odd landing labels select disjoint sets of starts. -/
theorem sum_firstOddLandingFractions_le {R N : ℕ} (B : Finset ℕ) (P : ℕ → Prop)
    (hP : ∀ n a, a ∈ B → firstOddLanding R n = some a → P n) :
    (∑ a ∈ B, positiveStartsFraction (fun n => firstOddLanding R n = some a) N) ≤
      positiveStartsFraction P N :=
  sum_positiveStartsFractions_le_of_disjoint B _ P hP
    (fun _ _ _ _ _ ha hb => Option.some.inj (ha.symm.trans hb))

/-- A uniform first-landing floor on labels reaching `y` and missing the low odd
target `x` lower bounds the mass of starts reaching `y` and missing `x`. -/
theorem addedPredecessorFraction_ge_card_of_lowLandings {R N x y : ℕ} (B : Finset ℕ)
    {c : ℝ} (hx : x ≤ R) (hOdd : Odd x)
    (hB : ∀ a ∈ B, reachesTarget y a ∧ ¬reachesTarget x a)
    (hFloor : ∀ a ∈ B, c ≤ positiveStartsFraction (fun n => firstOddLanding R n = some a) N) :
    c * B.card ≤ positiveStartsFraction (fun n => reachesTarget y n ∧ ¬reachesTarget x n) N := by
  calc
    c * B.card = ∑ _ ∈ B, c := by simp [mul_comm]
    _ ≤ ∑ a ∈ B, positiveStartsFraction (fun n => firstOddLanding R n = some a) N :=
      Finset.sum_le_sum hFloor
    _ ≤ positiveStartsFraction (fun n => reachesTarget y n ∧ ¬reachesTarget x n) N :=
      sum_firstOddLandingFractions_le B _ (fun n a ha hn =>
        ⟨reachesTarget_of_firstOddLanding hn (hB a ha).1,
          fun hit => (hB a ha).2 ((reachesTarget_iff_from_firstOddLanding hn hx hOdd).mp hit)⟩)

#print axioms reachesTarget_iff_from_firstOddLanding
#print axioms reachesTarget_of_firstOddLanding
#print axioms sum_firstOddLandingFractions_le
#print axioms addedPredecessorFraction_ge_card_of_lowLandings

end CollatzConjecture
