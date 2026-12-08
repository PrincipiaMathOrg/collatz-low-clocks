import Collatz.Ledger.ExitSharedMass

/-! # Removing the orbit segments before first low landings -/

namespace CollatzConjecture

open Function

/-- The first odd iterate at most `R`, if the orbit ever visits one. -/
noncomputable def firstOddLanding (R x : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ i, collatzStep^[i] x ≤ R ∧ Odd (collatzStep^[i] x)
    then some (collatzStep^[Nat.find h] x) else none

/-- Every successful landing is an odd iterate in the stated low range. -/
theorem firstOddLanding_some_spec {R x a : ℕ} (ha : firstOddLanding R x = some a) :
    a ≤ R ∧ Odd a ∧ reachesTarget a x := by
  classical
  by_cases h : ∃ i, collatzStep^[i] x ≤ R ∧ Odd (collatzStep^[i] x)
  · simp only [firstOddLanding, dite_eq_left h, Option.some.injEq] at ha
    subst a
    exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, Nat.find h, rfl⟩
  · simp [firstOddLanding, h] at ha

/-- A failed landing, or a low landing from `x` that lies on the orbit from `y`. -/
def landingFailsOrLiesOnOrbit (R y x : ℕ) : Prop :=
  match firstOddLanding R x with
  | none => True
  | some l => reachesTarget l y

/-- The two starts hit a common candidate using only their tails after landing low. -/
def sharesExitAfterLow (R X H x y : ℕ) : Prop :=
  ∃ a b, firstOddLanding R x = some a ∧ firstOddLanding R y = some b ∧
    sharesExitCandidate X H a b

private theorem after_earlier_iterate {n i j : ℕ} (h : i ≤ j) :
    reachesTarget (collatzStep^[j] n) (collatzStep^[i] n) := by
  exact ⟨j - i, by rw [← iterate_add_apply, Nat.sub_add_cancel h]⟩

/-- If truncating either source loses a shared candidate, one source either fails to land
or lands at a point on the other source's full orbit. -/
theorem sharesExitCandidate_imp_afterLow_or_landingOnOrbit {R X H x y : ℕ}
    (h : sharesExitCandidate X H x y) :
    sharesExitAfterLow R X H x y ∨ landingFailsOrLiesOnOrbit R y x ∨
      landingFailsOrLiesOnOrbit R x y := by
  classical
  obtain ⟨z, hz, ⟨i, hi⟩, ⟨j, hj⟩⟩ := h
  by_cases hX : ∃ k, collatzStep^[k] x ≤ R ∧ Odd (collatzStep^[k] x)
  · by_cases hY : ∃ k, collatzStep^[k] y ≤ R ∧ Odd (collatzStep^[k] y)
    · have hx : firstOddLanding R x = some (collatzStep^[Nat.find hX] x) := by
        simp [firstOddLanding, hX]
      have hy : firstOddLanding R y = some (collatzStep^[Nat.find hY] y) := by
        simp [firstOddLanding, hY]
      by_cases hxi : Nat.find hX ≤ i
      · by_cases hyj : Nat.find hY ≤ j
        · refine Or.inl ⟨_, _, hx, hy, z, hz, ?_, ?_⟩
          · simpa only [hi] using after_earlier_iterate (n := x) hxi
          · simpa only [hj] using after_earlier_iterate (n := y) hyj
        · refine Or.inr (Or.inr ?_)
          simp only [landingFailsOrLiesOnOrbit, hy]
          refine ⟨Nat.find hY - j + i, ?_⟩
          rw [iterate_add_apply, hi, ← hj, ← iterate_add_apply,
            Nat.sub_add_cancel (Nat.le_of_not_ge hyj)]
      · refine Or.inr (Or.inl ?_)
        simp only [landingFailsOrLiesOnOrbit, hx]
        refine ⟨Nat.find hX - i + j, ?_⟩
        rw [iterate_add_apply, hj, ← hi, ← iterate_add_apply,
          Nat.sub_add_cancel (Nat.le_of_not_ge hxi)]
    · exact Or.inr (Or.inr (by simp [landingFailsOrLiesOnOrbit, firstOddLanding, hY]))
  · exact Or.inr (Or.inl (by simp [landingFailsOrLiesOnOrbit, firstOddLanding, hX]))

/-- The fraction of ordered pairs of positive starts at most `N` satisfying `P`. -/
noncomputable def pairFraction (P : ℕ → ℕ → Prop) (N : ℕ) : ℝ :=
  (∑ i ∈ Finset.range N, positiveStartsFraction (P (i + 1)) N) / N

/-- The shared exit-candidate probability after truncating both paths at their low landings. -/
noncomputable def sharedExitAfterLowFraction (R X H N : ℕ) : ℝ :=
  pairFraction (sharesExitAfterLow R X H) N

private noncomputable def eventIndicator (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

private theorem fraction_eq_indicator (P : ℕ → Prop) (N : ℕ) :
    positiveStartsFraction P N = (∑ j ∈ Finset.range N, eventIndicator (P (j + 1))) / N := by
  classical
  simp [positiveStartsFraction, eventIndicator]

private theorem pairFraction_eq_indicator (P : ℕ → ℕ → Prop) (N : ℕ) :
    pairFraction P N = ((∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      eventIndicator (P (i + 1) (j + 1))) / N) / N := by
  simp only [pairFraction, fraction_eq_indicator, Finset.sum_div]

private theorem pairFraction_swap (P : ℕ → ℕ → Prop) (N : ℕ) :
    pairFraction (fun x y => P y x) N = pairFraction P N := by
  simp only [pairFraction_eq_indicator]
  rw [Finset.sum_comm]

private theorem pairFraction_le_add_three {P Q A B : ℕ → ℕ → Prop} (N : ℕ)
    (h : ∀ x y, P x y → Q x y ∨ A x y ∨ B x y) :
    pairFraction P N ≤ pairFraction Q N + pairFraction A N + pairFraction B N := by
  classical
  simp only [pairFraction_eq_indicator, ← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hp : P (i + 1) (j + 1)
  · rcases h _ _ hp with hq | ha | hb
    · simp only [eventIndicator, hp, hq, ite_true]
      split_ifs <;> norm_num
    · simp only [eventIndicator, hp, ha, ite_true]
      split_ifs <;> norm_num
    · simp only [eventIndicator, hp, hb, ite_true]
      split_ifs <;> norm_num
  · simp only [eventIndicator, hp, ite_false]
    split_ifs <;> norm_num

/-- If every pair in `P` belongs to `A` or `B`, its fraction is at most their sum. -/
theorem pairFraction_le_add_of_or {P A B : ℕ → ℕ → Prop} (N : ℕ)
    (h : ∀ x y, P x y → A x y ∨ B x y) :
    pairFraction P N ≤ pairFraction A N + pairFraction B N := by
  have hzero : pairFraction (fun _ _ => False) N = 0 := by
    simp [pairFraction, positiveStartsFraction]
  simpa only [hzero, zero_add] using
    pairFraction_le_add_three (Q := fun _ _ => False) N (fun x y hp => Or.inr (h x y hp))

/-- The two source choices are independent under the uniform finite sample. -/
theorem pairFraction_rect (A B : ℕ → Prop) (N : ℕ) :
    pairFraction (fun x y => A x ∧ B y) N =
      positiveStartsFraction A N * positiveStartsFraction B N := by
  classical
  have hrow (x : ℕ) : positiveStartsFraction (fun y => A x ∧ B y) N =
      eventIndicator (A x) * positiveStartsFraction B N := by
    by_cases hx : A x <;> simp [hx, eventIndicator, positiveStartsFraction]
  simp only [pairFraction, hrow, ← Finset.sum_mul, fraction_eq_indicator A, div_mul_eq_mul_div]

private theorem pairFraction_le_of_row_bound {P : ℕ → ℕ → Prop} {N : ℕ} {E : ℝ}
    (hE : 0 ≤ E) (h : ∀ x, positiveStartsFraction (P x) N ≤ E) : pairFraction P N ≤ E := by
  by_cases hN : N = 0
  · simpa [pairFraction, hN] using hE
  · have hpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    apply (div_le_iff₀ hpos).2
    simpa only [pairFraction, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm E]
      using Finset.sum_le_sum (s := Finset.range N) (fun i _ => h (i + 1))

/-- A uniform low-landing bound on the visited set of one orbit controls the two discarded
prefixes, with no factor for the number of high candidates. -/
theorem sharedExitFraction_le_afterLow_add {R X H N : ℕ} {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ y, positiveStartsFraction (landingFailsOrLiesOnOrbit R y) N ≤ E) :
    sharedExitFraction X H N ≤ sharedExitAfterLowFraction R X H N + 2 * E := by
  let B := landingFailsOrLiesOnOrbit R
  have hb : pairFraction B N ≤ E := pairFraction_le_of_row_bound hE h
  have hsum := pairFraction_le_add_three N
    (P := sharesExitCandidate X H) (Q := sharesExitAfterLow R X H)
    (A := fun x y => B y x) (B := B)
    (fun _ _ hp => sharesExitCandidate_imp_afterLow_or_landingOnOrbit hp)
  rw [pairFraction_swap B N] at hsum
  change pairFraction (sharesExitCandidate X H) N ≤
    pairFraction (sharesExitAfterLow R X H) N + 2 * E
  exact hsum.trans (by linarith)

/-- Under positive predecessor density, a cofinal upper bound for the shared-exit mass
after low landing suffices if failures and landings on individual orbits also have small mass. -/
theorem noDivergentOrbit_of_smallSharedExitsAfterLow
    (hpred : PositiveUnitPredecessorMass) (H : ℕ → ℕ)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ X₀ N₀ : ℕ, ∃ X ≥ X₀, ∃ N ≥ N₀, ∃ R : ℕ,
      sharedExitAfterLowFraction R X (H X) N < ε ∧
      ∀ y, positiveStartsFraction (landingFailsOrLiesOnOrbit R y) N ≤ ε) :
    NoDivergentOrbit := by
  apply noDivergentOrbit_of_smallSharedExitFractions hpred H
  intro ε hε X₀ N₀
  obtain ⟨X, hX, N, hN, R, hpost, hland⟩ := hsmall (ε / 3) (by positivity) X₀ N₀
  refine ⟨X, hX, N, hN, ?_⟩
  have h := sharedExitFraction_le_afterLow_add (X := X) (H := H X) (by positivity) hland
  linarith

#print axioms firstOddLanding_some_spec
#print axioms sharesExitCandidate_imp_afterLow_or_landingOnOrbit
#print axioms sharedExitFraction_le_afterLow_add
#print axioms noDivergentOrbit_of_smallSharedExitsAfterLow

end CollatzConjecture
