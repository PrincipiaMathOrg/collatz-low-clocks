import Collatz.Community.Ledger.HartSqrtSavingRoute
import Collatz.Ledger.MazurPredecessorDensity

/-! # O1 fails for the label "passes 5" (divergence-controls, Theorem A1)

Let `g n = [the Collatz orbit of n visits 5]`. This is the reach-one label of the divergence world
`R` (`R(2^a) = 2^(a+1)` for `a ≥ 5`, otherwise `T`), up to `{1,2,4,8,16}`. It has one defect
(`FinDefect g 6`), its true colour contains `Pred(5)` and its false colour contains `Pred(32)`
(the orbits of 5 and 32 never meet each other's start). Mazur at `5` and `32` gives both colours
positive lower density, so the landed label-blind Hart route forbids any `k^(-δ)` saving:

`passesFive_no_orient_sqrt_saving`: for every `δ > 0`, `C` and `k₀` there is `k ≥ k₀` with
  `#{n ∈ [2^k, 2^(k+1)) : n passes 5, 3n+2 does not} > C·2^k / k^(1/2+δ)`.

So O1 (`V_k ≤ C 2^k k^(-1/2-δ)`) cannot follow from label-blind inputs: it is false for a
finitely defective label whose world has a divergent orbit. -/

namespace CollatzConjecture.PassesFiveNoSqrtSaving

open Finset CollatzConjecture.AffineCriterion CollatzConjecture.AffineCriterion.OrientAdjPower

/-- The label "the orbit visits 5". -/
noncomputable def passesFive (n : ℕ) : Bool := by
  classical exact decide (reachesTarget 5 n)

theorem passesFive_true_iff (n : ℕ) : passesFive n = true ↔ reachesTarget 5 n := by
  unfold passesFive; by_cases h : reachesTarget 5 n <;> simp [h]

theorem passesFive_false_iff (n : ℕ) : passesFive n = false ↔ ¬ reachesTarget 5 n := by
  unfold passesFive; by_cases h : reachesTarget 5 n <;> simp [h]

theorem step_iff {x : ℕ} (hx : x ≠ 5) : reachesTarget 5 (collatzStep x) ↔ reachesTarget 5 x := by
  constructor
  · rintro ⟨i, h⟩
    exact ⟨i + 1, by rw [Function.iterate_succ_apply]; exact h⟩
  · rintro ⟨i, h⟩
    cases i with
    | zero => exact absurd h hx
    | succ i => exact ⟨i, by rw [Function.iterate_succ_apply] at h; exact h⟩

theorem passesFive_finDefect : FinDefect passesFive 6 := by
  intro x hx
  apply Bool.eq_iff_iff.mpr
  rw [passesFive_true_iff, passesFive_true_iff]
  by_cases he : Even x
  · have e : shortcutStep x = collatzStep x := by simp [shortcutStep, collatzStep, he]
    rw [e]; exact step_iff (by omega)
  · have he' : Even (3 * x + 1) := by
      rw [Nat.not_even_iff_odd] at he
      obtain ⟨r, rfl⟩ := he
      exact ⟨3 * r + 2, by ring⟩
    have e1 : collatzStep x = 3 * x + 1 := by simp [collatzStep, he]
    have e : shortcutStep x = collatzStep (collatzStep x) := by
      rw [e1]; simp [shortcutStep, collatzStep, he, he']
    rw [e, step_iff (by rw [e1]; omega), step_iff (by omega)]

/-- The forward orbit of `32` stays in `{32,16,8,4,2,1}`. -/
theorem orbit32 (t : ℕ) :
    collatzStep^[t] 32 ∈ ({32, 16, 8, 4, 2, 1} : Finset ℕ) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    generalize collatzStep^[t] 32 = y at ih
    simp only [mem_insert, mem_singleton] at ih
    rcases ih with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The forward orbit of `5` stays in `{5,16,8,4,2,1}`. -/
theorem orbit5 (t : ℕ) :
    collatzStep^[t] 5 ∈ ({5, 16, 8, 4, 2, 1} : Finset ℕ) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    generalize collatzStep^[t] 5 = y at ih
    simp only [mem_insert, mem_singleton] at ih
    rcases ih with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem not_five_of_thirtyTwo {n : ℕ} (h32 : reachesTarget 32 n) : ¬ reachesTarget 5 n := by
  rintro ⟨j, hj⟩
  obtain ⟨i, hi⟩ := h32
  rcases le_total i j with hij | hji
  · have : collatzStep^[j - i] 32 = 5 := by
      rw [← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel hij, hj]
    have := orbit32 (j - i)
    rw [‹collatzStep^[j - i] 32 = 5›] at this
    simp at this
  · have : collatzStep^[i - j] 5 = 32 := by
      rw [← hj, ← Function.iterate_add_apply, Nat.sub_add_cancel hji, hi]
    have := orbit5 (i - j)
    rw [‹collatzStep^[i - j] 5 = 32›] at this
    simp at this

/-- Mazur at a target `a` gives positive lower density to any colour containing `Pred(a)`. -/
theorem lower_of_pred {g : ℕ → Bool} {c : Bool} {a : ℕ} (ha : 0 < a) (h3 : ¬ 3 ∣ a)
    (h : ∀ n, reachesTarget a n → g n = c) : HasPosLowerDensity g c := by
  classical
  obtain ⟨δ, hδ, N₀, hmass⟩ := positiveUnitPredecessorMass_fromMazur a ha h3
  refine ⟨δ, hδ, N₀, fun N hN => ?_⟩
  rcases N with _ | N'
  · simp
  · have hN_pos : (0 : ℝ) < ((N' + 1 : ℕ) : ℝ) := by positivity
    have hm := hmass (N' + 1) hN
    unfold predecessorFraction positiveStartsFraction at hm
    have hmul := (le_div_iff₀ hN_pos).mp hm
    refine hmul.trans ?_
    have : ((range (N' + 1)).filter fun j => reachesTarget a (j + 1)) ⊆
        ((range (N' + 1)).filter fun j => g (j + 1) = c) := by
      intro j hj
      rw [mem_filter] at hj ⊢
      exact ⟨hj.1, h _ hj.2⟩
    exact_mod_cast card_le_card this

theorem passesFive_true_dense : HasPosLowerDensity passesFive true :=
  lower_of_pred (a := 5) (by norm_num) (by norm_num) fun n h => (passesFive_true_iff n).mpr h

theorem passesFive_false_dense : HasPosLowerDensity passesFive false :=
  lower_of_pred (a := 32) (by norm_num) (by norm_num) fun n h =>
    (passesFive_false_iff n).mpr (not_five_of_thirtyTwo h)

/-- **Theorem A1.** The label "passes 5" has no `k^(-δ)` orientation saving over `√k` for the pair
`(n, 3n+2)`: O1 is false in the divergence world `R`. -/
theorem passesFive_no_orient_sqrt_saving (δ : ℝ) (hδ : 0 < δ) (C : ℝ) (k₀ : ℕ) :
    ∃ k ≥ k₀, C * (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ) <
      (orientCount passesFive formX form3x2 true false (2 ^ k) : ℝ) := by
  by_contra hne
  push_neg at hne
  exact HartRoute.not_both_pos_lower_density_of_orient_sqrt_saving_uncond passesFive_finDefect
    formX_norm_ne_form3x2_norm δ hδ C k₀ hne ⟨passesFive_true_dense, passesFive_false_dense⟩

#print axioms passesFive_no_orient_sqrt_saving

end CollatzConjecture.PassesFiveNoSqrtSaving
