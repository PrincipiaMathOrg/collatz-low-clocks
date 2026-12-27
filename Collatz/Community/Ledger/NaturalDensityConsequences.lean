import Mathlib
import Collatz.Reduction
import Collatz.Community.Ledger.TaoNaturalDensity

/-!
# Consequences of the natural-density theorem for counterexamples

For every `ε > 0` there is `Y₀`, which the proof does not compute, such that for every `Y ≥ Y₀`:

* `family_rare`: a family closed under the Collatz step with no positive member `≤ Y` contains at
  most `ε n` of the `N ≤ n`, for every `n`;
* `reach_one_most`: if every positive `m ≤ Y` reaches `1`, then at least `(1 - ε) n` of the `N ≤ n`
  reach `1`, for every `n`;
* `bounded_most`: the same with "has a bounded orbit".

The last two are conditional on a finite check up to `Y`. None of them excludes a cycle or a
divergent orbit.
-/

namespace CollatzConjecture.TaoDensity

open Classical in
theorem family_rare (ε : ℝ) (hε : 0 < ε) : ∃ Y0 : ℕ, ∀ Y, Y0 ≤ Y → ∀ P : ℕ → Prop,
    (∀ m, P m → P (collatzStep m)) → (∀ m, 0 < m → P m → Y < m) → ∀ n : ℕ,
    (((Finset.Icc 1 n).filter P).card : ℝ) ≤ ε * n := by
  obtain ⟨Y0, h⟩ := natural_density_min ε hε
  refine ⟨Y0, fun Y hY P hs hl n => le_trans ?_ (h Y hY n)⟩
  refine Nat.cast_le.mpr (Finset.card_le_card fun N hN => ?_)
  obtain ⟨a, b⟩ := Finset.mem_filter.mp hN
  refine Finset.mem_filter.mpr ⟨a, fun k => hl _
    (iterate_collatzStep_pos (Finset.mem_Icc.mp a).1 k) ?_⟩
  induction k with
  | zero => exact b
  | succ k ih => rw [Function.iterate_succ_apply']; exact hs _ ih

open Classical in
/-- Complement form: a property inherited backwards along the orbit and true up to `Y` is true for
most numbers. -/
theorem most_of_small (ε : ℝ) (hε : 0 < ε) : ∃ Y0 : ℕ, ∀ Y, Y0 ≤ Y → ∀ Q : ℕ → Prop,
    (∀ m, Q (collatzStep m) → Q m) → (∀ m, 0 < m → m ≤ Y → Q m) → ∀ n : ℕ,
    (1 - ε) * n ≤ (((Finset.Icc 1 n).filter Q).card : ℝ) := by
  obtain ⟨Y0, h⟩ := family_rare ε hε
  refine ⟨Y0, fun Y hY Q hs hl n => ?_⟩
  have a := h Y hY (fun m => ¬ Q m) (fun m hm hq => hm (hs m hq))
    (fun m hm hq => not_le.mp fun c => hq (hl m hm c)) n
  have b : (((Finset.Icc 1 n).filter Q).card : ℝ) +
      ((Finset.Icc 1 n).filter fun m => ¬ Q m).card = n := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 n) Q
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact_mod_cast this
  have a' : (((Finset.Icc 1 n).filter fun m => ¬ Q m).card : ℝ) ≤ ε * n := by convert a
  linarith

open Classical in
theorem reach_one_most (ε : ℝ) (hε : 0 < ε) : ∃ Y0 : ℕ, ∀ Y, Y0 ≤ Y →
    (∀ m, 0 < m → m ≤ Y → ∃ k, collatzStep^[k] m = 1) → ∀ n : ℕ,
    (1 - ε) * n ≤ (((Finset.Icc 1 n).filter fun N => ∃ k, collatzStep^[k] N = 1).card : ℝ) := by
  obtain ⟨Y0, h⟩ := most_of_small ε hε
  refine ⟨Y0, fun Y hY hv n => ?_⟩
  have := h Y hY (fun N => ∃ k, collatzStep^[k] N = 1)
    (fun m ⟨k, hk⟩ => ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩) hv n
  convert this

open Classical in
theorem bounded_most (ε : ℝ) (hε : 0 < ε) : ∃ Y0 : ℕ, ∀ Y, Y0 ≤ Y →
    (∀ m, 0 < m → m ≤ Y → ∃ B, ∀ k, collatzStep^[k] m ≤ B) → ∀ n : ℕ,
    (1 - ε) * n ≤ (((Finset.Icc 1 n).filter fun N => ∃ B, ∀ k, collatzStep^[k] N ≤ B).card : ℝ) := by
  obtain ⟨Y0, h⟩ := most_of_small ε hε
  refine ⟨Y0, fun Y hY hv n => ?_⟩
  have := h Y hY (fun N => ∃ B, ∀ k, collatzStep^[k] N ≤ B) (fun m ⟨B, hB⟩ => ⟨max m B, fun k => by
    cases k with
    | zero => exact le_max_left _ _
    | succ k => rw [Function.iterate_succ_apply]; exact (hB k).trans (le_max_right _ _)⟩) hv n
  convert this

end CollatzConjecture.TaoDensity
