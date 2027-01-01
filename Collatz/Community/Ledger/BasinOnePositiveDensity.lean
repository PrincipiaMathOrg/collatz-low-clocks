import Mathlib
import Collatz.Community.Ledger.InvariantDensity
import Collatz.Ledger.MazurPredecessorDensity

/-!
# The numbers that reach `1` have a positive natural density

`InvariantDensity.reach_one_density` gives a natural density `d` for the starts whose shortcut
orbit reaches `1`. The landed Mazur input `positiveUnitPredecessorMass_fromMazur`, applied to the
target `1`, gives a positive lower bound for the proportion of starts whose Collatz orbit reaches
`1`. Every Collatz orbit through `1` is also a shortcut orbit through `1` (`reach_shortcut`), so
`d > 0`.

* `basin_one_positive_density`: there is `d` with `0 < d ≤ 1` such that the proportion of
  `x < N` whose shortcut orbit reaches `1` tends to `d`.

This supersedes, as a statement about asymptotic proportions, the power lower bounds of
Crandall, Krasikov and Krasikov–Lagarias (`x ^ 0.84`) for the count of `n ≤ x` reaching `1`.
The constant is not effective in any useful sense: the Mazur proof gives `d ≥ 10 ^ (-3.9e146)`.
-/

namespace CollatzConjecture.BasinOnePositiveDensity


open Filter Topology

/-- A Collatz orbit through `1` is a shortcut orbit through `1`. -/
theorem reach_shortcut (i : ℕ) : ∀ n, collatzStep^[i] n = 1 → ∃ k, shortcutStep^[k] n = 1 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro n h
    by_cases hn : n = 1
    · exact ⟨0, by simp [hn]⟩
    rcases i with _ | i
    · exact absurd h hn
    rw [Function.iterate_succ_apply] at h
    by_cases he : Even n
    · obtain ⟨k, hk⟩ := ih i (by omega) _ h
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      have : shortcutStep n = collatzStep n := by simp [shortcutStep, collatzStep, he]
      rwa [this]
    · have c1 : collatzStep n = 3 * n + 1 := by simp [collatzStep, he]
      rw [c1] at h
      rcases i with _ | i
      · have : n = 0 := by simpa using h
        exact absurd (this ▸ (⟨0, rfl⟩ : Even 0)) he
      rw [Function.iterate_succ_apply] at h
      have ho : Even (3 * n + 1) := by
        rcases Nat.not_even_iff_odd.mp he with ⟨m, rfl⟩
        exact ⟨3 * m + 2, by ring⟩
      have c2 : collatzStep (3 * n + 1) = shortcutStep n := by
        simp [collatzStep, shortcutStep, ho, he]
      rw [c2] at h
      obtain ⟨k, hk⟩ := ih i (by omega) _ h
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩

/-- **The basin of `1` has a positive natural density.** -/
theorem basin_one_positive_density : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ Tendsto (fun N : ℕ =>
    (Nat.card {x : ℕ // x < N ∧ ∃ k, shortcutStep^[k] x = 1} : ℝ) / N) atTop (𝓝 d) := by
  classical
  obtain ⟨d, -, d1, hd⟩ := InvariantDensity.reach_one_density
  obtain ⟨δ, hδ, N₀, hN₀⟩ := positiveUnitPredecessorMass_fromMazur 1 one_pos (by norm_num)
  set S : ℕ → Prop := fun x => ∃ k, shortcutStep^[k] x = 1
  have card_eq : ∀ N, Nat.card {x : ℕ // x < N ∧ S x} = ((Finset.range N).filter S).card :=
    fun N => Nat.subtype_card _ (by simp)
  have lower : ∀ N, N₀ ≤ N → 1 ≤ N →
      δ / 2 ≤ (Nat.card {x : ℕ // x < N + 1 ∧ S x} : ℝ) / ((N + 1 : ℕ) : ℝ) := by
    intro N hN hN1
    have h1 := hN₀ N hN
    simp only [predecessorFraction, positiveStartsFraction] at h1
    have sub : ((Finset.range N).filter fun j => reachesTarget 1 (j + 1)).card ≤
        ((Finset.range (N + 1)).filter S).card := by
      refine Finset.card_le_card_of_injOn (fun j => j + 1) ?_ (fun a _ b _ h => by simpa using h)
      intro j hj
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj ⊢
      obtain ⟨i, hi⟩ := hj.2
      exact ⟨by omega, reach_shortcut i _ hi⟩
    rw [card_eq]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hsub : (((Finset.range N).filter fun j => reachesTarget 1 (j + 1)).card : ℝ) ≤
        ((Finset.range (N + 1)).filter S).card := by exact_mod_cast sub
    rw [le_div_iff₀ hNpos] at h1
    rw [le_div_iff₀ (by positivity)]
    push_cast
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have key : δ / 2 * ((N : ℝ) + 1) ≤ δ * N := by
      have := mul_le_mul_of_nonneg_left hN1' hδ.le
      linarith
    linarith
  have hd' : Tendsto (fun N : ℕ => (Nat.card {x : ℕ // x < N + 1 ∧ S x} : ℝ) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 d) := hd.comp (tendsto_add_atTop_nat 1)
  have : δ / 2 ≤ d := ge_of_tendsto hd' (by
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
    exact lower N (le_of_max_le_left hN) (le_of_max_le_right hN))
  exact ⟨d, by linarith, d1, hd⟩

end CollatzConjecture.BasinOnePositiveDensity

#print axioms CollatzConjecture.BasinOnePositiveDensity.basin_one_positive_density
