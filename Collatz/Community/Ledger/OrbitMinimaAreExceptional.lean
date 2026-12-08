import Collatz.Community.Ledger.ArmSourcesBelow

/-! # Orbit minima are exceptional sources

A `Good` source drops to at most `2 q^(1/16)` at the end of its horizon, which
is below `q` once `q ≥ 3`. So a number at least three that is least on its own
orbit is never `Good`: the orbit minima at most `M` lie, up to `0, 1, 2`, in
the exceptional set `badSources M`. Consequently the arms of an unbounded orbit
that have a visitor at most `M` number at most `3 + #badSources M`.
No outside estimate is used in these statements.
-/

namespace CollatzConjecture
namespace AllClockAncestors

open Function InselmannHeightBand

/-- A number at least three that is least on its shortcut orbit is not `Good`. -/
theorem not_good_of_shortcut_orbit_min {q : ℕ} (hq : 3 ≤ q)
    (hmin : ∀ s, q ≤ shortcutStep^[s] q) : ¬Good q := by
  intro hgood
  have hsmall := good_source_small_at_horizon (by omega : 1 ≤ q) hgood
  have hmr : (q : ℝ) ≤ (shortcutStep^[⌊Real.logb 2 (q : ℝ) / kappa⌋₊] q : ℝ) := by
    exact_mod_cast hmin ⌊Real.logb 2 (q : ℝ) / kappa⌋₊
  have hv : (q : ℝ) ≤ 2 * (q : ℝ) ^ (1 / 16 : ℝ) := hmr.trans hsmall
  have hpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hroot : ((q : ℝ) ^ (1 / 16 : ℝ)) ^ (16 : ℕ) = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num
  have h16 : (q : ℝ) ^ 16 ≤ (2 * (q : ℝ) ^ (1 / 16 : ℝ)) ^ 16 := by gcongr
  rw [mul_pow, hroot] at h16
  have h15 : (q : ℝ) ^ 15 ≤ 2 ^ 16 := by
    have hsplit : (q : ℝ) ^ 16 = (q : ℝ) ^ 15 * q := pow_succ _ _
    rw [hsplit] at h16
    exact le_of_mul_le_mul_right h16 hpos
  have h3 : (3 : ℝ) ^ 15 ≤ (q : ℝ) ^ 15 := by gcongr
  have hbadnum : (3 : ℝ) ^ 15 ≤ 2 ^ 16 := h3.trans h15
  norm_num at hbadnum

/-- The orbit minima at most `M` are `0, 1, 2` or exceptional sources. -/
theorem ordinaryOrbitMinimaUpTo_subset_bad (M : ℕ) :
    ordinaryOrbitMinimaUpTo M ⊆ Finset.range 3 ∪ badSources M := by
  classical
  intro a ha
  have ha' : a ≤ M ∧ ∀ t, a ≤ collatzStep^[t] a := by
    simpa [ordinaryOrbitMinimaUpTo] using ha
  by_cases h3 : a < 3
  · exact Finset.mem_union_left _ (Finset.mem_range.mpr h3)
  · apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, ha'.1⟩, ?_⟩
    apply not_good_of_shortcut_orbit_min (by omega)
    intro s
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate s a
    rw [← hi]
    exact ha'.2 i

theorem card_ordinaryOrbitMinimaUpTo_le_bad (M : ℕ) :
    (ordinaryOrbitMinimaUpTo M).card ≤ 3 + (badSources M).card := by
  classical
  have h1 := Finset.card_le_card (ordinaryOrbitMinimaUpTo_subset_bad M)
  have h2 := Finset.card_union_le (Finset.range 3) (badSources M)
  rw [Finset.card_range] at h2
  omega

/-- **Arms with a low visitor are counted by exceptional sources.** On an
unbounded orbit, the full alternate arms above a common cutoff `M` that have a
visitor at most `M` number at most `3 + #badSources M`. -/
theorem card_fourfold_arms_le_bad_of_low_visitors {r M : ℕ}
    (hescape : ∀ B, ∃ j, B < collatzStep^[j] r) (S : Finset ℕ)
    (hodd : ∀ i ∈ S, Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r))
    (hhigh : ∀ i ∈ S, ∀ t, M < collatzStep^[t] (collatzStep^[i+2] r))
    (hVisits : ∀ i ∈ S, ∃ a ≤ M, reachesTarget (4 * collatzStep^[i+2] r) a) :
    S.card ≤ 3 + (badSources M).card :=
  (card_fourfold_arms_le_minima_of_low_visitors hescape S hodd hhigh hVisits).trans
    (card_ordinaryOrbitMinimaUpTo_le_bad M)

/-- With the exceptional-set bound as an explicit hypothesis, the count of arms
with a visitor at most `M` is at most `3 + C M^(1-D)`. -/
theorem card_fourfold_arms_le_power_of_low_visitors {C D : ℝ}
    (hbad : ∀ X : ℕ, 1 ≤ X → (badSources X).card ≤ C * (X : ℝ) ^ (1 - D))
    {r M : ℕ} (hM : 1 ≤ M)
    (hescape : ∀ B, ∃ j, B < collatzStep^[j] r) (S : Finset ℕ)
    (hodd : ∀ i ∈ S, Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r))
    (hhigh : ∀ i ∈ S, ∀ t, M < collatzStep^[t] (collatzStep^[i+2] r))
    (hVisits : ∀ i ∈ S, ∃ a ≤ M, reachesTarget (4 * collatzStep^[i+2] r) a) :
    (S.card : ℝ) ≤ 3 + C * (M : ℝ) ^ (1 - D) := by
  have h1 := card_fourfold_arms_le_bad_of_low_visitors hescape S hodd hhigh hVisits
  have h2 := hbad M hM
  have h3 : (S.card : ℝ) ≤ 3 + ((badSources M).card : ℝ) := by exact_mod_cast h1
  linarith only [h2, h3]

end AllClockAncestors
end CollatzConjecture
