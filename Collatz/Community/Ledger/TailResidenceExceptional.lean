import Collatz.Community.Ledger.OrbitMinimaAreExceptional

/-! # Low points of a high tail are exceptional sources

If every shortcut iterate of `q ≤ X` stays above `2 X^(1/16)`, then `q` is not
`Good`, because a good source has dropped to at most `2 q^(1/16)` at the end of
its horizon. Hence the points at most `X` on a shortcut orbit whose whole future
stays above `2 X^(1/16)` inject into `badSources X`: after its last exit below
`2 X^(1/16)`, an orbit without repeated values visits `[1, X]` at most
`#badSources X` times. No outside estimate is used.
-/

namespace CollatzConjecture
namespace AllClockAncestors

open Function InselmannHeightBand

/-- A source at most `X` whose whole shortcut orbit stays above `2 X^(1/16)` is not `Good`. -/
theorem not_good_of_tail_above {q X : ℕ} (hq : 1 ≤ q) (hqX : q ≤ X)
    (htail : ∀ s, 2 * (X : ℝ) ^ (1 / 16 : ℝ) < (shortcutStep^[s] q : ℝ)) : ¬Good q := by
  intro hgood
  have hsmall := good_source_small_at_horizon hq hgood
  have hqXr : (q : ℝ) ≤ X := by exact_mod_cast hqX
  have hmono : (q : ℝ) ^ (1 / 16 : ℝ) ≤ (X : ℝ) ^ (1 / 16 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg q) hqXr (by norm_num)
  have hlt := htail ⌊Real.logb 2 (q : ℝ) / kappa⌋₊
  linarith only [hsmall, hmono, hlt]

/-- **Residence bound.** On a shortcut orbit without repeated values, the times
at which the orbit is at most `X` while its whole future stays above
`2 X^(1/16)` number at most `#badSources X`. -/
theorem card_tail_times_le_bad {r X : ℕ}
    (hinj : ∀ i j, shortcutStep^[i] r = shortcutStep^[j] r → i = j) (Tm : Finset ℕ)
    (hle : ∀ t ∈ Tm, shortcutStep^[t] r ≤ X)
    (htail : ∀ t ∈ Tm, ∀ s,
      2 * (X : ℝ) ^ (1 / 16 : ℝ) < (shortcutStep^[s] (shortcutStep^[t] r) : ℝ)) :
    Tm.card ≤ (badSources X).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun t => shortcutStep^[t] r)
  · intro t ht
    have h0 := htail t ht 0
    have hXnn : (0 : ℝ) ≤ (X : ℝ) ^ (1 / 16 : ℝ) :=
      Real.rpow_nonneg (Nat.cast_nonneg X) _
    have hpos : (0 : ℝ) < (shortcutStep^[t] r : ℝ) := by
      have h0' : 2 * (X : ℝ) ^ (1 / 16 : ℝ) < (shortcutStep^[t] r : ℝ) := by
        simpa using h0
      linarith only [h0', hXnn]
    have hposN : 1 ≤ shortcutStep^[t] r := by exact_mod_cast hpos
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hposN, hle t ht⟩,
      not_good_of_tail_above hposN (hle t ht) (htail t ht)⟩
  · intro t1 _ t2 _ heq
    exact hinj t1 t2 heq

/-- With the exceptional-set bound as an explicit hypothesis, such times number
at most `C X^(1-D)`. -/
theorem card_tail_times_le_power {C D : ℝ}
    (hbad : ∀ X : ℕ, 1 ≤ X → (badSources X).card ≤ C * (X : ℝ) ^ (1 - D))
    {r X : ℕ} (hX : 1 ≤ X)
    (hinj : ∀ i j, shortcutStep^[i] r = shortcutStep^[j] r → i = j) (Tm : Finset ℕ)
    (hle : ∀ t ∈ Tm, shortcutStep^[t] r ≤ X)
    (htail : ∀ t ∈ Tm, ∀ s,
      2 * (X : ℝ) ^ (1 / 16 : ℝ) < (shortcutStep^[s] (shortcutStep^[t] r) : ℝ)) :
    (Tm.card : ℝ) ≤ C * (X : ℝ) ^ (1 - D) := by
  have h1 : (Tm.card : ℝ) ≤ ((badSources X).card : ℝ) := by
    exact_mod_cast card_tail_times_le_bad hinj Tm hle htail
  exact h1.trans (hbad X hX)

end AllClockAncestors
end CollatzConjecture
