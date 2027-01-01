import Mathlib

/-!
# S46 entry lemma: abstract core

Part `lean-c0363163745f`.  Step 2 of the paper proof of
`U.entry`, abstractly: if agreement of `P` on `9t` and
`27t` for every odd `t <= k` would force `P y`
(the `Reach.sound` / `Closed` interface), and `¬ P y`,
then some odd `t <= k` is a trit gap.  Plus the
`k = min x z` case arithmetic and the ratio-120 window
bounds used by `U.entry_class`.

Explicit remaining, not proved here: `U`, `Reach`,
`Closed`, `Inv`/`Below` identification with the landed
definitions (the full proof's import chain timed out on
the build server), and the S46 Gap A/B link toward
`noDivergentOrbit` and `noNontrivialCycle`.  Collatz is
not proved.
-/

namespace EntryLemmaCore

/-- Step 2 of `U.entry`, abstractly. -/
theorem entry_of_sound {P : ℕ → Prop} {k y : ℕ}
    (hSound : (∀ t : ℕ, t % 2 = 1 → t ≤ k →
      (P (9 * t) ↔ P (27 * t))) → P y)
    (hn : ¬ P y) :
    ∃ t : ℕ, t % 2 = 1 ∧ t ≤ k ∧
      ((P (9 * t) ∧ ¬ P (27 * t)) ∨
        (P (27 * t) ∧ ¬ P (9 * t))) := by
  by_contra hcon
  apply hn
  apply hSound
  intro t ht htk
  by_cases h9 : P (9 * t) <;> by_cases h27 : P (27 * t)
  · exact ⟨fun _ => h27, fun _ => h9⟩
  · exact absurd ⟨t, ht, htk, Or.inl ⟨h9, h27⟩⟩ hcon
  · exact absurd ⟨t, ht, htk, Or.inr ⟨h27, h9⟩⟩ hcon
  · exact ⟨fun h => absurd h h9, fun h => absurd h h27⟩

/-- `k = min x z` case arithmetic for Step 1. -/
theorem min_cases (x z : ℕ) :
    min x z ≤ x ∧ min x z ≤ z ∧
      (min x z = x ∨ min x z = z) :=
  ⟨min_le_left x z, min_le_right x z, min_choice x z⟩

/-- Odd multiples: `9t` and `27t` are odd when `t` is. -/
theorem odd_multiples {t : ℕ} (ht : t % 2 = 1) :
    (9 * t) % 2 = 1 ∧ (27 * t) % 2 = 1 := by
  constructor <;> omega

/-- Window bounds: `n = 9t` or `27t`, `t` odd,
`t <= k`, and `9k <= 40m` give `0 < n`, `n <= 27k`,
and `n <= 120m` (the ratio-120 window). -/
theorem window_bounds {n t k m : ℕ}
    (hn : n = 9 * t ∨ n = 27 * t)
    (ht : t % 2 = 1) (htk : t ≤ k)
    (hbal : 9 * k ≤ 40 * m) :
    0 < n ∧ n ≤ 27 * k ∧ n ≤ 120 * m := by
  rcases hn with rfl | rfl <;> constructor
  · omega
  · constructor <;> omega
  · omega
  · constructor <;> omega

end EntryLemmaCore
