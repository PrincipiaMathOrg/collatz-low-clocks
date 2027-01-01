import Mathlib
import Collatz.Ledger.GapTwoDyadicAdaptive
import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.OneFamilyReduction

/-!
# The one-family comparison as a tower comparison

For a parent `B = 10 + 144 k` of profile (2;1,4) put `w = 1 + 12 k`. Then

* `left_tower`: `T^2 B = 9 w - 1`, so `P B ↔ P (3^2 w - 1)`;
* `right_tower`: `T (9 B - 1) = 27 (6 w - 1) - 1`, so `P (9 B - 1) ↔ P (3^3 (6 w - 1) - 1)`;
* `q_iff_tower`: the comparison `P B ↔ P (9 B - 1)` is the comparison of two tower values
  `P (3^2 w - 1) ↔ P (3^3 (6 w - 1) - 1)`, for every shortcut-invariant `P`, with no rank and no
  Below;
* `invariant_of_tower`: these tower comparisons over `w ≡ 1 mod 12` make a shortcut-invariant `P`
  constant on the positive integers;
* `collatz_iff_tower`: the Collatz conjecture is equivalent to the family
  `T₂ = { ReachesOne (9 w - 1) ↔ ReachesOne (27 (6 w - 1) - 1) : w ≡ 1 mod 12 }`.

So the family of comparisons between tower values `3^g u - 1` at heights `g = 2` and `g = 3` with the
cofactor map `w ↦ 6 w - 1` already has the full strength of the conjecture. What stays open is the
family itself.
-/

namespace CollatzConjecture.OneFamilyTowerForm

open Function

theorem step_even (t : ℕ) : shortcutStep (2 * t) = t := by
  have h : shortcutStep^[1] (2 * t) = t := by
    rw [show 2 * t = 0 + 2 ^ 1 * t by ring, shortcutIterate_add_pow,
      show shortcutStep^[1] 0 = 0 by first | decide | rfl,
      show shortcutSlope 1 0 = 1 by first | decide | rfl]
    ring
  exact h

theorem step_odd (t : ℕ) : shortcutStep (2 * t + 1) = 3 * t + 2 := by
  have h : shortcutStep^[1] (2 * t + 1) = 3 * t + 2 := by
    rw [show 2 * t + 1 = 1 + 2 ^ 1 * t by ring, shortcutIterate_add_pow,
      show shortcutStep^[1] 1 = 2 by first | decide | rfl,
      show shortcutSlope 1 1 = 3 by first | decide | rfl]
    ring
  exact h

/-- Two steps from the parent reach the height-two tower value over `w = 1 + 12 k`. -/
theorem left_value (k : ℕ) :
    shortcutStep (shortcutStep (10 + 144 * k)) = 9 * (1 + 12 * k) - 1 := by
  rw [show 10 + 144 * k = 2 * (5 + 72 * k) by ring, step_even,
    show 5 + 72 * k = 2 * (2 + 36 * k) + 1 by ring, step_odd]
  omega

/-- One step from `9 B - 1` reaches the height-three tower value over `6 w - 1 = 5 + 72 k`. -/
theorem right_value (k : ℕ) :
    shortcutStep (9 * (10 + 144 * k) - 1) = 27 * (6 * (1 + 12 * k) - 1) - 1 := by
  rw [show 9 * (10 + 144 * k) - 1 = 2 * (44 + 648 * k) + 1 by omega, step_odd]
  omega

theorem left_tower {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    P (10 + 144 * k) ↔ P (9 * (1 + 12 * k) - 1) := by
  rw [hp (10 + 144 * k), hp (shortcutStep (10 + 144 * k)), left_value]

theorem right_tower {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    P (9 * (10 + 144 * k) - 1) ↔ P (27 * (6 * (1 + 12 * k) - 1) - 1) := by
  rw [hp (9 * (10 + 144 * k) - 1), right_value]

/-- The comparison on profile (2;1,4) is a comparison of two tower values. -/
theorem q_iff_tower {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)) ↔
      (P (9 * (1 + 12 * k) - 1) ↔ P (27 * (6 * (1 + 12 * k) - 1) - 1)) := by
  rw [left_tower hp k, right_tower hp k]

/-- The tower comparisons over `w ≡ 1 mod 12` make a shortcut-invariant predicate constant. -/
theorem invariant_of_tower {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ∀ w, w % 12 = 1 → (P (9 * w - 1) ↔ P (27 * (6 * w - 1) - 1)))
    (n : ℕ) (pos : 0 < n) : P n ↔ P 1 :=
  OneFamilyReduction.invariant_of_profile214 hp
    (fun k => (q_iff_tower hp k).mpr (h (1 + 12 * k) (by omega))) n pos

theorem reachesOne_step (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

/-- The Collatz conjecture is equivalent to one family of tower comparisons. -/
theorem collatz_iff_tower :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ w, w % 12 = 1 → (ReachesOne (9 * w - 1) ↔ ReachesOne (27 * (6 * w - 1) - 1)) :=
  ⟨fun a w hw => ⟨fun _ => a _ (by omega), fun _ => a _ (by omega)⟩,
    fun h n pos => (invariant_of_tower reachesOne_step h n pos).mpr
      ((reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩)⟩

#print axioms q_iff_tower
#print axioms invariant_of_tower
#print axioms collatz_iff_tower

end CollatzConjecture.OneFamilyTowerForm
