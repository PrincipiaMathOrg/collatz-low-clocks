import Mathlib
import Collatz.Community.Ledger.FiniteNearestPowerGaps
import Collatz.Community.Ledger.LagariasJoin
import Collatz.Community.Ledger.LagariasWeakMeasure
import Collatz.Community.Ledger.SiblingExactRange

/-!
# Lagarias weak-measure finite-discharge assembly

Adapter discharging the finite-range hypotheses of the landed
`LagariasWeakMeasure.hpos_weak` / `hneg_weak` (which are stated over
`ℤ`) from the landed natural-number finite lemmas
`FiniteNearestPowerGaps.upper_gap` / `lower_gap` (`2 ≤ a < 119`) and
`LagariasJoin.upper_gap_119` / `lower_gap_119` (`119 ≤ a < 126`).
The conclusions `hpos_final` / `hneg_final` are therefore conditional
only on the weak measure hypotheses with constant `383051` for
`a ≥ 126`.  Those measure hypotheses are explicit hypotheses here;
they are not proved, and no logarithm or Lagarias result is used in
Lean.  Composing with `SiblingExactRange.exact_range` gives the exact
sibling range conditional only on the two weak measure hypotheses.
-/

namespace LagariasWeakMeasureAssembly

/-- Finite upper gap in the integer form required by
`LagariasWeakMeasure.hpos_weak`, discharged from the landed finite
lemmas by the split `a < 119` / `119 ≤ a < 126`. -/
theorem finite_pos_int :
    ∀ a t : ℕ, 2 ≤ a → a < 126 → a ∉ ({3, 5} : Finset ℕ) →
      (3 : ℤ) ^ a < 2 ^ t →
      5 * (3 : ℤ) ^ a < 2 * 2 ^ a * (2 ^ t - 3 ^ a) := by
  intro a t ha2 ha126 hexc hlt
  have h3 : a ≠ 3 := by
    intro h; apply hexc; simp [h]
  have h5 : a ≠ 5 := by
    intro h; apply hexc; simp [h]
  have hlt_nat : 3 ^ a < 2 ^ t := by
    have hcast : ((3 ^ a : ℕ) : ℤ) < ((2 ^ t : ℕ) : ℤ) := by
      push_cast
      exact hlt
    exact_mod_cast hcast
  have hnat : 5 * 3 ^ a < 2 * 2 ^ a * (2 ^ t - 3 ^ a) := by
    by_cases h119 : a < 119
    · exact FiniteNearestPowerGaps.upper_gap ha2 h119 h3 h5 hlt_nat
    · exact LagariasJoin.upper_gap_119 (by omega) ha126 hlt_nat
  have hcast : ((5 * 3 ^ a : ℕ) : ℤ) <
      ((2 * 2 ^ a * (2 ^ t - 3 ^ a) : ℕ) : ℤ) := by
    exact_mod_cast hnat
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (le_of_lt hlt_nat)] at hcast
  push_cast at hcast
  exact hcast

/-- Finite lower gap in the integer form required by
`LagariasWeakMeasure.hneg_weak`, discharged from the landed finite
lemmas by the split `a < 119` / `119 ≤ a < 126`. -/
theorem finite_neg_int :
    ∀ a t : ℕ, 2 ≤ a → a < 126 → a ∉ ({2, 3, 4} : Finset ℕ) →
      (2 : ℤ) ^ t < 3 ^ a →
      13 * (3 : ℤ) ^ a < 2 * 2 ^ a * (3 ^ a - 2 ^ t) := by
  intro a t ha2 ha126 hexc hlt
  have h2 : a ≠ 2 := by
    intro h; apply hexc; simp [h]
  have h3 : a ≠ 3 := by
    intro h; apply hexc; simp [h]
  have h4 : a ≠ 4 := by
    intro h; apply hexc; simp [h]
  have hlt_nat : 2 ^ t < 3 ^ a := by
    have hcast : ((2 ^ t : ℕ) : ℤ) < ((3 ^ a : ℕ) : ℤ) := by
      push_cast
      exact hlt
    exact_mod_cast hcast
  have hnat : 13 * 3 ^ a < 2 * 2 ^ a * (3 ^ a - 2 ^ t) := by
    by_cases h119 : a < 119
    · exact FiniteNearestPowerGaps.lower_gap ha2 h119 h2 h3 h4 hlt_nat
    · exact LagariasJoin.lower_gap_119 (by omega) ha126 hlt_nat
  have hcast : ((13 * 3 ^ a : ℕ) : ℤ) <
      ((2 * 2 ^ a * (3 ^ a - 2 ^ t) : ℕ) : ℤ) := by
    exact_mod_cast hnat
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (le_of_lt hlt_nat)] at hcast
  push_cast at hcast
  exact hcast

/-- `(Hpos)` for all `a ≥ 2`, `a ∉ {3, 5}`, conditional only on the
weak measure hypothesis with constant `383051` for `a ≥ 126`. -/
theorem hpos_final
    (hmeas : ∀ a t : ℕ, 126 ≤ a → 3 ^ a < 2 ^ t →
      3 ^ a < 383051 * a ^ 14 * (2 ^ t - 3 ^ a))
    {a t : ℕ} (ha2 : 2 ≤ a) (h3 : a ≠ 3) (h5 : a ≠ 5)
    (h : 3 ^ a < 2 ^ t) :
    416 * 3 ^ a < 171 * (2 ^ t - 3 ^ a) * 2 ^ a := by
  have hmeas_int : ∀ a t : ℕ, 126 ≤ a → (3 : ℤ) ^ a < 2 ^ t →
      (3 : ℤ) ^ a < 383051 * a ^ 14 * (2 ^ t - 3 ^ a) := by
    intro a t ha126 hlt
    have hlt_nat : 3 ^ a < 2 ^ t := by
      have hcast : ((3 ^ a : ℕ) : ℤ) < ((2 ^ t : ℕ) : ℤ) := by
        push_cast
        exact hlt
      exact_mod_cast hcast
    have hnat := hmeas a t ha126 hlt_nat
    have hcast : ((3 ^ a : ℕ) : ℤ) <
        ((383051 * a ^ 14 * (2 ^ t - 3 ^ a) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (le_of_lt hlt_nat)] at hcast
    push_cast at hcast
    exact hcast
  have hexc : a ∉ ({3, 5} : Finset ℕ) := by simp [h3, h5]
  have hlt_int : (3 : ℤ) ^ a < 2 ^ t := by exact_mod_cast h
  have hint := LagariasWeakMeasure.hpos_weak hmeas_int finite_pos_int
    a t ha2 hexc hlt_int
  have hcast : ((416 * 3 ^ a : ℕ) : ℤ) <
      ((171 * (2 ^ t - 3 ^ a) * 2 ^ a : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (le_of_lt h)]
    push_cast
    exact hint
  exact_mod_cast hcast

/-- `(Hneg)` for all `a ≥ 2`, `a ∉ {2, 3, 4}`, conditional only on
the weak measure hypothesis with constant `2 * 383051` for
`a ≥ 126`. -/
theorem hneg_final
    (hmeas : ∀ a t : ℕ, 126 ≤ a → 2 ^ t < 3 ^ a →
      3 ^ a < 2 * 383051 * a ^ 14 * (3 ^ a - 2 ^ t))
    {a t : ℕ} (ha2 : 2 ≤ a) (h2 : a ≠ 2) (h3 : a ≠ 3) (h4 : a ≠ 4)
    (h : 2 ^ t < 3 ^ a) :
    272 * 3 ^ a < 45 * (3 ^ a - 2 ^ t) * 2 ^ a := by
  have hmeas_int : ∀ a t : ℕ, 126 ≤ a → (2 : ℤ) ^ t < 3 ^ a →
      (3 : ℤ) ^ a < 2 * 383051 * a ^ 14 * (3 ^ a - 2 ^ t) := by
    intro a t ha126 hlt
    have hlt_nat : 2 ^ t < 3 ^ a := by
      have hcast : ((2 ^ t : ℕ) : ℤ) < ((3 ^ a : ℕ) : ℤ) := by
        push_cast
        exact hlt
      exact_mod_cast hcast
    have hnat := hmeas a t ha126 hlt_nat
    have hcast : ((3 ^ a : ℕ) : ℤ) <
        ((2 * 383051 * a ^ 14 * (3 ^ a - 2 ^ t) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (le_of_lt hlt_nat)] at hcast
    push_cast at hcast
    exact hcast
  have hexc : a ∉ ({2, 3, 4} : Finset ℕ) := by simp [h2, h3, h4]
  have hlt_int : (2 : ℤ) ^ t < 3 ^ a := by exact_mod_cast h
  have hint := LagariasWeakMeasure.hneg_weak hmeas_int finite_neg_int
    a t ha2 hexc hlt_int
  have hcast : ((272 * 3 ^ a : ℕ) : ℤ) <
      ((45 * (3 ^ a - 2 ^ t) * 2 ^ a : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (le_of_lt h)]
    push_cast
    exact hint
  exact_mod_cast hcast

/-- Exact sibling range conditional only on the two weak measure
hypotheses, by composition with `SiblingExactRange.exact_range`. -/
theorem exact_range_weak
    (hmeas_pos : ∀ a t : ℕ, 126 ≤ a → 3 ^ a < 2 ^ t →
      3 ^ a < 383051 * a ^ 14 * (2 ^ t - 3 ^ a))
    (hmeas_neg : ∀ a t : ℕ, 126 ≤ a → 2 ^ t < 3 ^ a →
      3 ^ a < 2 * 383051 * a ^ 14 * (3 ^ a - 2 ^ t))
    (P h m d p q : ℕ) (B w : ℤ) (hP : 8 ≤ P)
    (htuple : SiblingClockParametric.SiblingClockTuple P h m d p q B w) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w ∧
      w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) :=
  SiblingExactRange.exact_range P h m d p q B w hP htuple
    (fun a t ha2 h3 h5 hlt => hpos_final hmeas_pos ha2 h3 h5 hlt)
    (fun a t ha2 h2 h3 h4 hlt => hneg_final hmeas_neg ha2 h2 h3 h4 hlt)

end LagariasWeakMeasureAssembly
