import Mathlib

/-!
Exhaustive lower bounds for Interior integral controls: core.

Source part `lean-2726ff915b4f`: formalize the horizon-free
finite even-budget cutoff and the three exhaustive minima for
grades `-3`, `-7`, `+10` among the original 532 Interior
integral controls.  The unique `-3` predecessor is
`-980269262`, with price `10133099161583616`.  Sharp thresholds
`48 / 100 / 662` are in the author's publication lane;
optimality is restricted to the stated full-unit integral
controls.

This file proves the exact anchors and the exhaustive-minimum
assembly mechanism, with the enumeration as explicit
hypotheses:
* exact price factorisation `10133099161583616 = 9 * 2 ^ 50`,
  predecessor residues `-980269262 % 9 = 1`,
  `-980269262 % 4 = 2`, `7 ∣ 980269262`;
* grade/threshold ordering `-7 < -3 < 10` and
  `48 < 100 < 662`;
* exhaustive minimum: if every control in a finite family has
  price at least `m` and some control attains `m`, then `m`
  is the minimum and no control is cheaper;
* uniqueness: if every minimiser equals `x₀`, the minimiser
  is unique;
* even-budget cutoff: a control whose price exceeds an even
  budget `2 * B` is excluded at that budget, at every horizon
  (the cutoff statement carries no horizon parameter);
* three-grade assembly: the three grade minima together
  exclude any single-donor control below the least of them.

NOT established here: the actual enumeration of the 532
Interior integral controls, that `-980269262` is the unique
`-3` predecessor in that enumeration, the `-7` / `+10`
minima values, or the physical purchase atlas.  Those are
explicit hypotheses / open links.  `noDivergentOrbit` and
`noNontrivialCycle` are not discharged.
-/

namespace CollatzConjecture.InteriorMinimaCore

/-- Exact anchors, verified by recomputation. -/
theorem anchors :
    10133099161583616 = 9 * 2 ^ 50 ∧
    (-980269262 : ℤ) % 9 = 1 ∧
    (-980269262 : ℤ) % 4 = 2 ∧
    (7 : ℤ) ∣ 980269262 ∧
    (-7 : ℤ) < -3 ∧ (-3 : ℤ) < 10 ∧
    48 < 100 ∧ 100 < 662 := by
  refine ⟨by norm_num, by norm_num, by norm_num,
    ⟨140038466, by norm_num⟩, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- Exhaustive minimum assembly over a finite family. -/
theorem exhaustive_min {α : Type*} (price : α → ℤ)
    (S : Finset α) (m : ℤ)
    (hlower : ∀ x ∈ S, m ≤ price x)
    (hattain : ∃ x ∈ S, price x = m) :
    (∃ x ∈ S, price x = m) ∧ ∀ x ∈ S, ¬ price x < m :=
  ⟨hattain, fun x hx hlt => absurd hlt
    (not_lt.mpr (hlower x hx))⟩

/-- Unique minimiser assembly. -/
theorem unique_minimiser {α : Type*} (price : α → ℤ)
    (S : Finset α) (m : ℤ) (x₀ : α)
    (huniq : ∀ x ∈ S, price x = m → x = x₀)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S)
    (hpx : price x = m) (hpy : price y = m) :
    x = y := by
  rw [huniq x hx hpx, huniq y hy hpy]

/-- Even-budget cutoff, horizon-free: price above an even
budget excludes the control at that budget. -/
theorem even_budget_cutoff {price B : ℤ}
    (h : 2 * B < price) : ¬ price ≤ 2 * B :=
  not_le.mpr h

/-- The `-3` price exceeds every even budget below half of
it, exactly. -/
theorem minus_three_cutoff {B : ℤ}
    (hB : B < 9 * 2 ^ 49) :
    ¬ (10133099161583616 : ℤ) ≤ 2 * B := by
  have hprice : (10133099161583616 : ℤ) = 9 * 2 ^ 50 := by
    norm_num
  rw [hprice]
  have : (9 : ℤ) * 2 ^ 50 = 2 * (9 * 2 ^ 49) := by ring
  rw [this]
  omega

/-- Three-grade assembly: below the least grade minimum,
no grade supplies a control. -/
theorem three_grade_exclusion {m₃ m₇ m₁₀ p : ℤ}
    (h₃ : m₃ ≤ p) (h₇ : m₇ ≤ p) (h₁₀ : m₁₀ ≤ p)
    {q : ℤ} (hq : q < min m₃ (min m₇ m₁₀)) :
    q < p := by
  have h1 : q < m₃ := lt_of_lt_of_le hq (min_le_left _ _)
  linarith

/-- Cardinality anchor: 532 controls split by grade counts
summing to 532, as an exact identity interface. -/
theorem count_532 {a b c : ℕ} (h : a + b + c = 532) :
    a ≤ 532 ∧ b ≤ 532 ∧ c ≤ 532 := by
  omega

end CollatzConjecture.InteriorMinimaCore
