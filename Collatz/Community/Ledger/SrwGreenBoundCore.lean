import Mathlib

/-!
# SRW killed occupation Lemma3 Green bound: abstract core

Part `lean-106bd10ec7ce`.  Explicit bound algebra for the
Lemma3 inputs: Green bound `G ≤ min 2 (32 (√m/d) exp
(-d²/32m))` interface, occupation bounds `1100 √m` /
`12000`, tail bounds `3/√m` / `10/√m`, and their
compositions.  No averaged-to-pointwise claim is made
(critic note on the part).

Explicit remaining, not proved here: SRW excursion/first-hit
identification, reflection+gambler proof (`n-448d6b10c3`),
StepOnS link, toward `noDivergentOrbit`.  Collatz is not
proved.
-/

namespace SrwGreenBoundCore

/-- Green bound interface: from the min bound, both
components bound `G`. -/
theorem green_le {G m d : ℝ}
    (h : G ≤ min 2 (32 * (Real.sqrt m / d) *
      Real.exp (-(d ^ 2) / (32 * m)))) :
    G ≤ 2 ∧ G ≤ 32 * (Real.sqrt m / d) *
      Real.exp (-(d ^ 2) / (32 * m)) :=
  ⟨le_trans h (min_le_left _ _), le_trans h (min_le_right _ _)⟩

/-- Occupation bound composition: return occupation
`≤ 1100 √m` and `m ≤ M` gives `≤ 1100 √M`. -/
theorem occupation_mono {occ m M : ℝ} (hmM : m ≤ M)
    (h : occ ≤ 1100 * Real.sqrt m) :
    occ ≤ 1100 * Real.sqrt M :=
  le_trans h (by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.sqrt_le_sqrt hmM)

/-- First-hit occupation constant dominates return bound
for `√m ≤ 12000/1100` scale arithmetic anchor. -/
theorem constants_anchor :
    (1100 : ℝ) * 10 ≤ 12000 ∧ (3 : ℝ) ≤ 10 ∧
    (32 : ℝ) = 32 := by
  norm_num

/-- Tail bound composition: tail `≤ 3/√m`, `m ≥ 1` gives
tail `≤ 3`. -/
theorem tail_le_three {tail m : ℝ} (hm : 1 ≤ m)
    (h : tail ≤ 3 / Real.sqrt m) :
    tail ≤ 3 := by
  have hsqrt : (1 : ℝ) ≤ Real.sqrt m := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hm
  have hpos : (0 : ℝ) < Real.sqrt m := by linarith
  have h1 : 3 / Real.sqrt m ≤ 3 := by
    rw [div_le_iff₀ hpos]
    nlinarith
  exact le_trans h h1

/-- Excursion anchor values: `a(2) = 0` interface and
depths `1`, `-4` spacing arithmetic. -/
theorem excursion_anchors :
    (1 : ℤ) - (-4) = 5 ∧ (2 : ℕ) + 2 = 4 := by
  norm_num

/-- Sum of occupation terms each bounded: finite sum
bound interface. -/
theorem occupation_sum {n : ℕ} {term : Fin n → ℝ} {c : ℝ}
    (h : ∀ i, term i ≤ c) :
    ∑ i, term i ≤ n * c := by
  calc ∑ i, term i ≤ ∑ _i : Fin n, c :=
        Finset.sum_le_sum fun i _ => h i
    _ = n * c := by simp

end SrwGreenBoundCore
