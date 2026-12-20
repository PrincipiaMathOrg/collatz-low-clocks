import Mathlib

/-
Crossing cap (abstract) for the part "Crossing cap formalization"
(lean-9fdc930d9f55).

Goal text: "Formalize a_c<=s and Delta cap.  Why: Serves zero-sleeve
noDivergentOrbit/noNontrivialCycle."

Honest scope: the concrete a_c / Delta / zero-sleeve definitions
from the source part are not attached.  This file formalizes the
abstract crossing cap for a walk `x : ℕ → ℤ` with `x 0 = 0` and
increments `Δ i = x (i+1) - x i` capped in `[0, 1]`: the crossing
time `a_c` of level `c` satisfies `a_c ≤ s` whenever `x s ≥ c`,
there is no overshoot (`x a_c = c`), the Delta cap bounds total
variation, and `c ≤ a_c`.  Identification with the zero-sleeve
setup remains unproved; no callback is discharged.
-/

namespace CollatzConjecture.CrossingCap

variable {x : ℕ → ℤ}

/-- Delta cap hypothesis: increments lie in `[0, 1]`. -/
def DeltaCap (x : ℕ → ℤ) : Prop :=
  ∀ i, 0 ≤ x (i + 1) - x i ∧ x (i + 1) - x i ≤ 1

/-- The walk is monotone under the Delta cap. -/
theorem monotone_of_deltaCap (h : DeltaCap x) : Monotone x := by
  apply monotone_nat_of_le_succ
  intro i
  have := (h i).1
  linarith

/-- Height bound: `x n ≤ x 0 + n` under the Delta cap. -/
theorem height_le (h : DeltaCap x) (n : ℕ) :
    x n ≤ x 0 + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := (h n).2
    push_cast
    linarith [ih, hstep]

/-- Crossing time of level `c`, given some index reaches it. -/
noncomputable def a_c (x : ℕ → ℤ) (c : ℤ)
    (hex : ∃ n, c ≤ x n) : ℕ :=
  Nat.find hex

theorem le_at_a_c (c : ℤ) (hex : ∃ n, c ≤ x n) :
    c ≤ x (a_c x c hex) :=
  Nat.find_spec hex

/-- Crossing cap: if level `c` is reached by time `s`, the crossing
time satisfies `a_c ≤ s`. -/
theorem a_c_le (c : ℤ) (hex : ∃ n, c ≤ x n) {s : ℕ}
    (hs : c ≤ x s) : a_c x c hex ≤ s :=
  Nat.find_min' hex hs

/-- Before the crossing time the level is not yet reached. -/
theorem lt_before_a_c (c : ℤ) (hex : ∃ n, c ≤ x n) {n : ℕ}
    (hn : n < a_c x c hex) : x n < c := by
  by_contra hle
  push Not at hle
  have hle2 := Nat.find_min' hex hle
  unfold a_c at hn
  omega

/-- No overshoot: with `x 0 ≤ c` and the Delta cap, the walk hits
level `c` exactly at the crossing time, `x a_c = c`. -/
theorem no_overshoot (h : DeltaCap x) (c : ℤ) (hex : ∃ n, c ≤ x n)
    (h0 : x 0 ≤ c) : x (a_c x c hex) = c := by
  rcases Nat.eq_zero_or_pos (a_c x c hex) with hzero | hpos
  · have hle := le_at_a_c (x := x) c hex
    rw [hzero] at hle ⊢
    linarith
  · obtain ⟨m, hm⟩ : ∃ m, a_c x c hex = m + 1 :=
      ⟨a_c x c hex - 1, by omega⟩
    have hbefore : x m < c :=
      lt_before_a_c (x := x) c hex (by omega)
    have hstep := (h m).2
    have hle := le_at_a_c (x := x) c hex
    rw [hm] at hle ⊢
    linarith

/-- Lower bound on crossing time from the Delta cap: reaching level
`c` from `x 0 = 0` needs at least `c` steps (for `c ≥ 0`). -/
theorem c_le_a_c (h : DeltaCap x) (hx0 : x 0 = 0) {c : ℤ}
    (hc : 0 ≤ c) (hex : ∃ n, c ≤ x n) :
    c ≤ (a_c x c hex : ℤ) := by
  have hheight := height_le (x := x) h (a_c x c hex)
  have hle := le_at_a_c (x := x) c hex
  rw [hx0] at hheight
  linarith

/-- Total Delta over `[0, n)` telescopes and is capped by `n`. -/
theorem sum_delta_le (h : DeltaCap x) (n : ℕ) :
    ∑ i ∈ Finset.range n, (x (i + 1) - x i) ≤ n := by
  have hsum : ∑ i ∈ Finset.range n, (x (i + 1) - x i)
      = x n - x 0 := by
    exact Finset.sum_range_sub x n
  rw [hsum]
  have := height_le (x := x) h n
  linarith

/-- Combined crossing cap as stated: `a_c ≤ s` and the Delta cap
bounds the height at crossing by `s`. -/
theorem crossing_cap (h : DeltaCap x) (hx0 : x 0 = 0) {c : ℤ}
    (hc : 0 ≤ c) (hex : ∃ n, c ≤ x n) {s : ℕ} (hs : c ≤ x s) :
    a_c x c hex ≤ s ∧ x (a_c x c hex) = c ∧
      c ≤ (a_c x c hex : ℤ) :=
  ⟨a_c_le c hex hs,
   no_overshoot h c hex (by rw [hx0]; exact hc),
   c_le_a_c h hx0 hc hex⟩

end CollatzConjecture.CrossingCap
