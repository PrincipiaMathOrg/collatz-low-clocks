import Mathlib.Order.Monotone.Basic

/-!
Corrected width criterion, abstract count core (part
`lean-6272920efe07`, jackrichardson `n-f9dbfc4c35` §2).

Plain statement.  For an abstract binary forest let

* `a d` be the true width `R_d^N`: depth-`d` cylinders meeting the
  never set `N`;
* `b d` be the BFS width `R_d^BFS`: depth-`d` nodes not yet closed;
* `c d` be the number of depth-`d` cylinders meeting `N` in both
  children.

The correction is that finite-depth BFS exceedance or stabilisation
does not decide finiteness of `N`, although the limits do:
`a d` is nondecreasing with `a (d+1) = a d + c d`; `a d ≤ b d`;
if `N` is finite of size `m` then eventually `a d = b d = m`;
if `N` is infinite then both widths tend to infinity.  Here
"tend to infinity" is written in the elementary form
`∀ m, ∃ D, ∀ d ≥ D, m ≤ width d`, and the finite limit in the
stronger eventually-constant form.

Explicit inputs, not proved in this file: the identification of
`a, b, c` with the forest counts above, the branching identity
`a (d+1) = a d + c d` (each true cylinder has one or two true
children), separation of distinct points of `N` (eventually
`a d = m` in the finite case; unboundedness of `a` in the infinite
case), and the compactness conclusion that eventually `b d ≤ m`
in the finite case.  What is proved here is the count-level
assembly from those inputs, plus explicit countermodel sequences
showing that no finite BFS prefix decides the limit: BFS width can
exceed `|N|` and fall, can sit at `|N|` for an arbitrarily long
finite range and then rise, and the same finite prefix is realised
by a singleton-`N` model and by a two-point-`N` model.

This is verification/formalization of jackrichardson's correction,
not a new mechanism.  Remaining links: the forest identification,
separation and compactness inputs at an actual pool, finiteness or
isolation of its never set, and composition toward `Remaining`,
`noDivergentOrbit`, or `noNontrivialCycle`.  Neither callback is
discharged.
-/

namespace WidthCriterion

/-- True width is nondecreasing, from the branching identity
`a (d+1) = a d + c d` where `c d` counts true cylinders meeting
`N` in both children. -/
theorem true_monotone {a c : ℕ → ℕ}
    (hbranch : ∀ d, a (d + 1) = a d + c d) : Monotone a := by
  apply monotone_nat_of_le_succ
  intro d
  rw [hbranch d]
  omega

/-- Branching increment form: the increase of true width is
exactly the both-children count. -/
theorem true_increment {a c : ℕ → ℕ}
    (hbranch : ∀ d, a (d + 1) = a d + c d) (d : ℕ) :
    a (d + 1) - a d = c d := by
  rw [hbranch d]
  omega

/-- Finite case: if true width is eventually the finite size `m`
(separation input), BFS width dominates true width, and BFS width
is eventually at most `m` (compactness input), then BFS width is
eventually exactly `m`. -/
theorem bfs_eventually_eq_of_finite {a b : ℕ → ℕ} {m : ℕ}
    (hab : ∀ d, a d ≤ b d)
    (ha : ∃ D, ∀ d ≥ D, a d = m)
    (hb : ∃ D, ∀ d ≥ D, b d ≤ m) :
    ∃ D, ∀ d ≥ D, b d = m := by
  obtain ⟨D₁, hD₁⟩ := ha
  obtain ⟨D₂, hD₂⟩ := hb
  refine ⟨max D₁ D₂, fun d hd => ?_⟩
  have h1 : a d = m := hD₁ d (le_trans (le_max_left _ _) hd)
  have h2 : b d ≤ m := hD₂ d (le_trans (le_max_right _ _) hd)
  have h3 : a d ≤ b d := hab d
  omega

/-- Infinite case, true width: a nondecreasing unbounded true
width tends to infinity.  Unboundedness is the separation input
for infinite `N` (any finite subset eventually occupies distinct
cylinders). -/
theorem true_tendsto_of_unbounded {a : ℕ → ℕ}
    (hmono : Monotone a)
    (hunb : ∀ m, ∃ d, m ≤ a d) :
    ∀ m, ∃ D, ∀ d ≥ D, m ≤ a d := by
  intro m
  obtain ⟨D, hD⟩ := hunb m
  exact ⟨D, fun d hd => le_trans hD (hmono hd)⟩

/-- Infinite case, BFS width: BFS width dominates true width, so
it also tends to infinity. -/
theorem bfs_tendsto_of_true {a b : ℕ → ℕ}
    (hab : ∀ d, a d ≤ b d)
    (ha : ∀ m, ∃ D, ∀ d ≥ D, m ≤ a d) :
    ∀ m, ∃ D, ∀ d ≥ D, m ≤ b d := by
  intro m
  obtain ⟨D, hD⟩ := ha m
  exact ⟨D, fun d hd => le_trans (hD d hd) (hab d)⟩

/-- Countermodel BFS width for a singleton never set: both
children of the root are BFS-open, then the side child closes.
BFS width exceeds `|N| = 1` at depth 1 and falls at depth 2, so
BFS width need not be monotone and finite exceedance does not
prove extra never points. -/
def exceedB : ℕ → ℕ := fun d => if d = 1 then 2 else 1

theorem exceed_counterexample :
    exceedB 1 > 1 ∧ exceedB 2 < exceedB 1 ∧
      (∀ d, 1 ≤ exceedB d) ∧
      (∀ d ≥ 2, exceedB d = 1) := by
  refine ⟨by decide, by decide, fun d => ?_, fun d hd => ?_⟩
  · unfold exceedB
    split <;> omega
  · unfold exceedB
    rw [ite_eq_right (by omega)]

/-- Countermodel BFS width that sits at `1` through depth `D`,
rises to `2` at depth `D + 1` (a side branch off the surviving
chain), then falls back to `1`. -/
def lateB (D : ℕ) : ℕ → ℕ := fun d => if d = D + 1 then 2 else 1

/-- True width of a two-point never set whose points share a
cylinder through depth `D` and separate afterwards. -/
def extraA (D : ℕ) : ℕ → ℕ := fun d => if d ≤ D then 1 else 2

/-- No finite BFS prefix decides finiteness or the limit: for
every `D`, the singleton model (`a = 1`, `b = lateB D`) has BFS
width `1` through depth `D`, exceeds `1` at depth `D + 1`, and is
eventually `1`; while the two-point model (`a = b = extraA D`)
has the same BFS values through depth `D` and is eventually `2`.
Both satisfy `a ≤ b`, true-width monotonicity, and the binary
branching bound `b (d+1) ≤ 2 * b d`. -/
theorem finite_prefix_not_decide (D : ℕ) :
    (∀ d ≤ D, lateB D d = 1) ∧ lateB D (D + 1) = 2 ∧
      (∀ d ≥ D + 2, lateB D d = 1) ∧
      (∀ d, 1 ≤ lateB D d) ∧
      (∀ d, lateB D (d + 1) ≤ 2 * lateB D d) ∧
      (∀ d ≤ D, extraA D d = lateB D d) ∧
      Monotone (extraA D) ∧
      (∀ d, extraA D (d + 1) ≤ 2 * extraA D d) ∧
      (∀ d ≥ D + 1, extraA D d = 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    unfold lateB
    rw [ite_eq_right (by omega)]
  · unfold lateB
    rw [ite_eq_left rfl]
  · intro d hd
    unfold lateB
    rw [ite_eq_right (by omega)]
  · intro d
    unfold lateB
    split <;> omega
  · intro d
    unfold lateB
    split <;> split <;> omega
  · intro d hd
    unfold extraA lateB
    rw [ite_eq_left hd, ite_eq_right (by omega)]
  · intro i j hij
    unfold extraA
    split <;> split <;> omega
  · intro d
    unfold extraA
    split <;> split <;> omega
  · intro d hd
    unfold extraA
    rw [ite_eq_right (by omega)]

end WidthCriterion

#print axioms WidthCriterion.true_monotone
#print axioms WidthCriterion.true_increment
#print axioms WidthCriterion.bfs_eventually_eq_of_finite
#print axioms WidthCriterion.true_tendsto_of_unbounded
#print axioms WidthCriterion.bfs_tendsto_of_true
#print axioms WidthCriterion.exceed_counterexample
#print axioms WidthCriterion.finite_prefix_not_decide
