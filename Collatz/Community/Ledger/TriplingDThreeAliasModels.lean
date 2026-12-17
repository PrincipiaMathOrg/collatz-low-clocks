import Mathlib

/-! Rational reference orbits for the three minimal D=3 aliases.
These are reference-model statements, not exclusions of positive integer orbits.
The separate finite-itinerary transfer to arbitrary integer certificate trees is
not asserted as a Lean theorem here. -/
namespace CollatzConjecture.TriplingDThreeAliasModels
open Function

/-- For an odd-denominator rational, parity is the parity of its numerator. -/
def modelStep (q : ℚ) : ℚ :=
  if Even q.num then q/2 else (3*q+1)/2

def sourceFrame : Finset ℚ := {(-7/27 : ℚ), (-1/9 : ℚ), (1/9 : ℚ), (1/3 : ℚ), (2/3 : ℚ), (1 : ℚ), (2 : ℚ)}
def aliasFrame : Finset ℚ := {(-260/9 : ℚ), (-22 : ℚ), (-529/27 : ℚ), (-148/9 : ℚ), (-16 : ℚ), (-15 : ℚ), (-44/3 : ℚ), (-130/9 : ℚ), (-1085/81 : ℚ), (-305/27 : ℚ), (-11 : ℚ), (-31/3 : ℚ), (-91/9 : ℚ), (-10 : ℚ), (-74/9 : ℚ), (-8 : ℚ), (-637/81 : ℚ), (-22/3 : ℚ), (-65/9 : ℚ), (-191/27 : ℚ), (-7 : ℚ), (-17/3 : ℚ), (-5 : ℚ), (-37/9 : ℚ), (-4 : ℚ), (-11/3 : ℚ), (-2 : ℚ), (-1 : ℚ)}

theorem source_closed (x : ℚ) (hx : x ∈ sourceFrame) :
    modelStep x ∈ sourceFrame := by
  simp only [sourceFrame, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem alias_closed (x : ℚ) (hx : x ∈ aliasFrame) :
    modelStep x ∈ aliasFrame := by
  simp only [aliasFrame, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem source_above (x : ℚ) (hx : x ∈ sourceFrame) : (-1/3 : ℚ) < x := by
  simp only [sourceFrame, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num

theorem alias_below (x : ℚ) (hx : x ∈ aliasFrame) : x ≤ (-1 : ℚ) := by
  simp only [aliasFrame, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num

private theorem iter_mem (s : Finset ℚ)
    (closed : ∀ x, x ∈ s → modelStep x ∈ s) (x : ℚ) (hx : x ∈ s) (n : ℕ) :
    modelStep^[n] x ∈ s := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
      simpa only [Function.iterate_succ_apply'] using closed _ ih

/-- Every pair of forward lengths is excluded in the reference model. -/
theorem frames_never_merge (x y : ℚ) (hx : x ∈ sourceFrame) (hy : y ∈ aliasFrame)
    (i j : ℕ) : modelStep^[i] x ≠ modelStep^[j] y := by
  have hs := source_above _ (iter_mem _ source_closed x hx i)
  have ha := alias_below _ (iter_mem _ alias_closed y hy j)
  intro h
  rw [h] at hs
  linarith

theorem all_three_reference_obstructions (i j : ℕ) :
    modelStep^[i] (-1/9 : ℚ) ≠ modelStep^[j] (-191/27 : ℚ) ∧
    modelStep^[i] (-7/27 : ℚ) ≠ modelStep^[j] (-637/81 : ℚ) ∧
    modelStep^[i] (-7/27 : ℚ) ≠ modelStep^[j] (-1085/81 : ℚ) := by
  exact ⟨frames_never_merge _ _ (by decide +kernel) (by decide +kernel) i j,
    frames_never_merge _ _ (by decide +kernel) (by decide +kernel) i j,
    frames_never_merge _ _ (by decide +kernel) (by decide +kernel) i j⟩

theorem reference_coordinates :
    (95+216*(-107/243 : ℚ) = -1/9 ∧
      4051+9216*(-107/243 : ℚ) = -191/27 ∧
      641+1458*(-107/243 : ℚ) = -1) ∧
    (379+432*(-640/729 : ℚ) = -7/27 ∧
      8083+9216*(-640/729 : ℚ) = -637/81 ∧
      1279+1458*(-640/729 : ℚ) = -1) ∧
    (203+432*(-343/729 : ℚ) = -7/27 ∧
      8659+18432*(-343/729 : ℚ) = -1085/81 ∧
      685+1458*(-343/729 : ℚ) = -1) := by
  norm_num

#print axioms source_closed
#print axioms alias_closed
#print axioms frames_never_merge
#print axioms all_three_reference_obstructions
#print axioms reference_coordinates
end CollatzConjecture.TriplingDThreeAliasModels
