import Mathlib

namespace CollatzConjecture.PureHalvingIntercept

/-- The additive constant in the affine expression for the shortcut state plus one.
The normalization includes the denominator accumulated by the preceding steps. -/
def step (bias : ℚ) (odd : Bool) : ℚ :=
  if odd then 3*bias/2 else (bias+1)/2

private theorem aboveOne (word : List Bool) {bias : ℚ} (h : 1 < bias) :
    1 < word.foldl step bias := by
  induction word generalizing bias with
  | nil => exact h
  | cons odd tail ih =>
    change 1 < tail.foldl step (step bias odd)
    apply ih
    cases odd <;> simp [step] <;> linarith

theorem evenTail (word : List Bool) {bias : ℚ} (start : 3/4 ≤ bias)
    (finish : word.foldl step bias < 1) :
    ∀ odd ∈ word, odd = false := by
  induction word generalizing bias with
  | nil => simp
  | cons head tail ih =>
    change tail.foldl step (step bias head) < 1 at finish
    cases head with
    | false =>
      have next : (3:ℚ)/4 ≤ step bias false := by
        simp [step]
        linarith
      intro odd member
      rcases List.mem_cons.mp member with eq | inTail
      · exact eq
      · exact ih next finish odd inTail
    | true =>
      have next : 1 < step bias true := by
        simp [step]
        linarith
      exact (not_lt_of_gt (aboveOne tail next) finish).elim

/-- When the first step is even and the final intercept is below one,
the second step is the only possible odd step. -/
theorem afterFirstTwo (second : Bool) (tail : List Bool)
    (finish : (false :: second :: tail).foldl step 0 < 1) :
    ∀ odd ∈ tail, odd = false := by
  have initial : step (step 0 false) second = 3/4 := by
    cases second <;> norm_num [step]
  change tail.foldl step (step (step 0 false) second) < 1 at finish
  rw [initial] at finish
  exact evenTail tail le_rfl finish

#print axioms evenTail
#print axioms afterFirstTwo

end CollatzConjecture.PureHalvingIntercept
