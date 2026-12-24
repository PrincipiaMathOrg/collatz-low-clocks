import Mathlib

/-!
# Helper-clock lemma: slope at most one, splice at an explicit cut

Part `lean-d31ff1805be5`. A helper clock is an integer sequence whose
steps lie in `[-1, 1]` (slope at most one in absolute value). Then:

* the clock value is bounded by the root value plus elapsed steps;
* splicing two helper clocks at an explicit cut `c` — follow the
  first clock up to `c`, then continue with the second clock's
  increments — again has slope at most one, including across the cut;
* the spliced clock agrees with the first clock up to the cut and
  inherits the root bound.

No Row314 helper definition, root verification data, or Collatz
instantiation is claimed; those are separate inputs.
-/

namespace HelperClockSplice

/-- Slope at most one: every step lies in `[-1, 1]`. -/
def SlopeLEOne (f : ℕ → ℤ) : Prop :=
  ∀ n, -1 ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ 1

/-- Root bound: a slope-`≤1` clock grows at most one per step. -/
theorem le_root_add {f : ℕ → ℤ} (hf : SlopeLEOne f) (n : ℕ) :
    f n ≤ f 0 + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (hf n).2
    push_cast
    linarith

/-- Root bound below: a slope-`≤1` clock falls at most one per step. -/
theorem root_sub_le {f : ℕ → ℤ} (hf : SlopeLEOne f) (n : ℕ) :
    f 0 - n ≤ f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (hf n).1
    push_cast
    linarith

/-- Splice of two clocks at the explicit cut `c`: first clock up to
`c`, then second clock's increments from its root. -/
def splice (f g : ℕ → ℤ) (c : ℕ) (n : ℕ) : ℤ :=
  if n ≤ c then f n else f c + (g (n - c) - g 0)

/-- The splice agrees with the first clock up to and including the cut. -/
theorem splice_eq_of_le {f g : ℕ → ℤ} {c n : ℕ} (h : n ≤ c) :
    splice f g c n = f n := by
  rw [splice, if_pos h]

/-- Past the cut, the splice is the cut value plus second-clock growth. -/
theorem splice_eq_of_gt {f g : ℕ → ℤ} {c n : ℕ} (h : c < n) :
    splice f g c n = f c + (g (n - c) - g 0) := by
  rw [splice, if_neg (by omega)]

/-- Splicing preserves slope at most one, including across the cut. -/
theorem slopeLEOne_splice {f g : ℕ → ℤ} {c : ℕ}
    (hf : SlopeLEOne f) (hg : SlopeLEOne g) :
    SlopeLEOne (splice f g c) := by
  intro n
  by_cases h1 : n + 1 ≤ c
  · rw [splice_eq_of_le h1, splice_eq_of_le (by omega)]
    exact hf n
  · by_cases h2 : n ≤ c
    · -- the step across the cut: n = c
      have hn : n = c := by omega
      rw [hn]
      rw [splice_eq_of_le le_rfl, splice_eq_of_gt (by omega)]
      have hstep : c + 1 - c = 1 := by omega
      rw [hstep]
      have h := hg 0
      constructor <;> linarith [h.1, h.2]
    · rw [splice_eq_of_gt (by omega), splice_eq_of_gt (by omega)]
      have hstep : n + 1 - c = (n - c) + 1 := by omega
      rw [hstep]
      have h := hg (n - c)
      constructor <;> linarith [h.1, h.2]

/-- The spliced clock inherits the root bound from the first clock's
root: root verification transfers across the splice. -/
theorem splice_le_root_add {f g : ℕ → ℤ} {c : ℕ}
    (hf : SlopeLEOne f) (hg : SlopeLEOne g) (n : ℕ) :
    splice f g c n ≤ f 0 + n := by
  have h := le_root_add (f := splice f g c) (slopeLEOne_splice (c := c) hf hg) n
  rwa [splice_eq_of_le (Nat.zero_le c)] at h

/-- Two-sided root verification for the spliced clock. -/
theorem splice_root_bounds {f g : ℕ → ℤ} {c : ℕ}
    (hf : SlopeLEOne f) (hg : SlopeLEOne g) (n : ℕ) :
    f 0 - n ≤ splice f g c n ∧ splice f g c n ≤ f 0 + n := by
  constructor
  · have h := root_sub_le (f := splice f g c) (slopeLEOne_splice (c := c) hf hg) n
    rwa [splice_eq_of_le (Nat.zero_le c)] at h
  · exact splice_le_root_add hf hg n

end HelperClockSplice
