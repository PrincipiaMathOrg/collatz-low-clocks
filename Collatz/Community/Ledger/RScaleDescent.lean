/- R scale descent arithmetic (lean-c3e8e6d00b0e).

   Exact arithmetic core for the Source-extraction descent scale:
   if `2 * O ≤ 9 * b + 2` and `b ≥ 82` (in fact `b ≥ 7` suffices,
   and `7` is sharp), then the scaled descendant bound
   `(243 * O + 10) / 128` lies strictly below `9 * b - 1`.
   The rational inequality is stated in scaled integer form
   `243 * O + 10 < 128 * (9 * b - 1)`, which is equivalent over Q.

   Identification of actual Shield descendants with values bounded by
   `(243 * O + 10) / 128`, and the Source-extraction composition at
   actual rank, remain explicit external links: `descendant_lt` takes
   the bound `128 * x ≤ 243 * O + 10` as a hypothesis.  No callback
   is discharged. -/

namespace RScaleDescent

/-- Scaled form of `(243 * O + 10) / 128 < 9 * b - 1` under the
part's hypotheses `b ≥ 82` and `2 * O ≤ 9 * b + 2`. -/
theorem scaled_lt {b O : Nat} (hb : 82 ≤ b) (hO : 2 * O ≤ 9 * b + 2) :
    243 * O + 10 < 128 * (9 * b - 1) := by
  omega

/-- The threshold `b ≥ 7` already suffices. -/
theorem scaled_lt_of_seven_le {b O : Nat} (hb : 7 ≤ b)
    (hO : 2 * O ≤ 9 * b + 2) :
    243 * O + 10 < 128 * (9 * b - 1) := by
  omega

/-- Sharpness: at `b = 6`, `O = 28` satisfies `2 * O ≤ 9 * b + 2`
but the scaled bound is not below `9 * b - 1`. -/
theorem sharp_six :
    2 * 28 ≤ 9 * 6 + 2 ∧ ¬ 243 * 28 + 10 < 128 * (9 * 6 - 1) := by
  decide

/-- Quantitative margin: twice the scaled gap
`128 * (9 * b - 1) - (243 * O + 10)` is at least `117 * b - 762`
(integer form, no truncated subtraction). -/
theorem margin_ge {b O : Nat} (hO : 2 * O ≤ 9 * b + 2) :
    117 * b ≤ 2 * (128 * (9 * b - 1)) - 2 * (243 * O + 10) + 762 := by
  omega

/-- Descendant consumer: any natural descendant value `x` bounded by
the scaled quantity, `128 * x ≤ 243 * O + 10`, lies strictly below
`9 * b - 1`.  That actual Shield descendants satisfy this bound is
the explicit external identification. -/
theorem descendant_lt {b O x : Nat} (hb : 82 ≤ b)
    (hO : 2 * O ≤ 9 * b + 2) (hx : 128 * x ≤ 243 * O + 10) :
    x < 9 * b - 1 := by
  have h := scaled_lt hb hO
  omega

/-- Predicate form: every member of an abstract descendant family
bounded by the scaled quantity lies below `9 * b - 1`. -/
theorem all_descendants_lt {b O : Nat} {D : Nat → Prop} (hb : 82 ≤ b)
    (hO : 2 * O ≤ 9 * b + 2)
    (hD : ∀ x, D x → 128 * x ≤ 243 * O + 10) :
    ∀ x, D x → x < 9 * b - 1 :=
  fun x hx => descendant_lt hb hO (hD x hx)

/-- Monotonicity in the owner scale: replacing `O` by any smaller
`O'` preserves the scaled bound. -/
theorem scaled_lt_of_le {b O O' : Nat} (hb : 82 ≤ b)
    (hO : 2 * O ≤ 9 * b + 2) (h : O' ≤ O) :
    243 * O' + 10 < 128 * (9 * b - 1) := by
  have := scaled_lt hb hO
  omega

#print axioms scaled_lt
#print axioms scaled_lt_of_seven_le
#print axioms sharp_six
#print axioms margin_ge
#print axioms descendant_lt
#print axioms all_descendants_lt
#print axioms scaled_lt_of_le

end RScaleDescent
