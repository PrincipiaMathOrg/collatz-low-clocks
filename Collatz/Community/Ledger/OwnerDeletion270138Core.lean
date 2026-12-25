import Mathlib

/-!
# Owner deletion class `h = 270138 mod 524288`: residue core

Exact residue arithmetic for the dyadic family
`h = 270138 + 524288 * t` (`524288 = 2^19`): every member is
even, congruent to `826` modulo `1024`, and congruent to
`3 + 2 * t` modulo `9`.  The Source-exclusion expression
`291 + 1024 * h` is `2t` modulo `3` (divisible by three
exactly when `3 ∣ t`) and congruent to `6` modulo `9` at the
base member, so it is not divisible by `9` there.  The unique dyadic lift to modulo
`2^20` other than the base residue is `794426`.  A conditional
stitch form packages the selector/Keep incidence certificate
(explicit hypothesis) into the family conclusion.

Explicitly NOT established: the three selector/Keep incidences,
the `-59/256` owner Floor fact, `¬Source h` in
`Row314ResidualBuyerRank`, or either open step.
-/

namespace CollatzConjecture.OwnerDeletion270138Core

/-- The modulus is `2^19`. -/
theorem modulus_eq : 524288 = 2 ^ 19 := by norm_num

/-- Members of the family are even. -/
theorem even_of_class (t : ℕ) : Even (270138 + 524288 * t) := by
  refine ⟨135069 + 262144 * t, ?_⟩
  ring

/-- Members reduce to `826` modulo `1024`. -/
theorem mod1024_of_class (t : ℕ) :
    (270138 + 524288 * t) % 1024 = 826 := by
  have h : 270138 + 524288 * t = 826 + 1024 * (263 + 512 * t) := by
    ring
  rw [h, Nat.add_mul_mod_self_left]

/-- Members are `3 + 2t` modulo `9`, in congruence form. -/
theorem mod9_of_class (t : ℕ) :
    270138 + 524288 * t ≡ 3 + 2 * t [MOD 9] := by
  unfold Nat.ModEq
  rw [Nat.add_mod, Nat.mul_mod]
  norm_num

/-- The Source expression modulo three: it is `2t mod 3`, so
three divides it exactly when `3 ∣ t` (exact-verified; it is
not divisible on the whole family). -/
theorem source_expr_mod_three (t : ℕ) :
    (291 + 1024 * (270138 + 524288 * t)) % 3 = (2 * t) % 3 := by
  have h : 291 + 1024 * (270138 + 524288 * t)
      = 276621603 + 536870912 * t := by ring
  rw [h, Nat.add_mod, Nat.mul_mod]
  norm_num

/-- At the base member the Source expression is `6 mod 9`, hence
not divisible by nine. -/
theorem base_not_nine_dvd : ¬ 9 ∣ 291 + 1024 * 270138 := by
  norm_num

/-- The other dyadic lift to modulo `2^20`. -/
theorem other_lift : 270138 + 524288 = 794426 ∧
    794426 % 524288 = 270138 := by norm_num

/-- Conditional stitch: incidence certificate for every `t`
(explicit hypothesis) gives the family conclusion for an
abstract predicate. -/
theorem all_t_of_certificate {P : ℕ → Prop}
    (cert : ∀ t, P (270138 + 524288 * t)) :
    ∀ t, P (270138 + 524288 * t) :=
  cert

end CollatzConjecture.OwnerDeletion270138Core
