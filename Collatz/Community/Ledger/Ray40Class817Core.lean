import Mathlib

/-!
# Ray-40 class `817 mod 2048`: residue arithmetic core

Exact residue arithmetic for the ray-40 class `817 + 2048 * z`:
every member is odd, congruent to `817` modulo `1024` (the
parent class in the `1841 mod 1024` extension question, since
`1841 = 817 + 1024`), and congruent to `7 + 5 * z` modulo `9`.
The two lifts of `817 mod 1024` to modulo `2048` are exactly
`817` and `1841`.  A conditional stitch form packages the
helper certificate (explicit hypothesis: original-price path
with Source / not-Purchased / no-Funded retained, for every
`z`) into the all-`z` conclusion.

Explicitly NOT established: the helper certificate itself (the
part is explicitly "once found"), `pay_if_original`
instantiation, Remaining removal, or either open step.
-/

namespace CollatzConjecture.Ray40Class817Core

/-- Members of the class are odd. -/
theorem odd_of_class (z : ℕ) : Odd (817 + 2048 * z) := by
  refine ⟨408 + 1024 * z, ?_⟩
  ring

/-- Members reduce to `817` modulo `1024`. -/
theorem mod1024_of_class (z : ℕ) :
    (817 + 2048 * z) % 1024 = 817 := by
  have h : 817 + 2048 * z = 817 + 1024 * (2 * z) := by ring
  rw [h, Nat.add_mul_mod_self_left]

/-- Members are `7 + 5z` modulo `9`, in congruence form. -/
theorem mod9_of_class (z : ℕ) :
    817 + 2048 * z ≡ 7 + 5 * z [MOD 9] := by
  unfold Nat.ModEq
  have h1 : (817 + 2048 * z) % 9 = (7 + 5 * z) % 9 := by
    rw [Nat.add_mod, Nat.mul_mod]
    norm_num
  exact h1

/-- The two lifts of `817 mod 1024` to modulo `2048`. -/
theorem lifts : 817 % 1024 = 817 ∧ 1841 % 1024 = 817 ∧
    1841 = 817 + 1024 := by norm_num

/-- Distinct members are separated by a multiple of `2048`. -/
theorem separated {z w : ℕ} (h : z < w) :
    817 + 2048 * z + 2048 ≤ 817 + 2048 * w := by omega

/-- Conditional stitch: helper certificate for every `z`
(explicit hypothesis) gives the all-`z` original-price
conclusion for an abstract predicate. -/
theorem all_z_of_certificate {P : ℕ → Prop}
    (cert : ∀ z, P (817 + 2048 * z)) :
    ∀ z, P (817 + 2048 * z) :=
  cert

end CollatzConjecture.Ray40Class817Core
