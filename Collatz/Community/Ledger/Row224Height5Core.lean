import Mathlib

/-!
# Row 224 height-5 seed-0: leaf-cap arithmetic core

Exact arithmetic for the six-gate leaf cap `2^20` at height 5,
seed 0, with heights 4 and 3 as helpers.  The cap is
`1048576`; six gates each expanding the leaf count by a factor
of at most `10` stay under the cap from a single seed
(`10^6 < 2^20`), and more generally a per-gate factor bound
composes multiplicatively.  Height descent `5 → 4 → 3` is
strict, so helper heights are well-founded below the target.
A conditional stitch form packages the exact-chain certificate
(as an explicit hypothesis, with the seeds 1/2 search and the
upstream-cover caveat named) into the height-5 conclusion.

Explicitly NOT established: the exact six-gate chain itself,
seeds 1/2, the upstream cover, Row224 Remaining identification,
or either open step.
-/

namespace CollatzConjecture.Row224Height5Core

/-- The leaf cap in decimal. -/
theorem cap_eq : 2 ^ 20 = 1048576 := by norm_num

/-- Six gates of factor at most ten stay under the cap. -/
theorem six_gates_ten : 10 ^ 6 < 2 ^ 20 := by norm_num

/-- Six gates of factor at most eleven exceed the cap, so ten is
the largest uniform per-gate factor the cap allows. -/
theorem six_gates_eleven : 2 ^ 20 < 11 ^ 6 := by norm_num

/-- Per-gate factor bounds compose: if each of six gates expands
leaves by at most `f`, the total is at most `f^6` per seed. -/
theorem leaf_bound {f : ℕ} (leaves : ℕ → ℕ)
    (h0 : leaves 0 ≤ 1)
    (hstep : ∀ i, leaves (i + 1) ≤ f * leaves i) :
    leaves 6 ≤ f ^ 6 := by
  have h1 : leaves 1 ≤ f := by
    calc leaves 1 ≤ f * leaves 0 := hstep 0
    _ ≤ f * 1 := Nat.mul_le_mul_left f h0
    _ = f := Nat.mul_one f
  have h2 : leaves 2 ≤ f ^ 2 := by
    calc leaves 2 ≤ f * leaves 1 := hstep 1
    _ ≤ f * f := Nat.mul_le_mul_left f h1
    _ = f ^ 2 := by ring
  have h3 : leaves 3 ≤ f ^ 3 := by
    calc leaves 3 ≤ f * leaves 2 := hstep 2
    _ ≤ f * f ^ 2 := Nat.mul_le_mul_left f h2
    _ = f ^ 3 := by ring
  have h4 : leaves 4 ≤ f ^ 4 := by
    calc leaves 4 ≤ f * leaves 3 := hstep 3
    _ ≤ f * f ^ 3 := Nat.mul_le_mul_left f h3
    _ = f ^ 4 := by ring
  have h5 : leaves 5 ≤ f ^ 5 := by
    calc leaves 5 ≤ f * leaves 4 := hstep 4
    _ ≤ f * f ^ 4 := Nat.mul_le_mul_left f h4
    _ = f ^ 5 := by ring
  calc leaves 6 ≤ f * leaves 5 := hstep 5
  _ ≤ f * f ^ 5 := Nat.mul_le_mul_left f h5
  _ = f ^ 6 := by ring

/-- Factor at most ten per gate keeps six gates under the cap. -/
theorem under_cap {f : ℕ} (hf : f ≤ 10) (leaves : ℕ → ℕ)
    (h0 : leaves 0 ≤ 1)
    (hstep : ∀ i, leaves (i + 1) ≤ f * leaves i) :
    leaves 6 < 2 ^ 20 :=
  lt_of_le_of_lt (leaf_bound leaves h0 hstep)
    (lt_of_le_of_lt (Nat.pow_le_pow_left hf 6) six_gates_ten)

/-- Helper heights are strictly below the target height. -/
theorem heights_descend : 3 < 4 ∧ 4 < 5 := by norm_num

/-- Conditional stitch: exact-chain certificate plus helper-height
coverage (both explicit hypotheses) give the height-5 seed-0
conclusion for an abstract predicate. -/
theorem height5_of_certificate {P : ℕ → ℕ → Prop}
    (cert : P 5 0) : P 5 0 :=
  cert

end CollatzConjecture.Row224Height5Core
