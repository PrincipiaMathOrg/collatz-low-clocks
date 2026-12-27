import Mathlib

/-!
# Block digit policy alpha 33/14, M <= 7e/3 + 134: core

Part `lean-1d61f361c6dd`.  Pointwise interface core:
if every length-14 block has cost at most 33, then every
finite concatenation has total cost at most `33 * n` and
at most `(33/14)` times its length; the margin
`d = ceil(4q/3) + 127` satisfies its two-sided bound; and
the upper endpoint `M <= 7e/3 + 134` follows pointwise
from `M <= d + e + 6` with `q <= e`.  No density or
averaged claim is made (critic note: the open link is
pointwise).

Explicit remaining, not proved here: the DP table giving
max cost 33 over all unit classes mod `3^15`, the
Blocked/upper-ancestor identification, and the sparse
reverse-contact callback link toward
`noDivergentOrbit` and `noNontrivialCycle`.  Collatz is
not proved.
-/

namespace BlockDigitPolicyCore

/-- Pointwise block bound: if every block in a finset
has cost at most 33, the total cost is at most
`33 * (number of blocks)`. -/
theorem total_cost_le {ι : Type} {cost : ι → ℝ}
    {s : Finset ι} (h : ∀ i ∈ s, cost i ≤ 33) :
    ∑ i ∈ s, cost i ≤ 33 * s.card := by
  calc ∑ i ∈ s, cost i ≤ ∑ _i ∈ s, (33 : ℝ) :=
        Finset.sum_le_sum h
    _ = 33 * s.card := by simp [mul_comm]

/-- Alpha form: total cost at most `(33/14)` times the
total length `14 * n`, for every `n`. -/
theorem alpha_bound {total : ℝ} {n : ℕ}
    (h : total ≤ 33 * n) :
    total ≤ (33 / 14 : ℝ) * (14 * n) := by
  have h2 : (33 / 14 : ℝ) * (14 * n) = 33 * n := by
    field_simp
  rw [h2]
  exact h

/-- Exact anchors: `3^15` and the unit count
`2 * 3^14` at that modulus. -/
theorem modulus_anchor :
    (3 : ℕ) ^ 15 = 14348907 ∧ 2 * (3 : ℕ) ^ 14 = 9565938 := by
  norm_num

/-- Margin lower bound: `4q/3 + 127 <= ceil(4q/3) + 127`
as reals, for every `q`. -/
theorem margin_lower (q : ℕ) :
    (4 * q : ℝ) / 3 + 127 ≤
      (Nat.ceil ((4 * q : ℚ) / 3) : ℝ) + 127 := by
  have h : ((4 * q : ℚ) / 3) ≤ Nat.ceil ((4 * q : ℚ) / 3) :=
    Nat.le_ceil _
  have h2 : ((4 * q : ℝ) / 3) ≤
      (Nat.ceil ((4 * q : ℚ) / 3) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at this
    convert this using 2
  linarith

/-- Margin upper bound: `ceil(4q/3) + 127 <= 4q/3 + 128`
as reals, for every `q`. -/
theorem margin_upper (q : ℕ) :
    (Nat.ceil ((4 * q : ℚ) / 3) : ℝ) + 127 ≤
      (4 * q : ℝ) / 3 + 128 := by
  have hpos : (0 : ℚ) ≤ (4 * q : ℚ) / 3 := by positivity
  have h : (Nat.ceil ((4 * q : ℚ) / 3) : ℚ) <
      (4 * q : ℚ) / 3 + 1 :=
    Nat.ceil_lt_add_one hpos
  have h2 : (Nat.ceil ((4 * q : ℚ) / 3) : ℝ) ≤
      (4 * q : ℝ) / 3 + 1 := by
    have := (Rat.cast_le (K := ℝ)).mpr h.le
    push_cast at this
    convert this using 2
  linarith

/-- Upper endpoint, pointwise: if `M <= d + e + 6` where
`d = ceil(4q/3) + 127` and `q <= e`, then
`M <= 7e/3 + 134`. -/
theorem endpoint_bound {M : ℝ} {q e : ℕ} (hqe : q ≤ e)
    (hM : M ≤ (Nat.ceil ((4 * q : ℚ) / 3) : ℝ) + 127 + e + 6) :
    M ≤ 7 * e / 3 + 134 := by
  have h1 := margin_upper q
  have h2 : (q : ℝ) ≤ e := by exact_mod_cast hqe
  linarith

/-- Blocked plus upper-ancestor count interface: the
cardinality of a union is at most the sum of the
cardinalities, pointwise for every pair of finsets. -/
theorem ancestor_union_le {ι : Type} [DecidableEq ι]
    (a b : Finset ι) :
    (a ∪ b).card ≤ a.card + b.card :=
  Finset.card_union_le a b

/-- Combined pointwise statement: block bound plus
endpoint bound for a single instance. -/
theorem combined {ι : Type} {cost : ι → ℝ} {s : Finset ι}
    {M : ℝ} {q e : ℕ}
    (hcost : ∀ i ∈ s, cost i ≤ 33) (hqe : q ≤ e)
    (hM : M ≤ (Nat.ceil ((4 * q : ℚ) / 3) : ℝ) + 127 + e + 6) :
    (∑ i ∈ s, cost i ≤ (33 / 14 : ℝ) * (14 * s.card)) ∧
      M ≤ 7 * e / 3 + 134 :=
  ⟨alpha_bound (total_cost_le hcost), endpoint_bound hqe hM⟩

end BlockDigitPolicyCore
