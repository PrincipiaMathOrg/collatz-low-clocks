import Mathlib

/- Conditional survival table for the twisted pair process
   (lean-07e379dd9f5a, note n-3fabb3bf47).

   With `alpha_i = (1/4)(3/4)^(i-1)` and `i, j` iid of law `alpha`,
   the parity masses are `P(i odd) = 4/7` and `P(i even) = 3/7`.
   At a live state with `c = ((d + 1 - 2^h) / 3) mod 3`, the next
   congruence test passes according to the parity predicate `pass`
   below, and its probability is the six-case table
   `25/49, 24/49, 12/49, 9/49, 12/49, 16/49`, hence between
   `9/49` and `25/49`.  This is the exact unsigned-survival barrier:
   signed cancellation is essential.  It does not prove decay of the
   signed quantity, either callback, or Collatz. -/

namespace CollatzConjecture.ConditionalSurvivalTable

/-- Parity mass of the geometric law `alpha_i = (1/4)(3/4)^(i-1)`:
odd indices carry `4/7`, even indices carry `3/7`. -/
def parityWeight (odd : Bool) : ℚ := if odd then 4 / 7 else 3 / 7

/-- Whether the next congruence test passes, in terms of
`c ∈ {0, 1, 2}`, the parity of `h` (`hEven`), and the parities of
the iid draws `i, j` (`iOdd`, `jOdd`).

- `c = 0`: pass iff `h' = h + i - j` is even.
- `c = 1`: pass iff `i` is even and `h'` is odd.
- `c = 2`: pass iff `i` is odd and `h'` is odd. -/
def pass (c : ℕ) (hEven iOdd jOdd : Bool) : Bool :=
  match c with
  | 0 => (iOdd == jOdd) == hEven
  | 1 => (!iOdd) && (jOdd == hEven)
  | 2 => iOdd && (jOdd != hEven)
  | _ => false

/-- Conditional survival probability: sum over the four parity
combinations of the product of parity masses, restricted to the
passing combinations. -/
def survival (c : ℕ) (hEven : Bool) : ℚ :=
  ([(true, true), (true, false), (false, true), (false, false)] :
      List (Bool × Bool)).foldr
    (fun p acc =>
      (if pass c hEven p.1 p.2 then parityWeight p.1 * parityWeight p.2
       else 0) + acc) 0

/-- The exact six-case conditional survival table. -/
theorem survival_table :
    survival 0 true = 25 / 49 ∧ survival 0 false = 24 / 49 ∧
    survival 1 true = 12 / 49 ∧ survival 1 false = 9 / 49 ∧
    survival 2 true = 12 / 49 ∧ survival 2 false = 16 / 49 := by
  norm_num [survival, pass, parityWeight]

/-- Every live state has conditional survival probability between
`9/49` and `25/49`. -/
theorem survival_bounds {c : ℕ} (hc : c ≤ 2) (hEven : Bool) :
    9 / 49 ≤ survival c hEven ∧ survival c hEven ≤ 25 / 49 := by
  interval_cases c <;> cases hEven <;>
    norm_num [survival, pass, parityWeight]

/-- Odd parity mass: `∑' n, alpha_{2n+1} = ∑' n, (1/4)(9/16)^n = 4/7`. -/
theorem odd_parity_mass :
    ∑' n : ℕ, (1 / 4 : ℝ) * (9 / 16) ^ n = 4 / 7 := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Even parity mass: `∑' n, alpha_{2n+2} = ∑' n, (3/16)(9/16)^n = 3/7`. -/
theorem even_parity_mass :
    ∑' n : ℕ, (3 / 16 : ℝ) * (9 / 16) ^ n = 3 / 7 := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- The parity masses used in the table sum to one. -/
theorem parityWeight_add : parityWeight true + parityWeight false = 1 := by
  norm_num [parityWeight]

#print axioms survival_table
#print axioms survival_bounds
#print axioms odd_parity_mass
#print axioms even_parity_mass

end CollatzConjecture.ConditionalSurvivalTable
