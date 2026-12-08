import Collatz.Community.Ledger.TriplingLongEvenReset

/-!
# The plus-five label merges with the nine-times label after ten shortcuts

For `n + 1 = 2^h * u` with `h ≥ 10`, the shortcut orbits of `3*n+5` and `9*n+31`
meet after exactly ten steps, at `729 * 2^(h-10) * u + 2`. No parity or ternary
condition on `u` is needed. Wherever `9*n+31` is already paid (family `normal` of
`TriplingLowerFirstMiddleTriplePlusFive`), this pays `3*n+5` for every height `h ≥ 10`.
-/

namespace CollatzConjecture.TriplingPlusFiveNineMerge

private theorem evenStep (n k : ℕ) (h : n = 2 * k) : shortcutStep n = k := by
  subst h
  unfold shortcutStep
  rw [if_pos (even_two_mul k)]
  omega

private theorem oddStep (n k : ℕ) (h : n = 2 * k + 1) : shortcutStep n = 3 * k + 2 := by
  subst h
  unfold shortcutStep
  rw [if_neg (by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one k)]
  omega

open Function in
/-- Ten shortcuts from `3072*m+2`. -/
theorem left_ten (m : ℕ) : shortcutStep^[10] (3072 * m + 2) = 729 * m + 2 := by
  rw [iterate_succ_apply, evenStep (3072*m+2) (1536*m+1) (by ring),
    iterate_succ_apply, oddStep (1536*m+1) (768*m) (by ring),
    iterate_succ_apply, evenStep (3*(768*m)+2) (1152*m+1) (by ring),
    iterate_succ_apply, oddStep (1152*m+1) (576*m) (by ring),
    iterate_succ_apply, evenStep (3*(576*m)+2) (864*m+1) (by ring),
    iterate_succ_apply, oddStep (864*m+1) (432*m) (by ring),
    iterate_succ_apply, evenStep (3*(432*m)+2) (648*m+1) (by ring),
    iterate_succ_apply, oddStep (648*m+1) (324*m) (by ring),
    iterate_succ_apply, evenStep (3*(324*m)+2) (486*m+1) (by ring),
    iterate_succ_apply, oddStep (486*m+1) (243*m) (by ring),
    iterate_zero_apply]
  ring

open Function in
/-- Ten shortcuts from `9216*m+22`. -/
theorem right_ten (m : ℕ) : shortcutStep^[10] (9216 * m + 22) = 729 * m + 2 := by
  rw [iterate_succ_apply, evenStep (9216*m+22) (4608*m+11) (by ring),
    iterate_succ_apply, oddStep (4608*m+11) (2304*m+5) (by ring),
    iterate_succ_apply, oddStep (3*(2304*m+5)+2) (3456*m+8) (by ring),
    iterate_succ_apply, evenStep (3*(3456*m+8)+2) (5184*m+13) (by ring),
    iterate_succ_apply, oddStep (5184*m+13) (2592*m+6) (by ring),
    iterate_succ_apply, evenStep (3*(2592*m+6)+2) (3888*m+10) (by ring),
    iterate_succ_apply, evenStep (3888*m+10) (1944*m+5) (by ring),
    iterate_succ_apply, oddStep (1944*m+5) (972*m+2) (by ring),
    iterate_succ_apply, evenStep (3*(972*m+2)+2) (1458*m+4) (by ring),
    iterate_succ_apply, evenStep (1458*m+4) (729*m+2) (by ring),
    iterate_zero_apply]

/-- The two labels meet after ten shortcuts whenever `2^10 ∣ n+1`. -/
theorem merge {n h u : ℕ} (fac : n + 1 = 2 ^ h * u) (hh : 10 ≤ h) :
    shortcutStep^[10] (3 * n + 5) = shortcutStep^[10] (9 * n + 31) := by
  have split : 2 ^ h = 1024 * 2 ^ (h - 10) := by
    rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, ← pow_add]
    congr 1
    omega
  set m := 2 ^ (h - 10) * u with hm
  have e : n + 1 = 1024 * m := by rw [fac, split, hm]; ring
  rw [show 3 * n + 5 = 3072 * m + 2 by omega, show 9 * n + 31 = 9216 * m + 22 by omega,
    left_ten, right_ten]

private theorem iterate_iff {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (k x : ℕ) :
    P x ↔ P (shortcutStep^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact (hp x).trans (ih _)

/-- Payment transfer: a paid `9*n+31` pays `3*n+5` at every height `h ≥ 10`. -/
theorem plusFive_of_nine {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n h u : ℕ} (fac : n + 1 = 2 ^ h * u) (hh : 10 ≤ h) (paid : P (9 * n + 31) ↔ P 1) :
    P (3 * n + 5) ↔ P 1 := by
  have l := iterate_iff hp 10 (3 * n + 5)
  have r := iterate_iff hp 10 (9 * n + 31)
  rw [merge fac hh] at l
  exact l.trans (r.symm.trans paid)

#print axioms left_ten
#print axioms right_ten
#print axioms merge
#print axioms plusFive_of_nine

end CollatzConjecture.TriplingPlusFiveNineMerge
