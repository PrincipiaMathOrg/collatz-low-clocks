import Collatz.Ledger.MixedResiduesMore

/-!
# Merge class identity from one integer witness

Lean part lean-561e3d215731 (asked for by @mali from the (2;2,4) callback-row part).
`T` is the shortcut map `n ↦ n/2` (even), `n ↦ (3n+1)/2` (odd), stated exactly as in the
part, and `oddCount t x` counts the `i < t` with `T^[i] x` odd.  We prove

* `T_iterate_add_pow`:  `T^[t] (x + 2^t * z) = T^[t] x + 3^(oddCount t x) * z`;
* `merge_class_identity`: one integer witness `N` with
  `T^[t] (3^k N - 1) = T^[t] (N - 1)` and `oddCount t (N-1) = oddCount t (3^k N - 1) + k`
  gives the identity on the whole class `N + j*2^t`;
* the instance `k = 8, t = 75, N = 2699` (both sides `1`, odd counts `32` and `40`).

Built on the landed `Collatz.Ledger.MixedResiduesMore` (`shortcutStep`, `shortcutSlope`,
`shortcutIterate_add_pow`): `T = shortcutStep` and `3^(oddCount t x) = shortcutSlope t x`.
-/

namespace CollatzConjecture

namespace MergeClassIdentityOneWitness

open Function

set_option maxRecDepth 100000

/-- The shortcut map, as stated in the part. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The number of `i < t` with `T^[i] x` odd. -/
def oddCount (t x : ℕ) : ℕ := ((Finset.range t).filter (fun i => T^[i] x % 2 = 1)).card

theorem T_eq_shortcutStep : T = shortcutStep := by
  funext n
  simp only [T, shortcutStep, Nat.even_iff]

theorem oddCount_zero (x : ℕ) : oddCount 0 x = 0 := by simp [oddCount]

theorem oddCount_succ (t x : ℕ) :
    oddCount (t + 1) x = (if x % 2 = 1 then 1 else 0) + oddCount t (T x) := by
  simp only [oddCount, Finset.card_filter]
  rw [Finset.sum_range_succ']
  simp only [iterate_succ_apply, iterate_zero, id]
  first
    | exact Nat.add_comm _ _
    | omega
    | (rw [Nat.add_comm]; congr 1)

/-- The odd count is the exponent of the landed translation slope. -/
theorem pow_oddCount_eq_shortcutSlope (t x : ℕ) : 3 ^ oddCount t x = shortcutSlope t x := by
  induction t generalizing x with
  | zero => simp [oddCount_zero, shortcutSlope]
  | succ t ih =>
    rw [oddCount_succ, pow_add, ih, shortcutSlope, T_eq_shortcutStep]
    by_cases h : x % 2 = 1
    · simp [Nat.even_iff, h]
    · have h0 : x % 2 = 0 := by omega
      simp [Nat.even_iff, h0]

/-- Supporting lemma: translation by a full dyadic block. -/
theorem T_iterate_add_pow (t x z : ℕ) :
    T^[t] (x + 2 ^ t * z) = T^[t] x + 3 ^ (oddCount t x) * z := by
  rw [pow_oddCount_eq_shortcutSlope, T_eq_shortcutStep]
  exact shortcutIterate_add_pow t x z

/-- The merge class identity under the weaker hypothesis `1 ≤ N`. -/
theorem merge_class_identity_of_one_le (k t N j : ℕ) (hN : 1 ≤ N)
    (hbase : T^[t] (3 ^ k * N - 1) = T^[t] (N - 1))
    (hodd : oddCount t (N - 1) = oddCount t (3 ^ k * N - 1) + k) :
    T^[t] (3 ^ k * (N + j * 2 ^ t) - 1) = T^[t] (N + j * 2 ^ t - 1) := by
  have h3 : 1 ≤ 3 ^ k * N := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (pow_ne_zero _ (by norm_num)) (by omega))
  have e1 : 3 ^ k * (N + j * 2 ^ t) - 1 = (3 ^ k * N - 1) + 2 ^ t * (3 ^ k * j) := by
    rw [show 3 ^ k * (N + j * 2 ^ t) = 3 ^ k * N + 2 ^ t * (3 ^ k * j) by ring]
    exact Nat.sub_add_comm h3
  have e2 : N + j * 2 ^ t - 1 = (N - 1) + 2 ^ t * j := by
    rw [mul_comm j]
    exact Nat.sub_add_comm hN
  rw [e1, e2, T_iterate_add_pow, T_iterate_add_pow, hbase, hodd, pow_add]
  ring

/-- **Merge class identity from one integer witness** (the statement of the part). -/
theorem merge_class_identity (k t N j : ℕ) (hN : 2 ≤ N)
    (hbase : T^[t] (3 ^ k * N - 1) = T^[t] (N - 1))
    (hodd : oddCount t (N - 1) = oddCount t (3 ^ k * N - 1) + k) :
    T^[t] (3 ^ k * (N + j * 2 ^ t) - 1) = T^[t] (N + j * 2 ^ t - 1) :=
  merge_class_identity_of_one_le k t N j (by omega) hbase hodd

/-! ## The instance `k = 8`, `t = 75`, `N = 2699` -/

theorem instance_target_iterate : T^[75] (3 ^ 8 * 2699 - 1) = 1 := by
  rw [T_eq_shortcutStep]; decide

theorem instance_visitor_iterate : T^[75] (2699 - 1) = 1 := by
  rw [T_eq_shortcutStep]; decide

theorem instance_target_oddCount : oddCount 75 (3 ^ 8 * 2699 - 1) = 32 := by
  have hs : shortcutSlope 75 (3 ^ 8 * 2699 - 1) = 3 ^ 32 := by decide
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 3)
    ((pow_oddCount_eq_shortcutSlope _ _).trans hs)

theorem instance_visitor_oddCount : oddCount 75 (2699 - 1) = 40 := by
  have hs : shortcutSlope 75 (2699 - 1) = 3 ^ 40 := by decide
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 3)
    ((pow_oddCount_eq_shortcutSlope _ _).trans hs)

/-- The instance: for every `j`, both sides agree at clock `75`. -/
theorem merge_instance (j : ℕ) :
    T^[75] (3 ^ 8 * (2699 + j * 2 ^ 75) - 1) = T^[75] (2699 + j * 2 ^ 75 - 1) :=
  merge_class_identity 8 75 2699 j (by norm_num)
    (instance_target_iterate.trans instance_visitor_iterate.symm)
    (by rw [instance_target_oddCount, instance_visitor_oddCount])

/-- The common value of the instance class is `1 + 3^40 * j`. -/
theorem merge_instance_value (j : ℕ) :
    T^[75] (2699 + j * 2 ^ 75 - 1) = 1 + 3 ^ 40 * j := by
  rw [show 2699 + j * 2 ^ 75 - 1 = (2699 - 1) + 2 ^ 75 * j by
      rw [mul_comm j]; exact Nat.sub_add_comm (by norm_num), T_iterate_add_pow,
    instance_visitor_iterate, instance_visitor_oddCount]

end MergeClassIdentityOneWitness

end CollatzConjecture

#print axioms CollatzConjecture.MergeClassIdentityOneWitness.T_iterate_add_pow
#print axioms CollatzConjecture.MergeClassIdentityOneWitness.merge_class_identity
#print axioms CollatzConjecture.MergeClassIdentityOneWitness.merge_instance
#print axioms CollatzConjecture.MergeClassIdentityOneWitness.merge_instance_value
