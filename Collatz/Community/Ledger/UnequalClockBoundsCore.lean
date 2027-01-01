import Collatz.Community.Ledger.UnequalClockFormulaCore

/- Unequal-clock grid exclusion, sixth
   slice (lean-aca38d59d447): exponent
   bounds from the trace formula equation
   `J + 2^k = 3^o` (k = i - l) together
   with `J <= 3^i - 2^i`. Hence
   `2^k <= 3^o`, `3^o + 2^i <= 3^i + 2^k`,
   and `o = i` forces `i <= k` (so a
   non-degenerate exit with `k < i` has
   `o < i`). NOT proved: upper-arm vertex
   list, classification a + b in {E - 1, E},
   grid instantiation; explicit remaining
   inputs. -/

namespace UnequalClockBoundsCore

/-- Lower bound: `2^k <= 3^o`. -/
theorem two_pow_le_three_pow {J k o : Nat}
    (h : J + 2 ^ k = 3 ^ o) :
    2 ^ k ≤ 3 ^ o := by omega

/-- Upper bound: `3^o + 2^i <= 3^i + 2^k`
    over the integers. -/
theorem three_pow_add_le {J k o i : Nat}
    (h : J + 2 ^ k = 3 ^ o)
    (hJ : (J : Int) ≤ 3 ^ i - 2 ^ i) :
    (3 : Int) ^ o + 2 ^ i
      ≤ 3 ^ i + 2 ^ k := by
  have h' : (J : Int) + 2 ^ k = 3 ^ o := by
    exact_mod_cast h
  linarith

/-- Full odd count forces `i <= k`: if
    `o = i` then `2^i <= 2^k`, hence
    `i <= k`. Contrapositive: `k < i`
    implies `o < i` given `o <= i`. -/
theorem full_count_forces {J k i : Nat}
    (h : J + 2 ^ k = 3 ^ i)
    (hJ : (J : Int) ≤ 3 ^ i - 2 ^ i) :
    i ≤ k := by
  have hle : (2 : Int) ^ i ≤ 2 ^ k := by
    have h' : (J : Int) + 2 ^ k = 3 ^ i := by
      exact_mod_cast h
    linarith
  by_contra hlt
  have hk : k + 1 ≤ i := by omega
  have h2 : (2 : Int) ^ (k + 1) ≤ 2 ^ i :=
    pow_le_pow_right₀ (by norm_num) hk
  have hpos : (0 : Int) < 2 ^ k := by positivity
  rw [pow_succ] at h2
  linarith

/-- Non-degenerate exit has `o < i` when
    `k < i` and `o <= i`. -/
theorem odd_count_lt {J k o i : Nat}
    (h : J + 2 ^ k = 3 ^ o)
    (hJ : (J : Int) ≤ 3 ^ i - 2 ^ i)
    (ho : o ≤ i) (hk : k < i) :
    o < i := by
  by_contra hge
  have hoi : o = i := by omega
  subst hoi
  have := full_count_forces h hJ
  omega

/-- Package with upper-arm/classification
    explicit. -/
theorem package {J k o i : Nat}
    (h : J + 2 ^ k = 3 ^ o)
    (hJ : (J : Int) ≤ 3 ^ i - 2 ^ i)
    (upperArm classification : Prop)
    (hu : upperArm) (hc : classification) :
    upperArm ∧ classification ∧
      2 ^ k ≤ 3 ^ o ∧
      (3 : Int) ^ o + 2 ^ i
        ≤ 3 ^ i + 2 ^ k :=
  ⟨hu, hc, two_pow_le_three_pow h,
    three_pow_add_le h hJ⟩

end UnequalClockBoundsCore
