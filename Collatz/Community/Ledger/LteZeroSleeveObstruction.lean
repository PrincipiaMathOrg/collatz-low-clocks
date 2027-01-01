import Mathlib.Tactic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace CollatzConjecture.LteZeroSleeveObstruction

/-- 2-adic LTE for `3^l - 1`, even exponent: the exact valuation
is `v₂(l) + 2`.  In particular it is `O(log l)`, so appending a
fixed block cannot force unbounded `l` through a divisibility
`2^h ∣ 3^l - 1` with `h` growing faster than `log l`. -/
theorem multiplicity_three_pow_sub_one_even {l : ℕ} (hl : 0 < l)
    (heven : Even l) :
    multiplicity 2 (3 ^ l - 1) = multiplicity 2 l + 2 := by
  have h := Nat.multiplicity_pow_two_sub_pow (x := 3) (y := 1)
    (hyx := by decide) (hxy := by decide) (hx := by decide)
    (hn := by omega) (hneven := heven)
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h4 : multiplicity 2 4 = 2 := by
    simpa [pow_two] using (Nat.multiplicity_prime_pow (p := 2) 2)
  have h2 : multiplicity 2 2 = 1 := by
    simpa using (Nat.multiplicity_prime_pow (p := 2) 1)
  norm_num at h
  omega

/-- Divisibility form: if `2^k ∣ 3^l - 1` with `l` even and
positive, then `2^k ≤ 4 * l`.  No fixed-block iteration can
make the required 2-adic depth grow faster than the length. -/
theorem two_pow_le_of_dvd_three_pow_sub_one_even {l k : ℕ}
    (hl : 0 < l) (heven : Even l) (hk : 2 ^ k ∣ 3 ^ l - 1) :
    2 ^ k ≤ 4 * l := by
  have hne : 3 ^ l - 1 ≠ 0 := by
    have : 1 < 3 ^ l := one_lt_pow₀ (by norm_num) (by omega)
    omega
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hk_le : k ≤ multiplicity 2 (3 ^ l - 1) :=
    (multiplicity_dvd_iff_le (p := 2) (a := 3 ^ l - 1) (n := k) hne).1 hk
  rw [multiplicity_three_pow_sub_one_even hl heven] at hk_le
  calc 2 ^ k ≤ 2 ^ (multiplicity 2 l + 2) :=
        pow_le_pow_right₀ (by norm_num) hk_le
    _ = 4 * 2 ^ multiplicity 2 l := by rw [pow_add]; norm_num; ring
    _ ≤ 4 * l := by
        gcongr
        exact Nat.le_of_dvd hl (pow_multiplicity_dvd (a := 2) (b := l))

/-- Odd exponent: `4 ∤ 3^l - 1`, so the valuation is at most `1`. -/
theorem four_not_dvd_three_pow_sub_one_odd {l : ℕ} (hl : Odd l) :
    ¬ 4 ∣ 3 ^ l - 1 := by
  intro hdvd
  have hle : 1 ≤ 3 ^ l := Nat.one_le_pow l 3 (by norm_num)
  have hcast : ((3 ^ l - 1 : ℕ) : ZMod 4) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 hdvd
  rw [Nat.cast_sub hle, Nat.cast_pow] at hcast
  norm_num at hcast
  have h3 : (3 : ZMod 4) ^ l = -1 := by
    have h : (3 : ZMod 4) = -1 := by decide
    rw [h]
    exact hl.neg_one_pow
  rw [h3] at hcast
  exact absurd hcast (by decide)

end CollatzConjecture.LteZeroSleeveObstruction
