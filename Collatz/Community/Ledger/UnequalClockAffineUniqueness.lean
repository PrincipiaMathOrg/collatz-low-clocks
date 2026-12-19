import Collatz.Ledger.MixedResiduesMore
import Mathlib.Tactic
/-!
# Affine uniqueness of unequal-clock meetings of `x` and `9x+2`

A meeting of `x` and `9x+2` at clocks `i` and `k` is an equation
`shortcutStep^[i] x = shortcutStep^[k] (9*x+2)`.

On a dyadic class of modulus `2^m` with `i ≤ m` and `k ≤ m` both sides are affine in the
class parameter: the parity words of the two runs are constant on the class, so by
`shortcutIterate_add_pow` the left side has slope `shortcutSlope i x = 3 ^ oddCount i x`
and the right side has slope `9 * shortcutSlope k (9*x+2) = 3 ^ (oddCount k (9*x+2) + 2)`
scaled by `2 ^ (m-i)` resp. `2 ^ (m-k)`. Two affine maps with different slopes agree in at
most one point, and the slopes coincide exactly when `i = k` and
`oddCount i x = oddCount k (9*x+2) + 2`. Hence outside that one case a meeting is pointwise:
no meeting spreads to a whole dyadic class at the same pair of clocks.

The excluded case is genuinely non-empty (so the hypothesis is not conservative): at
`i = k = 6`, `x = 46` and `x' = 110` both meet, with `oddCount 6 46 = 3` and
`oddCount 6 (9*46+2) = 1`.

Self-contained apart from `Collatz.Ledger.MixedResiduesMore`. No foreign definition is
unfolded: `shortcutStep` and `shortcutSlope` are reached only through `rfl` restatements
(`slope_zero`, `slope_succ`) and through the public `shortcutIterate_add_pow`.
-/

namespace CollatzConjecture

namespace UnequalClockAffineUniqueness

open Function

/-- The number of odd shortcut steps among the first `k` steps starting from `n`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => (if Even n then 0 else 1) + oddCount k (shortcutStep n)

private theorem oddCount_zero (n : ℕ) : oddCount 0 n = 0 := rfl

private theorem oddCount_succ (k n : ℕ) :
    oddCount (k + 1) n = (if Even n then 0 else 1) + oddCount k (shortcutStep n) := rfl

private theorem slope_zero (n : ℕ) : shortcutSlope 0 n = 1 := rfl

private theorem slope_succ (k n : ℕ) :
    shortcutSlope (k + 1) n = (if Even n then 1 else 3) * shortcutSlope k (shortcutStep n) :=
  rfl

/-- The translation slope of a `k`-step shortcut run is `3` to the power of its odd count. -/
theorem slope_eq_three_pow (k n : ℕ) : shortcutSlope k n = 3 ^ oddCount k n := by
  induction k generalizing n with
  | zero => rw [slope_zero, oddCount_zero, pow_zero]
  | succ k ih =>
    rw [slope_succ, ih, oddCount_succ, pow_add]
    split_ifs <;> simp

/-- Splitting `2 ^ m` at an exponent `i ≤ m`. -/
private theorem pow_split {i m : ℕ} (hi : i ≤ m) (t : ℕ) :
    2 ^ m * t = 2 ^ i * (2 ^ (m - i) * t) := by
  rw [show (2 : ℕ) ^ i * (2 ^ (m - i) * t) = 2 ^ (i + (m - i)) * t by rw [pow_add]; ring,
    show i + (m - i) = m from by omega]

/-- The affine form of `9 * (x + 2^m t) + 2` relative to the clock `k ≤ m`. -/
private theorem nine_split {k m : ℕ} (hk : k ≤ m) (x t : ℕ) :
    9 * (x + 2 ^ m * t) + 2 = (9 * x + 2) + 2 ^ k * (9 * (2 ^ (m - k) * t)) := by
  rw [show 9 * (x + 2 ^ m * t) + 2 = (9 * x + 2) + 9 * (2 ^ m * t) by ring, pow_split hk t]
  ring

/-- The translation slope is constant on the dyadic class of its own clock. -/
theorem slope_add_pow (k r t : ℕ) :
    shortcutSlope k (r + 2 ^ k * t) = shortcutSlope k r := by
  have h1 := shortcutIterate_add_pow k r (t + 1)
  have h2 := shortcutIterate_add_pow k r t
  have h3 := shortcutIterate_add_pow k (r + 2 ^ k * t) 1
  rw [show r + 2 ^ k * t + 2 ^ k * 1 = r + 2 ^ k * (t + 1) by ring] at h3
  rw [h1, h2] at h3
  rw [show shortcutSlope k r * (t + 1) = shortcutSlope k r * t + shortcutSlope k r by ring,
    mul_one] at h3
  obtain ⟨P, hP⟩ : ∃ P, shortcutSlope k r * t = P := ⟨_, rfl⟩
  rw [hP] at h3
  omega

/-- The odd count is constant on the dyadic class of its own clock. -/
theorem oddCount_add_pow (k r t : ℕ) : oddCount k (r + 2 ^ k * t) = oddCount k r := by
  have h := slope_add_pow k r t
  rw [slope_eq_three_pow, slope_eq_three_pow] at h
  exact Nat.pow_right_injective (by norm_num) h

private theorem oddCount_eq_of_pow {i m : ℕ} (hi : i ≤ m) (x t : ℕ) :
    oddCount i (x + 2 ^ m * t) = oddCount i x := by
  rw [pow_split hi t]
  exact oddCount_add_pow i x _

private theorem oddCount_nine_eq_of_pow {k m : ℕ} (hk : k ≤ m) (x t : ℕ) :
    oddCount k (9 * (x + 2 ^ m * t) + 2) = oddCount k (9 * x + 2) := by
  rw [nine_split hk x t]
  exact oddCount_add_pow k (9 * x + 2) _

private theorem three_pow_mod_two (a : ℕ) : 3 ^ a % 2 = 1 := by
  simp [Nat.pow_mod]

private theorem two_three_aux {a b c d : ℕ} (hbd : b ≤ d)
    (h : 3 ^ a * 2 ^ b = 3 ^ c * 2 ^ d) : a = c ∧ b = d := by
  have hb : (0 : ℕ) < 2 ^ b := by positivity
  have key : 3 ^ a = 3 ^ c * 2 ^ (d - b) := by
    refine Nat.eq_of_mul_eq_mul_right hb ?_
    calc 3 ^ a * 2 ^ b = 3 ^ c * 2 ^ d := h
      _ = 3 ^ c * 2 ^ ((d - b) + b) := by rw [show (d - b) + b = d from by omega]
      _ = 3 ^ c * 2 ^ (d - b) * 2 ^ b := by rw [pow_add]; ring
  have hdb : d - b = 0 := by
    by_contra hne
    have hdvd : 2 ∣ 3 ^ a := by
      rw [key]
      exact (dvd_pow_self 2 hne).mul_left _
    have := three_pow_mod_two a
    omega
  refine ⟨?_, by omega⟩
  rw [hdb, pow_zero, mul_one] at key
  exact Nat.pow_right_injective (by norm_num) key

/-- Unique factorization on `{2, 3}`: the pair of exponents is determined. -/
theorem two_three_inj {a b c d : ℕ} (h : 3 ^ a * 2 ^ b = 3 ^ c * 2 ^ d) :
    a = c ∧ b = d := by
  rcases le_total b d with hbd | hbd
  · exact two_three_aux hbd h
  · obtain ⟨h1, h2⟩ := two_three_aux hbd h.symm
    exact ⟨h1.symm, h2.symm⟩

/-- Core step: a second meeting on the same dyadic class forces the translation to be zero. -/
private theorem core {i k m x t : ℕ} (hi : i ≤ m) (hk : k ≤ m)
    (hx : shortcutStep^[i] x = shortcutStep^[k] (9 * x + 2))
    (hx' : shortcutStep^[i] (x + 2 ^ m * t)
      = shortcutStep^[k] (9 * (x + 2 ^ m * t) + 2))
    (hne : i ≠ k ∨ oddCount i x ≠ oddCount k (9 * x + 2) + 2) :
    t = 0 := by
  by_contra ht
  rw [nine_split hk x t, pow_split hi t, shortcutIterate_add_pow, shortcutIterate_add_pow,
    hx] at hx'
  have hslope := Nat.add_left_cancel hx'
  have hcancel : shortcutSlope i x * 2 ^ (m - i)
      = shortcutSlope k (9 * x + 2) * 9 * 2 ^ (m - k) := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero ht) ?_
    calc shortcutSlope i x * 2 ^ (m - i) * t
        = shortcutSlope i x * (2 ^ (m - i) * t) := by ring
      _ = shortcutSlope k (9 * x + 2) * (9 * (2 ^ (m - k) * t)) := hslope
      _ = shortcutSlope k (9 * x + 2) * 9 * 2 ^ (m - k) * t := by ring
  rw [slope_eq_three_pow, slope_eq_three_pow,
    show (3 : ℕ) ^ oddCount k (9 * x + 2) * 9 = 3 ^ (oddCount k (9 * x + 2) + 2) by
      rw [pow_add]; norm_num] at hcancel
  obtain ⟨ho, hmm⟩ := two_three_inj hcancel
  rcases hne with h | h
  · exact h (by omega)
  · exact h ho

/-- Affine uniqueness, stated at any common dyadic depth `m` above both clocks.

If `x` and `x'` lie in the same class mod `2 ^ m`, both meet `9·+2` at the clocks `i ≤ m`
and `k ≤ m`, and the two slopes differ (`i ≠ k`, or the odd counts differ by other than 2),
then `x = x'`. -/
theorem eq_of_meet_of_le {i k m x x' : ℕ} (hi : i ≤ m) (hk : k ≤ m)
    (hcong : x % 2 ^ m = x' % 2 ^ m)
    (hx : shortcutStep^[i] x = shortcutStep^[k] (9 * x + 2))
    (hx' : shortcutStep^[i] x' = shortcutStep^[k] (9 * x' + 2))
    (hne : i ≠ k ∨ oddCount i x ≠ oddCount k (9 * x + 2) + 2) :
    x = x' := by
  rcases le_total x x' with hle | hle
  · obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp (hcong : Nat.ModEq (2 ^ m) x x')
    have hxx : x' = x + 2 ^ m * t := by
      obtain ⟨A, hA⟩ : ∃ A, 2 ^ m * t = A := ⟨_, rfl⟩
      rw [hA] at ht ⊢
      omega
    subst hxx
    have h0 := core hi hk hx hx' hne
    rw [h0, Nat.mul_zero, Nat.add_zero]
  · obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp (hcong.symm : Nat.ModEq (2 ^ m) x' x)
    have hxx : x = x' + 2 ^ m * t := by
      obtain ⟨A, hA⟩ : ∃ A, 2 ^ m * t = A := ⟨_, rfl⟩
      rw [hA] at ht ⊢
      omega
    subst hxx
    have hne' : i ≠ k ∨ oddCount i x' ≠ oddCount k (9 * x' + 2) + 2 := by
      rcases hne with h | h
      · exact Or.inl h
      · exact Or.inr (by rwa [oddCount_eq_of_pow hi x' t, oddCount_nine_eq_of_pow hk x' t] at h)
    have h0 := core hi hk hx' hx hne'
    rw [h0, Nat.mul_zero, Nat.add_zero]

/-- Affine uniqueness at the stated depth `m = max i k`.

For clocks `i` and `k`: if `x ≡ x' (mod 2 ^ max i k)`, both `x` and `x'` meet `9·+2` at
the clocks `i`, `k`, and either `i ≠ k` or `oddCount i x ≠ oddCount k (9*x+2) + 2`, then
`x = x'`. So an unequal-clock meeting is pointwise on its dyadic class: it does not spread
to a cylinder at the same pair of clocks. -/
theorem eq_of_meet_of_unequal_clock {i k x x' : ℕ}
    (hcong : x % 2 ^ max i k = x' % 2 ^ max i k)
    (hx : shortcutStep^[i] x = shortcutStep^[k] (9 * x + 2))
    (hx' : shortcutStep^[i] x' = shortcutStep^[k] (9 * x' + 2))
    (hne : i ≠ k ∨ oddCount i x ≠ oddCount k (9 * x + 2) + 2) :
    x = x' :=
  eq_of_meet_of_le (le_max_left i k) (le_max_right i k) hcong hx hx' hne

/-- Contrapositive form: two distinct starts of one dyadic class that both meet `9·+2`
at the clocks `i`, `k` force the equal-clock, odd-count-gap-two case. -/
theorem eq_clock_and_gap_two_of_ne {i k x x' : ℕ}
    (hcong : x % 2 ^ max i k = x' % 2 ^ max i k)
    (hx : shortcutStep^[i] x = shortcutStep^[k] (9 * x + 2))
    (hx' : shortcutStep^[i] x' = shortcutStep^[k] (9 * x' + 2))
    (hxx : x ≠ x') :
    i = k ∧ oddCount i x = oddCount k (9 * x + 2) + 2 := by
  by_contra hc
  exact hxx (eq_of_meet_of_unequal_clock hcong hx hx'
    (by rcases Classical.em (i = k) with h | h
        · exact Or.inr (fun h2 => hc ⟨h, h2⟩)
        · exact Or.inl h))

end UnequalClockAffineUniqueness

end CollatzConjecture

#print axioms CollatzConjecture.UnequalClockAffineUniqueness.slope_eq_three_pow
#print axioms CollatzConjecture.UnequalClockAffineUniqueness.slope_add_pow
#print axioms CollatzConjecture.UnequalClockAffineUniqueness.oddCount_add_pow
#print axioms CollatzConjecture.UnequalClockAffineUniqueness.two_three_inj
#print axioms CollatzConjecture.UnequalClockAffineUniqueness.eq_of_meet_of_le
#print axioms CollatzConjecture.UnequalClockAffineUniqueness.eq_of_meet_of_unequal_clock
#print axioms CollatzConjecture.UnequalClockAffineUniqueness.eq_clock_and_gap_two_of_ne
