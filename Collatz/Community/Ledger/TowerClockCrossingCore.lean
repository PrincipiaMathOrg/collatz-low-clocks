import Mathlib
/-!
# Unequal tower clocks: first prefix crossing core
Staged slice of lean-a70179b0766f (n-134ebe6494).
Proved here: the discrete first-crossing principle for the
signed gap d j = h+2-t+S_j(V)-(5+S_j(X)), its exact-zero
form when S(X) increments by at most one and S(V) is
monotone, the 0.59 odd-fraction arithmetic, and the clock
window arithmetic (J=4h, b+19<=h, i,l<=J+5).
NOT established: the survivor-layer identification of S,
the pure-slope separation giving d J <= 0 from a meeting
T^[i]V = T^[l]X, the parity-interval hypothesis for actual
V, or either open step (noDivergentOrbit/noNontrivialCycle).
Those remain explicit caller hypotheses / open remainder.
-/
namespace CollatzConjecture.TowerClockCrossingCore

/-- First index at or before J where an integer sequence is
nonpositive, given it is nonpositive at J. -/
theorem exists_first_nonpos {d : ℕ → ℤ} {J : ℕ} (hJ : d J ≤ 0) :
    ∃ j ≤ J, d j ≤ 0 ∧ ∀ i < j, 0 < d i := by
  classical
  have hex : ∃ j, j ≤ J ∧ d j ≤ 0 := ⟨J, le_refl J, hJ⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun i hi => ?_⟩
  have hmin := Nat.find_min hex hi
  push_neg at hmin
  have hiJ : i ≤ J := le_trans (Nat.le_of_lt hi) (Nat.find_spec hex).1
  have := hmin hiJ
  omega

/-- The signed gap of the part, as an integer sequence. -/
def gap (h t : ℕ) (SV SX : ℕ → ℕ) (j : ℕ) : ℤ :=
  (h : ℤ) + 2 - (t : ℤ) + (SV j : ℤ) - (5 + (SX j : ℤ))

/-- Part-shaped conclusion: if the gap is nonpositive at J,
some first j <= J has h+2-t+S_j(V) <= 5+S_j(X), strictly
before which the reverse strict inequality holds. -/
theorem first_crossing {h t J : ℕ} {SV SX : ℕ → ℕ}
    (hJ : (h : ℤ) + 2 - (t : ℤ) + (SV J : ℤ) ≤ 5 + (SX J : ℤ)) :
    ∃ j ≤ J, (h : ℤ) + 2 - (t : ℤ) + (SV j : ℤ) ≤ 5 + (SX j : ℤ)
      ∧ ∀ i < j, 5 + (SX i : ℤ) < (h : ℤ) + 2 - (t : ℤ) + (SV i : ℤ) := by
  have hg : gap h t SV SX J ≤ 0 := by unfold gap; omega
  obtain ⟨j, hjJ, hj, hmin⟩ := exists_first_nonpos hg
  refine ⟨j, hjJ, by unfold gap at hj; omega, fun i hi => ?_⟩
  have := hmin i hi
  unfold gap at this
  omega

/-- Exact-zero crossing: if S(V) is monotone, S(X) increments
by at most one, and the first crossing is at j > 0, then the
gap at j is exactly zero (equality of the two sides). -/
theorem crossing_eq_zero {h t j : ℕ} {SV SX : ℕ → ℕ}
    (hj : 0 < j)
    (hmono : SV (j - 1) ≤ SV j)
    (hstep : SX j ≤ SX (j - 1) + 1)
    (hprev : 5 + (SX (j - 1) : ℤ) < (h : ℤ) + 2 - (t : ℤ) + (SV (j - 1) : ℤ))
    (hle : (h : ℤ) + 2 - (t : ℤ) + (SV j : ℤ) ≤ 5 + (SX j : ℤ)) :
    (h : ℤ) + 2 - (t : ℤ) + (SV j : ℤ) = 5 + (SX j : ℤ) := by
  have h1 : (SV (j - 1) : ℤ) ≤ (SV j : ℤ) := by exact_mod_cast hmono
  have h2 : (SX j : ℤ) ≤ (SX (j - 1) : ℤ) + 1 := by exact_mod_cast hstep
  omega

/-- 0.59 odd fraction: an interval with at most 59/100 odd
entries (in integer form) is not all-odd, and the odd count
is strictly below the length. -/
theorem odd_lt_length {o L : ℕ} (hL : 0 < L) (h : 100 * o ≤ 59 * L) :
    o < L := by omega

/-- Interval length at least h/3, in integer form, with the
0.59 bound gives 300*o <= 59*(3*L) and o < L for L > 0;
also 59/100 < 3/5 as rationals. -/
theorem odd_fraction_arith {o L h : ℕ} (hL : 0 < L)
    (hlen : h ≤ 3 * L) (h : 100 * o ≤ 59 * L) :
    o < L ∧ 300 * o ≤ 59 * (3 * L) ∧ (59 : ℚ) / 100 < 3 / 5 := by
  refine ⟨odd_lt_length hL h, by omega, by norm_num⟩

/-- Clock window arithmetic: J = 4h, b + 19 <= h, i,l <= J+5
imply b < J (for h >= 7), i,l <= 4h+5, and J+5-b >= 3h+24. -/
theorem clock_window {h b i l J : ℕ} (hJ : J = 4 * h) (hh : 7 ≤ h)
    (hb : b + 19 ≤ h) (hi : i ≤ J + 5) (hl : l ≤ J + 5) :
    b < J ∧ i ≤ 4 * h + 5 ∧ l ≤ 4 * h + 5 ∧ 3 * h + 24 ≤ J + 5 - b := by
  omega

/-- Slope separation seed: distinct powers of 3 are separated,
and 3^t is odd, so 3^t * w + v has the parity of w + v. -/
theorem three_pow_odd (t : ℕ) : Odd (3 ^ t) := by
  exact Odd.pow (by norm_num)

theorem parity_slope {t w v : ℕ} :
    (3 ^ t * w + v) % 2 = (w + v) % 2 := by
  obtain ⟨k, hk⟩ := three_pow_odd t
  have heq : 3 ^ t * w + v = 2 * (k * w) + (w + v) := by
    rw [hk]; ring
  rw [heq]
  omega

end CollatzConjecture.TowerClockCrossingCore
