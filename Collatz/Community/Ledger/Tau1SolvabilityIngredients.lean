import Mathlib

/-!
Drop-(P)(D) tau=1 solvability ingredients (lean-b7787b17fbbf, n-a7908ea7f2).

Staged abstract slice:
(i) Upper arm: from the licence equation
    `3^r*(alpha + beta*n + 1) = 2^r*(2^e*(737 + 2592*h) + 1)`, whenever
    `81 ∣ 3^r*(beta*n)` (the note's `v3 = r+2+q+o >= 4` for `o >= 2`),
    the necessary congruence
    `3^r*(alpha+1) ≡ 2^r*(2^e*737 + 1) [ZMOD 81]` holds for arbitrary
    `r, e, h` (using `2592 = 32*81`).
(iii) Lower arm: for `r >= 1` and `e` even, the licence equation
    `3^r*(alpha + beta*n + 1) = 2^r*(2^e*(82 + 288*h) + 1)` is
    unsolvable (mod 3: LHS `0`, RHS `2^(r+1)`); and the `r = e = 0`
    case `9*c = 83 + 288*h` is unsolvable (mod 9).
Density arithmetic: `9*0.05152144 < 0.464`, `0.42616660 < 0.427`, and
crossed density `< 0.89` from those two bounds as explicit hypotheses.

Connection: toward `noDivergentOrbit`/`noNontrivialCycle` via row-314
Q(B); dropping (P) and (D) together is capped at tau=1 in the note.
This file does NOT establish the o<2 finite table (10 priced types),
the DP sums `S_solv`, alpha c-independence, or either callback.
-/

namespace Tau1SolvabilityIngredients

/-- Upper-arm necessary congruence mod 81. -/
theorem upper_mod81 {r e : ℕ} {alpha betan h : ℤ}
    (hbeta : (81 : ℤ) ∣ 3 ^ r * betan)
    (heq : (3 : ℤ) ^ r * (alpha + betan + 1)
      = 2 ^ r * (2 ^ e * (737 + 2592 * h) + 1)) :
    (3 : ℤ) ^ r * (alpha + 1) ≡ 2 ^ r * (2 ^ e * 737 + 1) [ZMOD 81] := by
  obtain ⟨k, hk⟩ := hbeta
  refine Int.modEq_iff_dvd.mpr ⟨k - 32 * 2 ^ r * 2 ^ e * h, ?_⟩
  linear_combination hk - heq

/-- Lower-arm unsolvability for `r >= 1`, `e` even (mod 3). -/
theorem lower_unsolvable {r e : ℕ} (hr : 1 ≤ r) (he : Even e)
    {alpha betan h : ℤ}
    (heq : (3 : ℤ) ^ r * (alpha + betan + 1)
      = 2 ^ r * (2 ^ e * (82 + 288 * h) + 1)) : False := by
  obtain ⟨f, hf⟩ := he
  have hcast := congrArg (Int.cast : ℤ → ZMod 3) heq
  push_cast at hcast
  have h3r : (3 : ZMod 3) ^ r = 0 := by
    obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [hr', pow_succ, show (3 : ZMod 3) = 0 by decide, mul_zero]
  have h2e : (2 : ZMod 3) ^ e = 1 := by
    have he2 : e = 2 * f := by omega
    rw [he2, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow]
  rw [h3r, h2e, show (82 : ZMod 3) = 1 by decide,
    show (288 : ZMod 3) = 0 by decide] at hcast
  have h2r2 : (2 : ZMod 3) ^ r * 2 = 0 := by
    linear_combination -hcast
  have h2r : (2 : ZMod 3) ^ r ≠ 0 :=
    pow_ne_zero r (by decide)
  rcases mul_eq_zero.mp h2r2 with h | h
  · exact h2r h
  · exact (by decide : (2 : ZMod 3) ≠ 0) h

/-- Lower-arm `r = e = 0` case: `9*c = 83 + 288*h` is unsolvable. -/
theorem lower_r0_unsolvable {c h : ℕ} (heq : 9 * c = 83 + 288 * h) : False := by
  omega

/-- Upper density arithmetic: `9 * 0.05152144 < 0.464`. -/
theorem upper_density_arith :
    9 * (5152144 : ℚ) / 10 ^ 8 < 464 / 1000 := by norm_num

/-- Lower density arithmetic: `0.42616660 < 0.427`. -/
theorem lower_density_arith :
    (42616660 : ℚ) / 10 ^ 8 < 427 / 1000 := by norm_num

/-- Crossed density `< 0.89` from the upper/lower bounds as hypotheses. -/
theorem crossed_density_lt {du dl : ℚ}
    (hu : du ≤ 9 * 5152144 / 10 ^ 8) (hl : dl ≤ 42616660 / 10 ^ 8) :
    du + dl < 89 / 100 := by
  norm_num at hu hl ⊢
  linarith

end Tau1SolvabilityIngredients
