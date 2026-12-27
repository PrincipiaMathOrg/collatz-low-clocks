import Mathlib

/-!
# Reduced inverse trits and original delay count: abstract core

Part `lean-4038d75eff55`.  Abstract parameter/count core for
`K = 3r + 172`, `D = 397 + 4r`, `E` minimal with
`2^(D+140) ≤ 3^E`: parameter relation `3D = 4K + 503`; minimality gives `3^(E-1) < 2^(D+140)` for
`E ≥ 1`; the central binomial count satisfies
`2^(r-1) ≤ r * choose(r-1, (r-1)/2)`, so twice the central
coefficient is a polynomially-large population; `X^(1/8) → ∞`.

Explicit remaining, not proved here: reduced-contact cut/lift,
last affordable receiver lemma, CRT enlargement to `2K+1000`
trits, full native spectrum, and purchase-failure instantiation,
toward `noDivergentOrbit` / `noNontrivialCycle`.  Collatz is not
proved.
-/

namespace InverseTritDelayCore

open Filter Topology
open scoped BigOperators

/-- Parameter relation between `K = 3r + 172` and `D = 397 + 4r`. -/
theorem param_relation (r : ℤ) :
    3 * (397 + 4 * r) = 4 * (3 * r + 172) + 503 := by ring

/-- Native trimming depth: `D - 26 = 371 + 4r`. -/
theorem trimmed_depth (r : ℤ) : (397 + 4 * r) - 26 = 371 + 4 * r := by
  ring

/-- Minimality of `E`: if `E ≥ 1` is minimal with
`2^(D+140) ≤ 3^E`, then `3^(E-1) < 2^(D+140)`. -/
theorem minimal_E {D E : ℕ} (hE : 1 ≤ E)
    (hmin : ∀ e < E, ¬ (2 ^ (D + 140) ≤ 3 ^ e)) :
    3 ^ (E - 1) < 2 ^ (D + 140) := by
  have h := hmin (E - 1) (by omega)
  omega

/-- Threshold factorization: `2^(D-26) * 3^E` with the `2^26`
native-trimming factor separated, for `D ≥ 26`. -/
theorem threshold_factor {D E : ℕ} (hD : 26 ≤ D) :
    2 ^ D * 3 ^ E = 2 ^ 26 * (2 ^ (D - 26) * 3 ^ E) := by
  have hD' : D = 26 + (D - 26) := by omega
  conv_lhs => rw [hD']
  rw [pow_add]
  ring

/-- Central binomial lower bound: `2^(n) ≤ (n+1) * choose n (n/2)`,
since the central coefficient is the largest of `n+1` terms
summing to `2^n`. -/
theorem central_choose_lower (n : ℕ) :
    2 ^ n ≤ (n + 1) * Nat.choose n (n / 2) := by
  have hsum : ∑ k ∈ Finset.range (n + 1), Nat.choose n k = 2 ^ n := by
    rw [Nat.sum_range_choose]
  rw [← hsum]
  calc ∑ k ∈ Finset.range (n + 1), Nat.choose n k
      ≤ ∑ _k ∈ Finset.range (n + 1), Nat.choose n (n / 2) := by
        apply Finset.sum_le_sum
        intro k _
        exact Nat.choose_le_middle k n
    _ = (n + 1) * Nat.choose n (n / 2) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Representative count positivity: twice the central coefficient
for `r ≥ 1` is positive. -/
theorem rep_count_pos {r : ℕ} (hr : 1 ≤ r) :
    0 < 2 * Nat.choose (r - 1) ((r - 1) / 2) := by
  have hchoose : 0 < Nat.choose (r - 1) ((r - 1) / 2) :=
    Nat.choose_pos (Nat.div_le_self _ _)
  omega

/-- Polynomial population growth: `X^(1/8) → ∞` as `X → ∞`. -/
theorem rpow_eighth_tendsto :
    Tendsto (fun X : ℝ => X ^ ((1 : ℝ) / 8)) atTop atTop :=
  tendsto_rpow_atTop (by norm_num)

/-- Delay count clearing: count at least twice central coefficient
implies count times `r` at least `2^r` for `r ≥ 1`, using
`2^(r-1) ≤ r * choose(r-1, (r-1)/2)`. -/
theorem delay_count_clear {count r : ℕ} (hr : 1 ≤ r)
    (hcount : 2 * Nat.choose (r - 1) ((r - 1) / 2) ≤ count) :
    2 ^ r ≤ count * r := by
  have h := central_choose_lower (r - 1)
  have hr1 : r - 1 + 1 = r := by omega
  rw [hr1] at h
  have h2 : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [← hr1]
    rw [pow_succ]
    ring
  nlinarith [h, hcount, hr]

end InverseTritDelayCore
