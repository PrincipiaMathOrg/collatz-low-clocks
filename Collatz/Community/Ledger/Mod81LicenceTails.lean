import Mathlib

set_option exponentiation.threshold 1024

/-!
# Mod-81 forced-prefix licence count: rational tails (abstract core)

Part `lean-95253395e688`, from note `n-e71f666484`.

The note bounds the Haar measure of abstract Interior tariff-one upper
licence cylinders by `15804 / 10^9`, combining

* an exact finite DP sum through `o = 320`, `r ≤ 3`
  (`< 158007 / 10^10`, by rational DP — taken here as an explicit
  hypothesis, not re-run in Lean),
* the `r ≤ 3`, `o > 320` analytic tail with `X = 11/4`, `U = 7/4`,
  `θ = 226/125`, `ρ = Xθ/(3U) = 2486/2625`, `σ = θ/3 = 226/375`,
  `C₀ = X^(-9) U^4` (proved here: `< 2770 / 10^12`),
* the `r ≥ 4` tail (`< 462 / 10^15`, explicit hypothesis),
* the short-word sum `511 * ∑_{d≥42} d / 3^d < 298 / 10^18`
  (proved here for every finite partial sum).

Also proved: the pricing inputs `3^200 < 2^317` and
`(11/4)^117 < (226/125)^200`, and the per-word coprimality step
`3^(r+o) ∣ h₁ - h₂` from the note's elimination equation.
The mod-81 DP itself and the Haar/density scopes remain explicit
hypotheses of the combination theorem; nothing here is unconditional
about Collatz.
-/

namespace Mod81LicenceTails

/-- Pricing input: `3^200 < 2^317`. -/
theorem three_pow_200_lt : (3 : ℕ) ^ 200 < 2 ^ 317 := by norm_num

/-- Pricing input: `X^117 < θ^200` for `X = 11/4`, `θ = 226/125`. -/
theorem x_pow_117_lt : (11 / 4 : ℚ) ^ 117 < (226 / 125 : ℚ) ^ 200 := by
  norm_num

/-- `ρ = Xθ/(3U) = 2486/2625 < 1`. -/
theorem rho_lt_one : (2486 : ℚ) / 2625 < 1 := by norm_num

/-- Finite geometric tail bound. -/
theorem geom_tail_le {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ o ∈ Finset.range N, r ^ (321 + o) ≤ r ^ 321 / (1 - r) := by
  have hsum : ∑ o ∈ Finset.range N, r ^ (321 + o)
      = r ^ 321 * ∑ o ∈ Finset.range N, r ^ o := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun o _ => by rw [pow_add]
  have hgeom : (∑ o ∈ Finset.range N, r ^ o) * (1 - r) ≤ 1 := by
    have h := geom_sum_mul r N
    have hrN : (0 : ℚ) ≤ r ^ N := pow_nonneg hr0 N
    nlinarith [h, hrN]
  rw [hsum]
  have hpos : (0 : ℚ) < 1 - r := by linarith
  have h321 : (0 : ℚ) ≤ r ^ 321 := pow_nonneg hr0 321
  rw [le_div_iff₀ hpos]
  calc r ^ 321 * (∑ o ∈ Finset.range N, r ^ o) * (1 - r)
      = r ^ 321 * ((∑ o ∈ Finset.range N, r ^ o) * (1 - r)) := by ring
    _ ≤ r ^ 321 * 1 := mul_le_mul_of_nonneg_left hgeom h321
    _ = r ^ 321 := mul_one _

/-- The `r ≤ 3`, `o > 320` analytic tail constant bound:
`C₀ (X/(X-1))² ρ^321/(1-ρ) (1 + σ + σ² + σ³) < 2770/10^12`
with `C₀ = (4/11)^9 (7/4)^4`, `X/(X-1) = 11/7`, `ρ = 2486/2625`,
`σ = 226/375`.  (The note states `2.765e-9`; `2770/10^12` is the
same bound rounded up, still enough for the final combination.) -/
theorem main_tail_lt :
    (4 / 11 : ℚ) ^ 9 * (7 / 4 : ℚ) ^ 4 * (11 / 7 : ℚ) ^ 2
      * ((2486 / 2625 : ℚ) ^ 321 / (1 - 2486 / 2625))
      * (1 + 226 / 375 + (226 / 375 : ℚ) ^ 2 + (226 / 375 : ℚ) ^ 3)
      < 2770 / 10 ^ 12 := by
  have h80 : (2486 / 2625 : ℚ) ^ 80 ≤ 1288 / 100000 := by norm_num
  have h320 : (2486 / 2625 : ℚ) ^ 320 ≤ (1288 / 100000 : ℚ) ^ 4 := by
    have h : (2486 / 2625 : ℚ) ^ 320 = ((2486 / 2625 : ℚ) ^ 80) ^ 4 := by
      rw [← pow_mul]
    rw [h]
    exact pow_le_pow_left₀ (by positivity) h80 4
  have h321 : (2486 / 2625 : ℚ) ^ 321
      ≤ (2486 / 2625) * (1288 / 100000 : ℚ) ^ 4 := by
    rw [pow_succ, mul_comm ((2486 / 2625 : ℚ) ^ 320)]
    exact mul_le_mul_of_nonneg_left h320 (by norm_num)
  have hcoef : (0 : ℚ) ≤ (4 / 11 : ℚ) ^ 9 * (7 / 4 : ℚ) ^ 4
      * (11 / 7 : ℚ) ^ 2 * (2625 / 139)
      * (1 + 226 / 375 + (226 / 375 : ℚ) ^ 2 + (226 / 375 : ℚ) ^ 3) := by
    positivity
  calc (4 / 11 : ℚ) ^ 9 * (7 / 4 : ℚ) ^ 4 * (11 / 7 : ℚ) ^ 2
        * ((2486 / 2625 : ℚ) ^ 321 / (1 - 2486 / 2625))
        * (1 + 226 / 375 + (226 / 375 : ℚ) ^ 2 + (226 / 375 : ℚ) ^ 3)
      = ((4 / 11 : ℚ) ^ 9 * (7 / 4 : ℚ) ^ 4 * (11 / 7 : ℚ) ^ 2
          * (2625 / 139)
          * (1 + 226 / 375 + (226 / 375 : ℚ) ^ 2 + (226 / 375 : ℚ) ^ 3))
        * (2486 / 2625 : ℚ) ^ 321 := by ring
    _ ≤ ((4 / 11 : ℚ) ^ 9 * (7 / 4 : ℚ) ^ 4 * (11 / 7 : ℚ) ^ 2
          * (2625 / 139)
          * (1 + 226 / 375 + (226 / 375 : ℚ) ^ 2 + (226 / 375 : ℚ) ^ 3))
        * ((2486 / 2625) * (1288 / 100000 : ℚ) ^ 4) :=
        mul_le_mul_of_nonneg_left h321 hcoef
    _ < 2770 / 10 ^ 12 := by norm_num

/-- Closed form for the short-word partial sums. -/
theorem short_word_sum_eq (N : ℕ) :
    ∑ d ∈ Finset.range N, (42 + d : ℚ) / 3 ^ (42 + d)
      = ((255 : ℚ) / 4 - ((255 : ℚ) / 4 + 3 * (N : ℚ) / 2) / 3 ^ N) / 3 ^ 42 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h3n : (3 : ℚ) ^ n ≠ 0 := by positivity
    have h42 : (3 : ℚ) ^ 42 ≠ 0 := by positivity
    push_cast
    rw [pow_add (3 : ℚ) 42 n, pow_succ (3 : ℚ) n]
    field_simp
    ring

/-- Short-word bound: every finite partial sum satisfies
`511 * ∑_{d<N} (42+d)/3^(42+d) < 298/10^18`. -/
theorem short_word_lt (N : ℕ) :
    (511 : ℚ) * ∑ d ∈ Finset.range N, (42 + d : ℚ) / 3 ^ (42 + d)
      < 298 / 10 ^ 18 := by
  rw [short_word_sum_eq]
  have hpos : (0 : ℚ) < ((255 : ℚ) / 4 + 3 * (N : ℚ) / 2) / 3 ^ N := by positivity
  have hle : ((255 : ℚ) / 4 - ((255 : ℚ) / 4 + 3 * (N : ℚ) / 2) / 3 ^ N) / 3 ^ 42
      ≤ ((255 : ℚ) / 4) / 3 ^ 42 := by
    gcongr
    linarith
  calc (511 : ℚ) * (((255 : ℚ) / 4 - ((255 : ℚ) / 4 + 3 * (N : ℚ) / 2) / 3 ^ N) / 3 ^ 42)
      ≤ (511 : ℚ) * (((255 : ℚ) / 4) / 3 ^ 42) :=
        mul_le_mul_of_nonneg_left hle (by norm_num)
    _ < 298 / 10 ^ 18 := by norm_num

/-- Per-word coprimality step from the note: the elimination equation
`3^(r+o) * z = 2^(L+r+e+5) * (h₁ - h₂)` forces `3^(r+o) ∣ h₁ - h₂`. -/
theorem per_word_dvd {r o L e : ℕ} {z h₁ h₂ : ℤ}
    (h : (3 : ℤ) ^ (r + o) * z = 2 ^ (L + r + e + 5) * (h₁ - h₂)) :
    (3 : ℤ) ^ (r + o) ∣ h₁ - h₂ := by
  have hdvd : (3 : ℤ) ^ (r + o) ∣ 2 ^ (L + r + e + 5) * (h₁ - h₂) := by
    rw [← h]; exact Dvd.intro z rfl
  have hcop : IsCoprime ((3 : ℤ) ^ (r + o)) (2 ^ (L + r + e + 5)) := by
    apply IsCoprime.pow
    norm_num
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- Combination: finite DP sum (hypothesis) + analytic tails
(main tail and short-word proved above; `r ≥ 4` tail hypothesis)
give the note's bound `15804/10^9` for the total cylinder measure,
whenever the total decomposes as stated. -/
theorem total_lt {total finiteSum rge4Tail : ℚ}
    (hdecomp : total ≤ finiteSum + 2770 / 10 ^ 12 + rge4Tail
      + 298 / 10 ^ 18)
    (hfinite : finiteSum < 158007 / 10 ^ 10)
    (hrge4 : rge4Tail < 462 / 10 ^ 15) :
    total < 15804 / 10 ^ 9 := by
  have hnum : (158007 : ℚ) / 10 ^ 10 + 2770 / 10 ^ 12
      + 462 / 10 ^ 15 + 298 / 10 ^ 18 ≤ 15804 / 10 ^ 9 := by norm_num
  linarith

end Mod81LicenceTails
