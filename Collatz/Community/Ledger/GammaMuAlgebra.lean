import Mathlib

/-!
# Gamma(mu) inheritance + convex bound algebra (abstract core)

Part `lean-36b832fbb070`, auditing note `n-6dc28ad4d2`.

Abstract-conditional ONLY: the Phi finite check and the log bridge
are outside this file; Gamma is not Lean-established by this.
Proved here, for reals:

1. Inheritance: `0 ≤ S`, `muPrime ≤ mu`, `score + mu*S ≤ 0`
   implies `score + muPrime*S ≤ 0`, with slack
   `(score + mu*S) - (score + muPrime*S) = (mu - muPrime)*S`,
   hence `≥ 8*(mu - muPrime)` when `S ≥ 8`.
2. `r(mu) = (6-mu)/25`, `G(mu) = 1/(1 - (317/200)*r(mu))`:
   `G` is antitone on the region where the denominator is positive,
   and midpoint-convex there; exact values
   `G(99/200) = 1000000/650983`, `G(1/2) = 10000/6513`.
-/

namespace GammaMuAlgebra

theorem inherit {score S mu muPrime : ℝ} (hS : 0 ≤ S)
    (hmu : muPrime ≤ mu) (h : score + mu * S ≤ 0) :
    score + muPrime * S ≤ 0 := by
  have : muPrime * S ≤ mu * S := mul_le_mul_of_nonneg_right hmu hS
  linarith

theorem slack_eq (score S mu muPrime : ℝ) :
    (score + mu * S) - (score + muPrime * S) = (mu - muPrime) * S := by
  ring

theorem slack_ge {S mu muPrime : ℝ} (hS : 8 ≤ S) (hmu : muPrime ≤ mu) :
    8 * (mu - muPrime) ≤ (mu - muPrime) * S := by
  have h : (0 : ℝ) ≤ mu - muPrime := by linarith
  calc 8 * (mu - muPrime) = (mu - muPrime) * 8 := by ring
    _ ≤ (mu - muPrime) * S := mul_le_mul_of_nonneg_left hS h

/-- `r(mu) = (6 - mu)/25`. -/
noncomputable def r (mu : ℝ) : ℝ := (6 - mu) / 25

/-- `G(mu) = 1 / (1 - (317/200) * r(mu))`. -/
noncomputable def G (mu : ℝ) : ℝ := 1 / (1 - (317 / 200) * r mu)

/-- Denominator of `G` as an affine function of `mu`. -/
theorem denom_eq (mu : ℝ) :
    1 - (317 / 200) * r mu = (317 * mu + 3098) / 5000 := by
  unfold r; ring

theorem G_eq (mu : ℝ) : G mu = 5000 / (317 * mu + 3098) := by
  unfold G
  rw [denom_eq]
  rw [one_div, inv_div]

theorem G_99_200 : G (99 / 200) = 1000000 / 650983 := by
  rw [G_eq]; norm_num

theorem G_half : G (1 / 2) = 10000 / 6513 := by
  rw [G_eq]; norm_num

/-- `G` is antitone where the denominator is positive. -/
theorem G_antitone {a b : ℝ} (hab : a ≤ b)
    (ha : 0 < 317 * a + 3098) (hb : 0 < 317 * b + 3098) :
    G b ≤ G a := by
  rw [G_eq, G_eq]
  apply div_le_div_of_nonneg_left (by norm_num) ha
  linarith

/-- Midpoint convexity of `G` where the denominator is positive:
`G((a+b)/2) ≤ (G a + G b)/2`, via harmonic ≤ arithmetic mean
for the affine denominator values. -/
theorem G_midpoint_convex {a b : ℝ}
    (ha : 0 < 317 * a + 3098) (hb : 0 < 317 * b + 3098) :
    G ((a + b) / 2) ≤ (G a + G b) / 2 := by
  set x : ℝ := 317 * a + 3098 with hx
  set y : ℝ := 317 * b + 3098 with hy
  have hmid : 317 * ((a + b) / 2) + 3098 = (x + y) / 2 := by
    rw [hx, hy]; ring
  rw [G_eq, G_eq, G_eq, hmid]
  have hxy : (0 : ℝ) < x + y := by linarith
  have hkey : (4 : ℝ) * x * y ≤ (x + y) ^ 2 := by
    have h := sq_nonneg (x - y)
    nlinarith
  have h1 : 5000 / ((x + y) / 2) = 10000 / (x + y) := by
    field_simp; ring
  rw [h1]
  rw [div_le_iff₀ hxy]
  have h2 : (5000 / x + 5000 / y) / 2 * (x + y)
      = 2500 * (x + y) * (x + y) / (x * y) := by
    field_simp; ring
  rw [h2]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < x * y)]
  nlinarith [hkey]

end GammaMuAlgebra
