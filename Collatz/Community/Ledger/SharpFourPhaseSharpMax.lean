import Mathlib
import Collatz.Community.Ledger.SharpFourPhaseFiveOrders

/-!
# Sharp four-phase optimality for the Q(B) step model

Part `lean-a1ad7c370e95` (thinking-e: Q(B) `h ≥ k+2` four-phase optimality at the sharp
threshold `c ≥ (2/3)(1 - 2^-r)`; paper n-c2c89c576a, n-e826857c3b, n-30f72b5070 and the sharp
extension notes). Steps from `SharpFourPhaseSeq.qstep`: `A : v ↦ (v-2)/2`, `C : v ↦ (v+c)/2`,
`D : v ↦ (3v+c)/2`, `E : v ↦ (3v-2)/2`; `qbeta c l` runs the word `l` from `v = 0`.

For a word with letter counts `a, g, d, e` put `r = a+e` (steps with constant `-2`),
`k = d+e` (steps with factor `3`), `h = g+d` (steps with constant `c`).

**Main theorems.**
* `qbeta_le_acde`: if `e + 2 ≤ g` (equivalently `k + 2 ≤ h`) and `(2/3)(1 - 2^-r) ≤ c < 1`, then
  `qbeta c l ≤ qbeta c (A^(r-s) C^(g-e+s) D^(d+e-s) E^s)` for some `s ≤ min r (d+e)`.
* `isGreatest_acde`: under `k + 2 ≤ h` and the same threshold, the largest value of `qbeta c`
  over ALL words with given `(r, h, k)` is attained by a four-phase word `acdeW r h k s`,
  `s ≤ min r k`. So `max_s qbeta (A^(r-s) C^(h-k+s) D^(k-s) E^s)` is the exact maximum
  (an upper bound that is attained: both sides of the inequality).

Proof. `SharpFourPhaseFiveOrders.qbeta_le_best` reduces every word to the best of five block
orders with the same counts. Each order is then compared with a shifted `ACDE` word
(`s = e`, `e-1` or `e-2`) through an explicit polynomial certificate in
`X = 2^-a, Y = 2^-g, U = (3/2)^d, V = (3/2)^e, t = 2^-e`: the difference is a sum of products
of the nonnegative quantities `U-1`, `t/4-Y`, `c-(2/3)(1-Xt)`, `1-X`, `X` and positive
coefficients (`cdea_e2`, `deac_e2`, `eacd_e2`, `ecda_e2`, the `_e1` and `_e0` lemmas).

Scope: abstract step model only. Q(B), ChartAsk and Collatz are NOT established here.
-/

namespace SharpFourPhaseSharp

open SharpFourPhaseSeq SharpFourPhaseFiveOrders QStep

/-! ### The five block orders as polynomials -/

/-- `ACDE` with `X = 2^-a, Y = 2^-g, U = (3/2)^d, V = (3/2)^e`. -/
def P1 (c X Y U V : ℝ) : ℝ := 2*X*Y*U*V - (2+c)*Y*U*V + 2*c*U*V - (c+2)*V + 2
/-- `CDEA`. -/
def P2 (c X Y U V : ℝ) : ℝ := -c*X*Y*U*V + 2*c*X*U*V - (c+2)*X*V + 4*X - 2
/-- `DEAC`. -/
def P3 (c X Y U V : ℝ) : ℝ := c*X*Y*U*V - (c+2)*X*Y*V + 4*X*Y - (c+2)*Y + c
/-- `EACD`. -/
def P4 (c X Y U V : ℝ) : ℝ := -2*X*Y*U*V + 4*U*X*Y - (c+2)*U*Y + 2*c*U - c
/-- `ECDA`. -/
def P5 (c X Y U V : ℝ) : ℝ := -2*X*Y*U*V + (2-c)*U*X*Y + 2*c*U*X + (2-c)*X - 2

theorem qbeta_o1 (c : ℝ) (a g d e : ℕ) :
    qbeta c (o1 a g d e) = P1 c ((1/2)^a) ((1/2)^g) ((3/2)^d) ((3/2)^e) := by
  simp only [o1, SharpFourPhaseFiveOrders.qbeta_append, slope_append, qbeta_blk, slope_blk, mult, fix, P1]; ring

theorem qbeta_o2 (c : ℝ) (a g d e : ℕ) :
    qbeta c (o2 a g d e) = P2 c ((1/2)^a) ((1/2)^g) ((3/2)^d) ((3/2)^e) := by
  simp only [o2, SharpFourPhaseFiveOrders.qbeta_append, slope_append, qbeta_blk, slope_blk, mult, fix, P2]; ring

theorem qbeta_o3 (c : ℝ) (a g d e : ℕ) :
    qbeta c (o3 a g d e) = P3 c ((1/2)^a) ((1/2)^g) ((3/2)^d) ((3/2)^e) := by
  simp only [o3, SharpFourPhaseFiveOrders.qbeta_append, slope_append, qbeta_blk, slope_blk, mult, fix, P3]; ring

theorem qbeta_o4 (c : ℝ) (a g d e : ℕ) :
    qbeta c (o4 a g d e) = P4 c ((1/2)^a) ((1/2)^g) ((3/2)^d) ((3/2)^e) := by
  simp only [o4, SharpFourPhaseFiveOrders.qbeta_append, slope_append, qbeta_blk, slope_blk, mult, fix, P4]; ring

theorem qbeta_o5 (c : ℝ) (a g d e : ℕ) :
    qbeta c (o5 a g d e) = P5 c ((1/2)^a) ((1/2)^g) ((3/2)^d) ((3/2)^e) := by
  simp only [o5, SharpFourPhaseFiveOrders.qbeta_append, slope_append, qbeta_blk, slope_blk, mult, fix, P5]; ring

/-- `ACDE` shifted by two (`s ↦ s-2`). -/
theorem qbeta_o1_shift2 (c : ℝ) (a g d e : ℕ) :
    qbeta c (o1 (a+2) g (d+2) e) =
      P1 c ((1/2)^a/4) (4*(1/2)^(g+2)) (9*(3/2)^d/4) (4*(3/2)^(e+2)/9) := by
  rw [qbeta_o1]; simp only [P1, pow_add]; ring

/-- `ACDE` shifted by one, landing on `e = 0`. -/
theorem qbeta_o1_shift1 (c : ℝ) (a g d : ℕ) :
    qbeta c (o1 (a+1) g (d+1) 0) = P1 c ((1/2)^a/2) (2*(1/2)^(g+1)) (3*(3/2)^d/2) 1 := by
  rw [qbeta_o1]; simp only [P1, pow_add, pow_zero, pow_one]; ring

/-! ### Polynomial comparisons, `e ≥ 2` (shift by two) -/

section E2

variable {c X Y U V t : ℝ}

/-- `CDEA` is beaten by `ACDE(s)` or by `ACDE(s-2)` (slope trick on `B1`). -/
theorem cdea_e2 (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hYt : Y ≤ t/4) (hU : 1 ≤ U)
    (hV : 9/4 ≤ V) (ht0 : 0 ≤ t) (ht : t ≤ 1/4) (hVt : V*t ≤ 9/16)
    (hc : 2/3*(1-X*t) ≤ c) (hc1 : c < 1) :
    P2 c X Y U V ≤ P1 c X Y U V ∨ P2 c X Y U V ≤ P1 c (X/4) (4*Y) (9*U/4) (4*V/9) := by
  have hXt : X*t ≤ t := by nlinarith
  have hc0 : 2/3*(1-t) ≤ c := by linarith
  have hc2 : 1/2 ≤ c := by linarith
  have hY16 : Y ≤ 1/16 := by linarith
  have hV0 : (0:ℝ) ≤ V := by linarith
  have hP : 0 ≤ 2*c - 4*(c+2)*Y := by nlinarith
  have hZ : 0 ≤ U*V*(2*c-4*(c+2)*Y) - 4/9*(c+2)*V + 4 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hU) (mul_nonneg hV0 hP),
      mul_nonneg hV0 (sub_nonneg.2 hc0),
      mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ c+2) hV0) (sub_nonneg.2 hYt),
      mul_nonneg (sub_nonneg.2 hc1.le) (mul_nonneg hV0 ht0)]
  by_cases hB : 0 ≤ U*V*(2*c-(c+2)*Y) - (c+2)*V + 4
  · left
    unfold P1 P2
    nlinarith [mul_nonneg (sub_nonneg.2 hX1) hB]
  · right
    push Not at hB
    unfold P1 P2
    nlinarith [mul_nonneg hX0 (by linarith : (0:ℝ) ≤ -(U*V*(2*c-(c+2)*Y) - (c+2)*V + 4))]

/-- `DEAC` is beaten by `ACDE(s-2)`. -/
theorem deac_e2 (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hYt : Y ≤ t/4) (hU : 1 ≤ U)
    (hV : 9/4 ≤ V) (ht0 : 0 ≤ t) (ht : t ≤ 1/4) (hVt : V*t ≤ 9/16)
    (hc : 2/3*(1-X*t) ≤ c) (hc1 : c < 1) :
    P3 c X Y U V ≤ P1 c (X/4) (4*Y) (9*U/4) (4*V/9) := by
  have hXt : X*t ≤ t := by nlinarith
  have hc2 : 1/2 ≤ c := by linarith
  have hY16 : Y ≤ 1/16 := by linarith
  have hV0 : (0:ℝ) ≤ V := by linarith
  have hP : 0 ≤ 2*c - 4*(c+2)*Y := by nlinarith
  have hkU : 0 ≤ V*(2*c-4*Y*(c+2)+X*Y*(2-c)) :=
    mul_nonneg hV0 (by nlinarith [mul_nonneg (mul_nonneg hX0 hY0) (by linarith : (0:ℝ) ≤ 2-c)])
  have hkY : 0 ≤ 4*V*(c+2-X)+4*X-c-2 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 4*V-1) (by linarith : (0:ℝ) ≤ c+2-X)]
  have hkc : 0 ≤ (V-9/4)*(14/9-t)+5/2-2*t := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ V-9/4) (by linarith : (0:ℝ) ≤ 14/9-t)]
  have hPhi : 0 ≤ 2*V+9*t+18-36*V*t := by linarith
  unfold P1 P3
  nlinarith [mul_nonneg (sub_nonneg.2 hU) hkU, mul_nonneg (sub_nonneg.2 hYt) hkY,
    mul_nonneg (sub_nonneg.2 hc) hkc, mul_nonneg (sub_nonneg.2 hX1) hPhi,
    mul_nonneg (mul_nonneg hX0 (by linarith : (0:ℝ) ≤ 4-t)) hPhi]

/-- `EACD` is beaten by `ACDE(s-2)`. -/
theorem eacd_e2 (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hYt : Y ≤ t/4) (hU : 1 ≤ U)
    (hV : 9/4 ≤ V) (ht0 : 0 ≤ t) (ht : t ≤ 1/4) (hVt : V*t ≤ 9/16)
    (hc : 2/3*(1-X*t) ≤ c) (hc1 : c < 1) :
    P4 c X Y U V ≤ P1 c (X/4) (4*Y) (9*U/4) (4*V/9) := by
  have hXt : X*t ≤ t := by nlinarith
  have hc2 : 1/2 ≤ c := by linarith
  have hY16 : Y ≤ 1/16 := by linarith
  have hV0 : (0:ℝ) ≤ V := by linarith
  have hQ : 0 ≤ 2*c - 4*Y*(c+2) + 4*X*Y := by nlinarith [mul_nonneg hX0 hY0]
  have hkU : 0 ≤ (V-9/4)*(2*c - 4*Y*(c+2) + 4*X*Y) + 5/4*(2*c - 4*Y*(c+2) + 4*X*Y)
      - 3*Y*(c+2) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ V-9/4) hQ, mul_nonneg hX0 hY0,
      mul_le_mul_of_nonneg_left hY16 (by linarith : (0:ℝ) ≤ c+2)]
  have hkY : 0 ≤ 4*V*(c+2-X)+4*X-c-2 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 4*V-1) (by linarith : (0:ℝ) ≤ c+2-X)]
  have hkc : 0 ≤ (V-9/4)*(14/9-t)+5/2-2*t := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ V-9/4) (by linarith : (0:ℝ) ≤ 14/9-t)]
  have hPhi : 0 ≤ 2*V+9*t+18-36*V*t := by linarith
  unfold P1 P4
  nlinarith [mul_nonneg (sub_nonneg.2 hU) hkU, mul_nonneg (sub_nonneg.2 hYt) hkY,
    mul_nonneg (sub_nonneg.2 hc) hkc, mul_nonneg (sub_nonneg.2 hX1) hPhi,
    mul_nonneg (mul_nonneg hX0 (by linarith : (0:ℝ) ≤ 4-t)) hPhi]

/-- `ECDA` is beaten by `ACDE(s-2)`. -/
theorem ecda_e2 (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hYt : Y ≤ t/4) (hU : 1 ≤ U)
    (hV : 9/4 ≤ V) (ht0 : 0 ≤ t) (ht : t ≤ 1/4) (hVt : V*t ≤ 9/16)
    (hc : 2/3*(1-X*t) ≤ c) (hc1 : c < 1) :
    P5 c X Y U V ≤ P1 c (X/4) (4*Y) (9*U/4) (4*V/9) := by
  have hXt : X*t ≤ t := by nlinarith
  have hc0 : 2/3*(1-t) ≤ c := by linarith
  have hc2 : 1/2 ≤ c := by linarith
  have hY16 : Y ≤ 1/16 := by linarith
  have hV0 : (0:ℝ) ≤ V := by linarith
  have hQ : 0 ≤ 2*c - 4*Y*(c+2) + 4*X*Y := by nlinarith [mul_nonneg hX0 hY0]
  have hW : 0 ≤ 9*(c+2) - X*(7+c) := by
    nlinarith [mul_le_mul_of_nonneg_right hX1 (by linarith : (0:ℝ) ≤ 7+c)]
  have hkU : 0 ≤ (V-9/4)*(2*c - 4*Y*(c+2) + 4*X*Y) + (1/16-Y)*(9*(c+2) - X*(7+c))
      + (1-X)*(63*c-18)/16 + X*(32*c-11)/16 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ V-9/4) hQ,
      mul_nonneg (by linarith : (0:ℝ) ≤ 1/16-Y) hW,
      mul_nonneg (sub_nonneg.2 hX1) (by linarith : (0:ℝ) ≤ 63*c-18),
      mul_nonneg hX0 (by linarith : (0:ℝ) ≤ 32*c-11)]
  have hkY : 0 ≤ 4*V*(c+2-X)+X*(2-c) := by
    nlinarith [mul_nonneg hV0 (by linarith : (0:ℝ) ≤ c+2-X),
      mul_nonneg hX0 (by linarith : (0:ℝ) ≤ 2-c)]
  have hkX : 0 ≤ -V*t - c*t/4 + c + t/2 + 2 := by
    nlinarith [mul_le_mul hc1.le ht ht0 (by norm_num : (0:ℝ) ≤ 1)]
  have hkc : 0 ≤ (V-9/4)*(14/9-t)+5/2-2*t := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ V-9/4) (by linarith : (0:ℝ) ≤ 14/9-t)]
  have hPhi : 0 ≤ 2*V+9*t+18-36*V*t := by linarith
  unfold P1 P5
  nlinarith [mul_nonneg (sub_nonneg.2 hU) hkU, mul_nonneg (sub_nonneg.2 hYt) hkY,
    mul_nonneg (sub_nonneg.2 hX1) hkX, mul_nonneg (sub_nonneg.2 hc0) hkc,
    mul_nonneg (by linarith : (0:ℝ) ≤ 4-t) hPhi]

end E2

/-! ### Polynomial comparisons, `e = 1` (`V = 3/2`, threshold `3c + X ≥ 2`) -/

section E1

variable {c X Y U : ℝ}

theorem cdea_e1 (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY : Y ≤ 1/8) (hU : 1 ≤ U)
    (hc : 2/3*(1-X/2) ≤ c) (hc1 : c < 1) :
    P2 c X Y U (3/2) ≤ P1 c X Y U (3/2) := by
  have hc3 : 1/3 ≤ c := by linarith
  have hP : 0 ≤ 2*c - (c+2)*Y := by nlinarith
  have hB : 0 ≤ U*(3/2)*(2*c-(c+2)*Y) - (c+2)*(3/2) + 4 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hU) hP,
      mul_nonneg (by linarith : (0:ℝ) ≤ c+2) (by linarith : (0:ℝ) ≤ 1/8-Y)]
  unfold P1 P2
  nlinarith [mul_nonneg (sub_nonneg.2 hX1) hB]

theorem deac_e1 (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY : Y ≤ 1/8) (hU : 1 ≤ U)
    (hc : 2/3*(1-X/2) ≤ c) (hc1 : c < 1) :
    P3 c X Y U (3/2) ≤ P1 c (X/2) (2*Y) (3*U/2) 1 := by
  have hc3 : 1/3 ≤ c := by linarith
  have hkU : 0 ≤ 2*c - 2*Y*(c+2) + X*Y*(2-c) := by
    nlinarith [mul_nonneg (mul_nonneg hX0 hY0) (by linarith : (0:ℝ) ≤ 2-c)]
  unfold P1 P3
  nlinarith [mul_nonneg (sub_nonneg.2 hU) hkU,
    mul_nonneg (by linarith : (0:ℝ) ≤ 1/8-Y) (by linarith : (0:ℝ) ≤ c+2-X)]

theorem eacd_e1 (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY : Y ≤ 1/8) (hU : 1 ≤ U)
    (hc : 2/3*(1-X/2) ≤ c) (hc1 : c < 1) :
    P4 c X Y U (3/2) ≤ P1 c (X/2) (2*Y) (3*U/2) 1 := by
  have hc3 : 1/3 ≤ c := by linarith
  have hkU : 0 ≤ c*(1-8*Y) + 2*Y*(3*c+X-2) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ c) (by linarith : (0:ℝ) ≤ 1-8*Y),
      mul_nonneg hY0 (by linarith : (0:ℝ) ≤ 3*c+X-2)]
  unfold P1 P4
  nlinarith [mul_nonneg (sub_nonneg.2 hU) hkU,
    mul_nonneg (by linarith : (0:ℝ) ≤ 1/8-Y) (by linarith : (0:ℝ) ≤ c+2-X)]

theorem ecda_e1 (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY : Y ≤ 1/8) (hU : 1 ≤ U)
    (hc : 2/3*(1-X/2) ≤ c) (hc1 : c < 1) :
    P5 c X Y U (3/2) ≤ P1 c (X/2) (2*Y) (3*U/2) 1 := by
  have hc3 : 1/3 ≤ c := by linarith
  have hW : 0 ≤ c*(3-X)+6-4*X := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ c) (by linarith : (0:ℝ) ≤ 3-X)]
  have hkU : 0 ≤ (1/8-Y)*(c*(3-X)+6-4*X) + (3*c+X-2)/3*(21-15*X)/8
      + (8-5*X)*(1-X)/8 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1/8-Y) hW,
      mul_nonneg (by linarith : (0:ℝ) ≤ 3*c+X-2) (by linarith : (0:ℝ) ≤ 21-15*X),
      mul_nonneg (by linarith : (0:ℝ) ≤ 8-5*X) (sub_nonneg.2 hX1)]
  unfold P1 P5
  nlinarith [mul_nonneg (sub_nonneg.2 hU) hkU,
    mul_nonneg (by linarith : (0:ℝ) ≤ 1/8-Y) hW,
    mul_nonneg (by linarith : (0:ℝ) ≤ 3*c+X-2) (by linarith : (0:ℝ) ≤ 13-7*X),
    mul_nonneg (by linarith : (0:ℝ) ≤ 8-X) (sub_nonneg.2 hX1)]

end E1

/-! ### Polynomial comparisons, `e = 0` (`V = 1`, threshold `c ≥ (2/3)(1-X)`) -/

section E0

variable {c X Y U : ℝ}

theorem cdea_e0 (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hXc : X = 1 ∨ X ≤ 1/2) (hY0 : 0 ≤ Y)
    (hY : Y ≤ 1/4) (hU : 1 ≤ U) (hc : 2/3*(1-X) ≤ c) (hc1 : c < 1) :
    P2 c X Y U 1 ≤ P1 c X Y U 1 := by
  rcases hXc with h | h
  · subst h; unfold P1 P2; nlinarith
  · have hc3 : 1/3 ≤ c := by linarith
    have hP : 0 ≤ 2*c - Y*(c+2) := by nlinarith
    have hin : 0 ≤ U*(2*c - Y*(c+2)) + 2 - c := by
      nlinarith [mul_nonneg (sub_nonneg.2 hU) hP]
    unfold P1 P2
    nlinarith [mul_nonneg (sub_nonneg.2 hX1) hin]

theorem ecda_e0 (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hXc : X = 1 ∨ X ≤ 1/2) (hY0 : 0 ≤ Y)
    (hY : Y ≤ 1/4) (hU : 1 ≤ U) (hc : 2/3*(1-X) ≤ c) (hc1 : c < 1) :
    P5 c X Y U 1 ≤ P1 c X Y U 1 := by
  have h := cdea_e0 hX0 hX1 hXc hY0 hY hU hc hc1
  unfold P1 P2 at h; unfold P1 P5; linarith

theorem deac_e0 (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hXc : X = 1 ∨ X ≤ 1/2) (hY0 : 0 ≤ Y)
    (hY : Y ≤ 1/4) (hU : 1 ≤ U) (hc : 2/3*(1-X) ≤ c) (hc1 : c < 1) :
    P3 c X Y U 1 ≤ P1 c X Y U 1 := by
  have hI : 0 ≤ 2*c*(1-Y) - (2-c)*Y*(1-X) := by
    rcases hXc with h | h
    · subst h
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ c) (by linarith : (0:ℝ) ≤ 1-Y)]
    · have hc3 : 1/3 ≤ c := by linarith
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 2-c) hY0) hX0,
        mul_le_mul_of_nonneg_left hY (by linarith : (0:ℝ) ≤ c+2)]
  unfold P1 P3
  nlinarith [mul_nonneg (sub_nonneg.2 hU) hI]

theorem eacd_e0 : P4 c X Y U 1 ≤ P1 c X Y U 1 := by
  unfold P1 P4; nlinarith

end E0

/-! ### Facts about the parameters -/

theorem half_pow_nonneg (n : ℕ) : 0 ≤ (1/2 : ℝ)^n := by positivity

theorem half_pow_le_one (n : ℕ) : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem half_pow_cases (n : ℕ) : (1/2 : ℝ)^n = 1 ∨ (1/2 : ℝ)^n ≤ 1/2 := by
  rcases n with _ | n
  · left; simp
  · right; rw [pow_succ]; nlinarith [half_pow_le_one n, half_pow_nonneg n]

theorem half_pow_anti {m n : ℕ} (h : m ≤ n) : (1/2 : ℝ)^n ≤ (1/2)^m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem three_half_pow_ge_one (n : ℕ) : 1 ≤ (3/2 : ℝ)^n := one_le_pow₀ (by norm_num)

/-! ### Word-level comparisons -/

/-- The four-phase target with `s` letters `E`. -/
noncomputable def T (c : ℝ) (a g d e s : ℕ) : ℝ := qbeta c (o1 (a+e-s) (g-e+s) (d+e-s) s)

theorem T_eq (c : ℝ) {a g d e s a' g' d' : ℕ} (h1 : a+e-s = a') (h2 : g-e+s = g')
    (h3 : d+e-s = d') : T c a g d e s = qbeta c (o1 a' g' d' s) := by
  subst h1 h2 h3; rfl

theorem max_ex {x y : ℝ} {P : ℕ → Prop} {F : ℕ → ℝ} (hx : ∃ s, P s ∧ x ≤ F s)
    (hy : ∃ s, P s ∧ y ≤ F s) : ∃ s, P s ∧ max x y ≤ F s := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

section Words

variable {c : ℝ}

/-- Case `e = 0`: all five orders are beaten by `ACDE` itself. -/
theorem five_e0 (a g d : ℕ) (hg : 2 ≤ g) (hc : 2/3*(1-(1/2:ℝ)^a) ≤ c) (hc1 : c < 1) :
    ∃ s, s ≤ 0 ∧ best c a g d 0 ≤ T c a g d 0 s := by
  have hT : T c a g d 0 0 = qbeta c (o1 a g d 0) := T_eq c (by omega) (by omega) (by omega)
  have hY : (1/2:ℝ)^g ≤ 1/4 := by
    have := half_pow_anti (show 2 ≤ g from hg); norm_num at this ⊢; linarith
  have hX0 := half_pow_nonneg a
  have hX1 := half_pow_le_one a
  have hXc := half_pow_cases a
  have hY0 := half_pow_nonneg g
  have hU := three_half_pow_ge_one d
  refine ⟨0, le_refl _, ?_⟩
  rw [hT]
  unfold best
  refine max_le (max_le (max_le (max_le le_rfl ?_) ?_) ?_) ?_
  · rw [qbeta_o2, qbeta_o1, pow_zero]; exact cdea_e0 hX0 hX1 hXc hY0 hY hU hc hc1
  · rw [qbeta_o3, qbeta_o1, pow_zero]; exact deac_e0 hX0 hX1 hXc hY0 hY hU hc hc1
  · rw [qbeta_o4, qbeta_o1, pow_zero]; exact eacd_e0
  · rw [qbeta_o5, qbeta_o1, pow_zero]; exact ecda_e0 hX0 hX1 hXc hY0 hY hU hc hc1

/-- Case `e = 1`: `CDEA` is beaten by `ACDE(1)`, the rotations by `ACDE(0)`. -/
theorem five_e1 (a g d : ℕ) (hg : 3 ≤ g) (hc : 2/3*(1-(1/2:ℝ)^(a+1)) ≤ c) (hc1 : c < 1) :
    ∃ s, s ≤ 1 ∧ best c a g d 1 ≤ T c a g d 1 s := by
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  have hT1 : T c a (g+1) d 1 1 = qbeta c (o1 a (g+1) d 1) :=
    T_eq c (by omega) (by omega) (by omega)
  have hT0 : T c a (g+1) d 1 0 = qbeta c (o1 (a+1) g (d+1) 0) :=
    T_eq c (by omega) (by omega) (by omega)
  have hc' : 2/3*(1-(1/2:ℝ)^a/2) ≤ c := by rw [pow_succ] at hc; linarith
  have hY : (1/2:ℝ)^(g+1) ≤ 1/8 := by
    have := half_pow_anti (show 3 ≤ g + 1 by omega); norm_num at this ⊢; linarith
  have hX0 := half_pow_nonneg a
  have hX1 := half_pow_le_one a
  have hY0 := half_pow_nonneg (g+1)
  have hU := three_half_pow_ge_one d
  have k2 : qbeta c (o2 a (g+1) d 1) ≤ T c a (g+1) d 1 1 := by
    rw [hT1, qbeta_o2, qbeta_o1, pow_one]; exact cdea_e1 hX0 hX1 hY0 hY hU hc' hc1
  have k3 : qbeta c (o3 a (g+1) d 1) ≤ T c a (g+1) d 1 0 := by
    rw [hT0, qbeta_o3, qbeta_o1_shift1, pow_one]; exact deac_e1 hX0 hX1 hY0 hY hU hc' hc1
  have k4 : qbeta c (o4 a (g+1) d 1) ≤ T c a (g+1) d 1 0 := by
    rw [hT0, qbeta_o4, qbeta_o1_shift1, pow_one]; exact eacd_e1 hX0 hX1 hY0 hY hU hc' hc1
  have k5 : qbeta c (o5 a (g+1) d 1) ≤ T c a (g+1) d 1 0 := by
    rw [hT0, qbeta_o5, qbeta_o1_shift1, pow_one]; exact ecda_e1 hX0 hX1 hY0 hY hU hc' hc1
  unfold best
  exact max_ex (max_ex (max_ex (max_ex ⟨1, le_rfl, hT1 ▸ le_rfl⟩ ⟨1, le_rfl, k2⟩)
    ⟨0, by omega, k3⟩) ⟨0, by omega, k4⟩) ⟨0, by omega, k5⟩

/-- Case `e ≥ 2`: `CDEA` is beaten by `ACDE(e)` or `ACDE(e-2)`, the rotations by `ACDE(e-2)`. -/
theorem five_e2 (a g d e : ℕ) (hg : e + 4 ≤ g) (hc : 2/3*(1-(1/2:ℝ)^(a+(e+2))) ≤ c)
    (hc1 : c < 1) : ∃ s, s ≤ e + 2 ∧ best c a g d (e+2) ≤ T c a g d (e+2) s := by
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + 2 := ⟨g - 2, by omega⟩
  have hTe : T c a (g+2) d (e+2) (e+2) = qbeta c (o1 a (g+2) d (e+2)) :=
    T_eq c (by omega) (by omega) (by omega)
  have hT0 : T c a (g+2) d (e+2) e = qbeta c (o1 (a+2) g (d+2) e) :=
    T_eq c (by omega) (by omega) (by omega)
  have hX0 := half_pow_nonneg a
  have hX1 := half_pow_le_one a
  have hY0 := half_pow_nonneg (g+2)
  have hU := three_half_pow_ge_one d
  have ht0 := half_pow_nonneg (e+2)
  have hYt : (1/2:ℝ)^(g+2) ≤ (1/2)^(e+2)/4 := by
    have h := half_pow_anti (show e + 4 ≤ g + 2 by omega)
    have h' : (1/2:ℝ)^(e+4) = (1/2)^(e+2)/4 := by rw [pow_add, pow_add]; ring
    linarith
  have hV : 9/4 ≤ (3/2:ℝ)^(e+2) := by
    rw [pow_add]; nlinarith [three_half_pow_ge_one e]
  have ht : (1/2:ℝ)^(e+2) ≤ 1/4 := by
    rw [pow_add]; nlinarith [half_pow_le_one e, half_pow_nonneg e]
  have hVt : (3/2:ℝ)^(e+2) * (1/2)^(e+2) ≤ 9/16 := by
    rw [← mul_pow, pow_add]
    have : (3/2*(1/2):ℝ)^e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h0 : 0 ≤ (3/2*(1/2):ℝ)^e := by positivity
    nlinarith
  have hc' : 2/3*(1-(1/2:ℝ)^a*(1/2)^(e+2)) ≤ c := by rw [← pow_add]; exact hc
  have k2 : ∃ s, s ≤ e + 2 ∧ qbeta c (o2 a (g+2) d (e+2)) ≤ T c a (g+2) d (e+2) s := by
    rcases cdea_e2 hX0 hX1 hY0 hYt hU hV ht0 ht hVt hc' hc1 with h | h
    · exact ⟨e+2, le_rfl, by rw [hTe, qbeta_o2, qbeta_o1]; exact h⟩
    · exact ⟨e, by omega, by rw [hT0, qbeta_o2, qbeta_o1_shift2]; exact h⟩
  have k3 : qbeta c (o3 a (g+2) d (e+2)) ≤ T c a (g+2) d (e+2) e := by
    rw [hT0, qbeta_o3, qbeta_o1_shift2]; exact deac_e2 hX0 hX1 hY0 hYt hU hV ht0 ht hVt hc' hc1
  have k4 : qbeta c (o4 a (g+2) d (e+2)) ≤ T c a (g+2) d (e+2) e := by
    rw [hT0, qbeta_o4, qbeta_o1_shift2]; exact eacd_e2 hX0 hX1 hY0 hYt hU hV ht0 ht hVt hc' hc1
  have k5 : qbeta c (o5 a (g+2) d (e+2)) ≤ T c a (g+2) d (e+2) e := by
    rw [hT0, qbeta_o5, qbeta_o1_shift2]; exact ecda_e2 hX0 hX1 hY0 hYt hU hV ht0 ht hVt hc' hc1
  unfold best
  exact max_ex (max_ex (max_ex (max_ex ⟨e+2, le_rfl, hTe ▸ le_rfl⟩ k2)
    ⟨e, by omega, k3⟩) ⟨e, by omega, k4⟩) ⟨e, by omega, k5⟩

/-- The best of the five orders is beaten by a four-phase word `ACDE(s)`, `s ≤ e`. -/
theorem best_le_T (a g d e : ℕ) (hg : e + 2 ≤ g) (hc : 2/3*(1-(1/2:ℝ)^(a+e)) ≤ c)
    (hc1 : c < 1) : ∃ s, s ≤ e ∧ best c a g d e ≤ T c a g d e s := by
  rcases e with _ | _ | e
  · exact five_e0 a g d hg (by simpa using hc) hc1
  · exact five_e1 a g d hg hc hc1
  · exact five_e2 a g d e (by omega) hc hc1

end Words

/-! ### Main theorems -/

/-- **Sharp four-phase optimality.** For a word `l` with counts `a, g, d, e`, `r = a + e`,
`e + 2 ≤ g`, and `(2/3)(1 - 2^-r) ≤ c < 1`: some four-phase word
`A^(r-s) C^(g-e+s) D^(d+e-s) E^s`, `s ≤ min r (d+e)`, has `qbeta` at least `qbeta c l`. -/
theorem qbeta_le_acde (c : ℝ) (l : List QStep) (hg : l.count E + 2 ≤ l.count C)
    (hc : 2/3*(1-(1/2:ℝ)^(l.count A + l.count E)) ≤ c) (hc1 : c < 1) :
    ∃ s ≤ min (l.count A + l.count E) (l.count D + l.count E),
      qbeta c l ≤ qbeta c (List.replicate (l.count A + l.count E - s) A ++
        List.replicate (l.count C - l.count E + s) C ++
        List.replicate (l.count D + l.count E - s) D ++ List.replicate s E) := by
  have hc0 : 0 ≤ c := by
    have := half_pow_le_one (l.count A + l.count E); linarith
  obtain ⟨s, hs, h⟩ := best_le_T (c := c) (l.count A) (l.count C) (l.count D) (l.count E) hg hc hc1
  refine ⟨s, le_min (by omega) (by omega), ?_⟩
  calc qbeta c l ≤ best c (l.count A) (l.count C) (l.count D) (l.count E) :=
        qbeta_le_best c hc0 (by linarith) l
    _ ≤ T c (l.count A) (l.count C) (l.count D) (l.count E) s := h
    _ = _ := by unfold T; simp only [o1, blk, List.append_assoc]

/-- The four-phase word `A^(r-s) C^(h-k+s) D^(k-s) E^s`. -/
abbrev acdeW (r h k s : ℕ) : List QStep :=
  List.replicate (r - s) A ++ List.replicate (h - k + s) C ++ List.replicate (k - s) D ++
    List.replicate s E

theorem acdeW_counts (r h k s : ℕ) (hs : s ≤ min r k) (hhk : k ≤ h) :
    (acdeW r h k s).count A + (acdeW r h k s).count E = r ∧
    (acdeW r h k s).count C + (acdeW r h k s).count D = h ∧
    (acdeW r h k s).count D + (acdeW r h k s).count E = k := by
  have hr : s ≤ r := le_trans hs (min_le_left _ _)
  have hk : s ≤ k := le_trans hs (min_le_right _ _)
  simp only [acdeW, List.count_append, List.count_replicate]
  simp
  omega

/-- **Exact maximum (two-sided).** For `k + 2 ≤ h` and `(2/3)(1 - 2^-r) ≤ c < 1`, the largest
value of `qbeta c` over all words with `#A + #E = r`, `#C + #D = h`, `#D + #E = k` is attained
by a four-phase word `acdeW r h k s` with `s ≤ min r k`. -/
theorem isGreatest_acde (c : ℝ) (r h k : ℕ) (hhk : k + 2 ≤ h)
    (hc : 2/3*(1-(1/2:ℝ)^r) ≤ c) (hc1 : c < 1) :
    ∃ s ≤ min r k, IsGreatest {y | ∃ l : List QStep, l.count A + l.count E = r ∧
      l.count C + l.count D = h ∧ l.count D + l.count E = k ∧ qbeta c l = y}
      (qbeta c (acdeW r h k s)) := by
  obtain ⟨s, hs, hmax⟩ := (Finset.range (min r k + 1)).exists_max_image
    (fun s => qbeta c (acdeW r h k s)) ⟨0, by simp⟩
  have hs' : s ≤ min r k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
  refine ⟨s, hs', ⟨⟨acdeW r h k s, ?_⟩, ?_⟩⟩
  · obtain ⟨h1, h2, h3⟩ := acdeW_counts r h k s hs' (by omega)
    exact ⟨h1, h2, h3, rfl⟩
  · rintro y ⟨l, h1, h2, h3, rfl⟩
    obtain ⟨s', hs'', hl⟩ := qbeta_le_acde c l (by omega) (by rw [h1]; exact hc) hc1
    have hmem : s' ∈ Finset.range (min r k + 1) := by
      rw [Finset.mem_range]; omega
    have hw : List.replicate (l.count A + l.count E - s') A ++
        List.replicate (l.count C - l.count E + s') C ++
        List.replicate (l.count D + l.count E - s') D ++ List.replicate s' E =
        acdeW r h k s' := by
      have e1 : l.count A + l.count E - s' = r - s' := by omega
      have e2 : l.count C - l.count E + s' = h - k + s' := by omega
      have e3 : l.count D + l.count E - s' = k - s' := by omega
      rw [e1, e2, e3]
    rw [hw] at hl
    exact le_trans hl (hmax s' hmem)

end SharpFourPhaseSharp
