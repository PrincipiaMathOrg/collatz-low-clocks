import Mathlib

/-!
# Arbitrary-centre reduction: exceptional equation and excess core

Part `lean-1bdc31e94ffe`, staged remainder slice on top of the
landed `ArbitraryCentreReduction` and `ArbitraryCentreClock`
slices (which are not re-landed here).  This file formalizes the
general exceptional-equation sign/magnitude arithmetic, the
clock-balance identity `b + o_r + o' = e + o_s`, and the corrected
adjusted-excess bound `≥ 3.6992` (the thread correction; the part
text's `3.6993` is not used) as a pointwise interface.

Explicit remaining, not proved here: the affine-label
instantiation of the seven shells, the transient constants, the
identification of `beta`, `c'`, `A` and the clocks with the actual
extremal-cylinder data of `n-f3b8f89f73`, and the callback
composition `lean-5e87057a20e0` toward `noDivergentOrbit` and
`noNontrivialCycle`.  Collatz is not proved.
-/

namespace ArbitraryCentreExcessCore

/-- Exceptional equation forces a negative slope coefficient:
`-beta * 3^o' = 2^s + c' + 3^(o_s) * A` with nonnegative `c'`, `A`
has a strictly positive right side, so `beta < 0`. -/
theorem exceptional_beta_neg {beta c' A : ℚ} {s o' o_s : ℕ}
    (hc : 0 ≤ c') (hA : 0 ≤ A)
    (h : -beta * (3 : ℚ) ^ o' =
      (2 : ℚ) ^ s + c' + (3 : ℚ) ^ o_s * A) :
    beta < 0 := by
  have hpos : (0 : ℚ) < (2 : ℚ) ^ s + c' + (3 : ℚ) ^ o_s * A := by
    positivity
  have h3 : (0 : ℚ) < (3 : ℚ) ^ o' := by positivity
  by_contra hcon
  push_neg at hcon
  have : -beta * (3 : ℚ) ^ o' ≤ 0 := by
    have hnb : -beta ≤ 0 := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg hnb h3.le
  linarith

/-- Magnitude form of the exceptional equation. -/
theorem exceptional_abs {beta c' A : ℚ} {s o' o_s : ℕ}
    (hc : 0 ≤ c') (hA : 0 ≤ A)
    (h : -beta * (3 : ℚ) ^ o' =
      (2 : ℚ) ^ s + c' + (3 : ℚ) ^ o_s * A) :
    |beta| * (3 : ℚ) ^ o' =
      (2 : ℚ) ^ s + c' + (3 : ℚ) ^ o_s * A := by
  have hneg : beta < 0 := exceptional_beta_neg hc hA h
  rw [abs_of_neg hneg]
  linarith [h]

/-- The exceptional right side strictly exceeds the pure
`2^s` term when either correction term is positive. -/
theorem exceptional_gt {c' A : ℚ} {s o_s : ℕ}
    (hc : 0 ≤ c') (hA : 0 ≤ A)
    (hpos : 0 < c' + (3 : ℚ) ^ o_s * A) :
    (2 : ℚ) ^ s < (2 : ℚ) ^ s + c' + (3 : ℚ) ^ o_s * A := by
  linarith

/-- Clock balance: `b + o_r + o' = e + o_s` determines `o'`
and gives the comparison `o' ≤ e + o_s`. -/
theorem clock_balance {b o_r o' e o_s : ℕ}
    (h : b + o_r + o' = e + o_s) :
    o' = e + o_s - (b + o_r) ∧ o' ≤ e + o_s ∧
      b + o_r ≤ e + o_s := by
  omega

/-- Clock balance parity: `o'` and `e + o_s + b + o_r` have the
same parity. -/
theorem clock_balance_parity {b o_r o' e o_s : ℕ}
    (h : b + o_r + o' = e + o_s) :
    o' % 2 = (e + o_s + b + o_r) % 2 := by
  omega

/-- Equal-slope dichotomy interface: either the centred case
`beta = x ∧ b + o_r = e`, or the exceptional equation with
clock balance.  The dichotomy itself is the explicit hypothesis
supplied by the landed reduction; this packages its two arms. -/
theorem equal_slope_cases {beta x c' A : ℚ} {s o' o_s b o_r e : ℕ}
    (hc : 0 ≤ c') (hA : 0 ≤ A)
    (h : (beta = x ∧ b + o_r = e) ∨
      (-beta * (3 : ℚ) ^ o' =
        (2 : ℚ) ^ s + c' + (3 : ℚ) ^ o_s * A ∧
       b + o_r + o' = e + o_s)) :
    (beta = x ∧ b + o_r = e) ∨
      (beta < 0 ∧ o' ≤ e + o_s) := by
  rcases h with h1 | ⟨h2, h3⟩
  · exact Or.inl h1
  · exact Or.inr ⟨exceptional_beta_neg hc hA h2,
      (clock_balance h3).2.1⟩

/-- Corrected adjusted excess: excess at least `36992/10000`
together with a strict budget below that constant excludes
every `y ≥ 0`. -/
theorem excess_excludes_nonneg {y excess : ℚ}
    (hex : (36992 : ℚ) / 10000 ≤ excess)
    (hbudget : y + excess < (36992 : ℚ) / 10000) :
    y < 0 := by
  linarith

/-- The corrected constant `3.6992` is strictly below the
part text's `3.6993`, so the corrected bound is the weaker,
safe one to cite. -/
theorem excess_constant_corrected :
    (36992 : ℚ) / 10000 < 36993 / 10000 := by
  norm_num

/-- Seven-shell interface: a shell index below `7` is one of
the seven explicit shells.  Instantiating the affine labels of
these shells is the remaining work, not claimed here. -/
theorem seven_shells {i : ℕ} (hi : i < 7) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  omega

/-- Transient decay interface: a contraction factor below `1`
applied `n` times to a nonnegative transient stays below the
initial transient, for every `n`. -/
theorem transient_decay {q t : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ht : 0 ≤ t) (n : ℕ) :
    q ^ n * t ≤ t := by
  have h : q ^ n ≤ 1 := pow_le_one₀ hq0 hq1
  calc q ^ n * t ≤ 1 * t :=
        mul_le_mul_of_nonneg_right h ht
    _ = t := one_mul t

end ArbitraryCentreExcessCore
