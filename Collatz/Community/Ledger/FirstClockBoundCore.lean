import Mathlib

/-!
Constructive first-clock bound: exact bound-arithmetic and
assembly core (explicit hypotheses).

Source part `lean-7329d49649cd`. The part states: for `p > L` in
`A + B*N`, `B = 2^D * 3^e * b`, `gcd(b,6) = 1`, `b > 1`,
`f = ord_b(3/2)`, `g = ord_b(2)`, the first clock is at most
`3^(D+6*b*f+e+1) + ceil(log2(L+2)) + 39*b*f + 27*b*g + 6*D + 8`;
for `b = 1`, at most `3^(D+e+4) + ceil(log2(L+2)) + 4*D + 40`.

This file proves only the bound arithmetic and assembly, with
`ceil(log2(L+2))` abstracted as a natural parameter `c`:
* both bounds are monotone in every parameter;
* the `b > 1` exponent `D + 6*b*f + e + 1` dominates `D + e + 1`,
  and the linear tail dominates `6*D + 8`;
* assembly: if the first clock satisfies the stated bound
  (Monks word-construction input, explicit hypothesis), then it
  also satisfies any larger bound obtained by increasing
  parameters.

NOT established here: the Monks word construction, the order
definitions `ord_b(3/2)`/`ord_b(2)`, the simultaneous version, or
the centre/price/rank application. Neither open Collatz step
(`noDivergentOrbit`, `noNontrivialCycle`) is discharged.
-/

namespace CollatzConjecture.FirstClockBoundCore

/-- The stated `b > 1` first-clock bound, with `c = ceil(log2(L+2))`
abstracted. -/
def boundGeneral (D e b f g c : ℕ) : ℕ :=
  3 ^ (D + 6 * b * f + e + 1) + c + 39 * b * f + 27 * b * g + 6 * D + 8

/-- The stated `b = 1` first-clock bound. -/
def boundOne (D e c : ℕ) : ℕ :=
  3 ^ (D + e + 4) + c + 4 * D + 40

/-- The general bound dominates its exponential term and tail. -/
theorem boundGeneral_dominates (D e b f g c : ℕ) :
    3 ^ (D + e + 1) ≤ boundGeneral D e b f g c ∧
    6 * D + 8 ≤ boundGeneral D e b f g c := by
  constructor
  · have h : 3 ^ (D + e + 1) ≤ 3 ^ (D + 6 * b * f + e + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    refine le_trans h ?_
    unfold boundGeneral
    have h1 : 3 ^ (D + 6 * b * f + e + 1) ≤
        3 ^ (D + 6 * b * f + e + 1) + (c + 39 * b * f + 27 * b * g + 6 * D + 8) :=
      Nat.le_add_right _ _
    simpa [add_assoc, add_comm, add_left_comm] using h1
  · unfold boundGeneral
    have h1 : 6 * D + 8 ≤
        (3 ^ (D + 6 * b * f + e + 1) + c + 39 * b * f + 27 * b * g) + (6 * D + 8) :=
      Nat.le_add_left _ _
    simpa [add_assoc, add_comm, add_left_comm] using h1

/-- Monotonicity in the abstracted log term and in `D`. -/
theorem boundGeneral_mono (D e b f g c c' : ℕ) (hc : c ≤ c') :
    boundGeneral D e b f g c ≤ boundGeneral D e b f g c' := by
  unfold boundGeneral; omega

theorem boundOne_mono (D e c c' : ℕ) (hc : c ≤ c') :
    boundOne D e c ≤ boundOne D e c' := by
  unfold boundOne; omega

/-- Assembly: a first clock satisfying the stated bound
(construction hypothesis) satisfies every larger log-term bound. -/
theorem firstClock_le_of_mono {clock D e b f g c c' : ℕ}
    (hclock : clock ≤ boundGeneral D e b f g c) (hc : c ≤ c') :
    clock ≤ boundGeneral D e b f g c' :=
  le_trans hclock (boundGeneral_mono D e b f g c c' hc)

end CollatzConjecture.FirstClockBoundCore
