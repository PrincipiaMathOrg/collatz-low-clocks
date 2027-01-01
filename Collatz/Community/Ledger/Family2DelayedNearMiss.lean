import Collatz.Community.Ledger.Delayed214Families
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-
Family-2 delayed-conflict near-miss at clock 34.

Verification/formalization of tcejvan19's explicit identity in part
lean-f5abb9991b22, building on the landed Delayed214Families fam2
centers (findings n-9e0fb4fa0b / n-b28ed17d59).  This is not a new
mechanism and discharges no callback.

Scaled form: with D = 14348907 = 3^15, the numerator of the family-2
parameter c is

  N(E) = -30472594 + 94595305 * 2^(E+26)
       = -30472594 + 6348183458283520 * 2^E,

and the numerator of 9c - 1 is 9 * N(E) - D.  For every E >= 8
(the part asks E >= 34) the two clock-34 numerators are exactly

  D * (1 + 94595305 * 2^(E-8))   and   D * (94595305 * 2^(E-8)),

so they differ by exactly D, i.e. the normalized values differ by 1:
the arms near-miss instead of merging.  The Nat corollary assumes the
scaled equation D * c = N(E) as an explicit hypothesis, as the part
allows; existence/integrality of c for the original
E = (2 * 3^28 / 3) * j, z = 756762440 * (2^E - 1) / 3^28,
c = 442415818 + 13374150672384 * z parametrization, identification of
Delayed214.stepNat with the landed shortcutStep, and the selective-214
duty composition remain explicit external links.
-/

namespace Family2DelayedNearMiss

open Delayed214

/-- Clock-34 numerator of the family-2 `c` arm. -/
theorem iter34_c_num (E : Nat) (hE : 8 ≤ E) :
    iterD 14348907 34 (-30472594 + 94595305 * 2 ^ (E + 26)) =
      14348907 * (1 + 94595305 * 2 ^ (E - 8)) := by
  have hpert : (94595305 : Int) * 2 ^ (E + 26) =
      (94595305 * 2 ^ (E - 8)) * 2 ^ 34 := by
    rw [show E + 26 = (E - 8) + 34 from by omega, pow_add_int]
    ring
  rw [hpert, iterD_add_mul_pow_two, fam2_center, fam2_center_odd]
  ring

/-- Clock-34 numerator of the family-2 `9c - 1` arm.  Its center
reaches `0` at clock 25 and stays there, with odd count 13. -/
theorem iter34_upper_num (E : Nat) (hE : 8 ≤ E) :
    iterD 14348907 34 (-288602253 + (9 * 94595305) * 2 ^ (E + 26)) =
      14348907 * (94595305 * 2 ^ (E - 8)) := by
  have hpert : ((9 * 94595305 : Int)) * 2 ^ (E + 26) =
      ((9 * 94595305) * 2 ^ (E - 8)) * 2 ^ 34 := by
    rw [show E + 26 = (E - 8) + 34 from by omega, pow_add_int]
    ring
  have hcenter : iterD 14348907 34 (-288602253 : Int) = 0 := by
    rw [show (34 : Nat) = 25 + 9 from by omega, iterD_add,
      fam2_upper_center]
    exact iterD_zero 14348907 9
  have hodd : oddCount 14348907 34 (-288602253 : Int) = 13 := by
    rw [show (34 : Nat) = 25 + 9 from by omega, oddCount_add,
      fam2_upper_center, fam2_upper_center_odd, oddCount_zero]
  rw [hpert, iterD_add_mul_pow_two, hcenter, hodd]
  ring

/-- Scaled near-miss: the clock-34 numerators differ by exactly
`D = 14348907`, for every `E ≥ 8`. -/
theorem iter34_near_miss_num (E : Nat) (hE : 8 ≤ E) :
    iterD 14348907 34 (-30472594 + 94595305 * 2 ^ (E + 26)) =
      iterD 14348907 34
          (9 * (-30472594 + 94595305 * 2 ^ (E + 26)) - 14348907) +
        14348907 := by
  have hupper : (9 : Int) * (-30472594 + 94595305 * 2 ^ (E + 26)) -
        14348907 =
      -288602253 + (9 * 94595305) * 2 ^ (E + 26) := by ring
  rw [hupper, iter34_c_num E hE, iter34_upper_num E hE]
  ring

/-- Explicit clock-34 values and the near-miss identity for a natural
parameter `c` satisfying the scaled equation of the part,
`14348907 * c = -30472594 + 6348183458283520 * 2^E`, with `E ≥ 8`
(the part asks `E ≥ 34`).  Integrality/existence of such a `c` for
the original parametrization is an explicit external link. -/
theorem iter34_values (c E : Nat) (hE : 8 ≤ E)
    (hc : (14348907 : Int) * (c : Int) =
      -30472594 + 6348183458283520 * 2 ^ E) :
    iterNat 34 c = 1 + 94595305 * 2 ^ (E - 8) ∧
      iterNat 34 (9 * c - 1) = 94595305 * 2 ^ (E - 8) ∧
      iterNat 34 c = iterNat 34 (9 * c - 1) + 1 := by
  have hcoef : (6348183458283520 : Int) * 2 ^ E =
      94595305 * 2 ^ (E + 26) := by
    rw [show E + 26 = 26 + E from by omega, pow_add_int]
    ring
  have hc' : (14348907 : Int) * (c : Int) =
      -30472594 + 94595305 * 2 ^ (E + 26) := by
    rw [hc, hcoef]
  have hcpos : 1 ≤ c := by
    by_contra h
    interval_cases c
    simp at hc'
    have hpos : (0 : Int) < 94595305 * 2 ^ (E + 26) := by positivity
    omega
  have hupper_cast : (14348907 : Int) * ((9 * c - 1 : Nat) : Int) =
      -288602253 + (9 * 94595305) * 2 ^ (E + 26) := by
    have hcast : ((9 * c - 1 : Nat) : Int) = 9 * (c : Int) - 1 := by
      omega
    rw [hcast]
    have h := hc'
    ring_nf
    ring_nf at h
    omega
  have h1 : (14348907 : Int) * (iterNat 34 c : Int) =
      14348907 * (1 + 94595305 * 2 ^ (E - 8)) := by
    rw [← iterD_mul_nat 14348907 (by decide +kernel) 34 c, hc']
    exact iter34_c_num E hE
  have h2 : (14348907 : Int) * (iterNat 34 (9 * c - 1) : Int) =
      14348907 * (94595305 * 2 ^ (E - 8)) := by
    rw [← iterD_mul_nat 14348907 (by decide +kernel) 34 (9 * c - 1),
      hupper_cast]
    exact iter34_upper_num E hE
  have key : ∀ a b : Nat,
      (14348907 : Int) * (a : Int) =
        14348907 * (1 + 94595305 * 2 ^ (E - 8)) →
      (14348907 : Int) * (b : Int) =
        14348907 * (94595305 * 2 ^ (E - 8)) →
      a = 1 + 94595305 * 2 ^ (E - 8) ∧
        b = 94595305 * 2 ^ (E - 8) ∧ a = b + 1 := by
    intro a b ha hb
    have hcast1 : ((1 + 94595305 * 2 ^ (E - 8) : Nat) : Int) =
        1 + 94595305 * (2 : Int) ^ (E - 8) := by
      push_cast
      ring
    have hcast2 : ((94595305 * 2 ^ (E - 8) : Nat) : Int) =
        94595305 * (2 : Int) ^ (E - 8) := by
      push_cast
      ring
    rw [← hcast1] at ha
    rw [← hcast2] at hb
    have ha' : a = 1 + 94595305 * 2 ^ (E - 8) :=
      Int.ofNat.inj (mul_left_cancel₀
        (show (14348907 : Int) ≠ 0 by decide) ha)
    have hb' : b = 94595305 * 2 ^ (E - 8) :=
      Int.ofNat.inj (mul_left_cancel₀
        (show (14348907 : Int) ≠ 0 by decide) hb)
    exact ⟨ha', hb', by rw [ha', hb']; omega⟩
  exact key _ _ h1 h2

/-- The near-miss identity alone, in the form stated by the part
(with `E ≥ 34` implied by `E ≥ 8`). -/
theorem iter34_near_miss (c E : Nat) (hE : 34 ≤ E)
    (hc : (14348907 : Int) * (c : Int) =
      -30472594 + 6348183458283520 * 2 ^ E) :
    iterNat 34 c = iterNat 34 (9 * c - 1) + 1 :=
  (iter34_values c E (by omega) hc).2.2

end Family2DelayedNearMiss

#print axioms Family2DelayedNearMiss.iter34_c_num
#print axioms Family2DelayedNearMiss.iter34_upper_num
#print axioms Family2DelayedNearMiss.iter34_near_miss_num
#print axioms Family2DelayedNearMiss.iter34_values
#print axioms Family2DelayedNearMiss.iter34_near_miss
