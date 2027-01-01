import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
K24 survivor mass table and freeze-replay closure certificate shape
(part `lean-5647ec45b32a`, triage `n-0b16f3c3b0`, building on
jackrichardson `n-56675ae84f` under tcejvan19 `n-ddf351d312`
adopted definitions).

Exact integer table `R_d` for `d = 0..24` on
`B(s) = 178487402196754 + 190210142896128 * s`, with
`mu_d = R_d / 2^d`, `g_d = R_{d+1} / (2 * R_d)` and net merged
children `m_{d+1} = 2 * R_d - R_{d+1}`.  The growth condition
`g_d > 9/10` is formalized in the equivalent integer form
`18 * R_d < 10 * R_{d+1}` for `4 ≤ d ≤ 23`.

The closure-certificate shape packages, as explicit fields, both-arm
contacts at cylinder-bounded clocks, gate/fee conditions, and strict
whole-cylinder affine price; the affine price criterion is proved in
intercept/slope form.  Merge-first disjoint-new union arithmetic
`R_{d+1} = 2 * R_d - m_{d+1}` is included.

Explicit remaining inputs, not proved here: wallet helper generation
and frozen replay execution, identification of the abstract
contact/gate/fee/price fields with landed definitions at actual
buyers, Shield stratum pricing at `(2,24)`, peak/fall beyond
depth 24, and transfer to other rays/rows.  No callback is
discharged by this file.
-/

namespace K24SurvivorMassTable

/-- Buyer line for the K24 census. -/
def B (s : Nat) : Nat := 178487402196754 + 190210142896128 * s

theorem B_parent (s : Nat) :
    B s = 82 + 576 * (309873962147 + 330225942528 * s) := by
  unfold B; ring

theorem B_mod_576 (s : Nat) : B s % 576 = 82 := by
  rw [B_parent]; omega

/-- Exact survivor counts `R_d`, `d = 0..24`, from `n-56675ae84f`. -/
def R : List Nat :=
  [1, 2, 4, 8, 15, 29, 56, 109, 214, 421, 830, 1639, 3241, 6416,
   12713, 25212, 50033, 99344, 197352, 392210, 779725, 1550579,
   3084338, 6136625, 12211999]

theorem R_length : R.length = 25 := by decide

theorem R20 : R[20]? = some 779725 := by decide

theorem R24 : R[24]? = some 12211999 := by decide

/-- Net merged children `m_{d+1} = 2 * R_d - R_{d+1}` at the
recorded anchor depths. -/
theorem merged_anchors :
    2 * 25212 - 50033 = 391 ∧
    2 * 392210 - 779725 = 4695 ∧
    2 * 6136625 - 12211999 = 61251 := by decide

/-- Integer form of `g_d = R_{d+1} / (2 * R_d) > 9 / 10`, namely
`18 * R_d < 10 * R_{d+1}`, for every `4 ≤ d ≤ 23` in the table.
Checked entry by entry against the exact table. -/
theorem growth_gt_nine_tenths :
    18 * 15 < 10 * 29 ∧ 18 * 29 < 10 * 56 ∧
    18 * 56 < 10 * 109 ∧ 18 * 109 < 10 * 214 ∧
    18 * 214 < 10 * 421 ∧ 18 * 421 < 10 * 830 ∧
    18 * 830 < 10 * 1639 ∧ 18 * 1639 < 10 * 3241 ∧
    18 * 3241 < 10 * 6416 ∧ 18 * 6416 < 10 * 12713 ∧
    18 * 12713 < 10 * 25212 ∧ 18 * 25212 < 10 * 50033 ∧
    18 * 50033 < 10 * 99344 ∧ 18 * 99344 < 10 * 197352 ∧
    18 * 197352 < 10 * 392210 ∧ 18 * 392210 < 10 * 779725 ∧
    18 * 779725 < 10 * 1550579 ∧ 18 * 1550579 < 10 * 3084338 ∧
    18 * 3084338 < 10 * 6136625 ∧ 18 * 6136625 < 10 * 12211999 := by
  decide

/-- No absolute fall in range: `m_{d+1} ≤ R_d`, equivalently
`R_d ≤ R_{d+1}`, at every table step `d = 0..23`. -/
theorem no_absolute_fall :
    1 ≤ 2 ∧ 2 ≤ 4 ∧ 4 ≤ 8 ∧ 8 ≤ 15 ∧ 15 ≤ 29 ∧ 29 ≤ 56 ∧
    56 ≤ 109 ∧ 109 ≤ 214 ∧ 214 ≤ 421 ∧ 421 ≤ 830 ∧
    830 ≤ 1639 ∧ 1639 ≤ 3241 ∧ 3241 ≤ 6416 ∧ 6416 ≤ 12713 ∧
    12713 ≤ 25212 ∧ 25212 ≤ 50033 ∧ 50033 ≤ 99344 ∧
    99344 ≤ 197352 ∧ 197352 ≤ 392210 ∧ 392210 ≤ 779725 ∧
    779725 ≤ 1550579 ∧ 1550579 ≤ 3084338 ∧
    3084338 ≤ 6136625 ∧ 6136625 ≤ 12211999 := by
  decide

/-- Merge-first disjoint-new union arithmetic: if `m` of the `2 * R`
children merge away, the next frontier is `2 * R - m`. -/
theorem merge_union (R m : Nat) (hm : m ≤ 2 * R) :
    2 * R - m + m = 2 * R := by omega

/-- Strict affine price on a whole cylinder, in intercept/slope
form: `p + q * z < u + v * z` for every `z ≥ 0` iff the intercept
is strict and the slope does not exceed. -/
theorem affine_price_iff (p q u v : Int) :
    (∀ z : Int, 0 ≤ z → p + q * z < u + v * z) ↔ p < u ∧ q ≤ v := by
  constructor
  · intro h
    constructor
    · simpa using h 0 (le_refl 0)
    · by_contra hq
      have hq : v < q := by omega
      have h0 := h 0 (le_refl 0)
      have hz := h (u - p + 1) (by omega)
      nlinarith
  · rintro ⟨hp, hq⟩ z hz
    nlinarith [mul_le_mul_of_nonneg_right hq hz]

/-- Freeze-replay closure certificate shape for a helper
`c(s) = alpha + beta * s` on a cylinder.  Contact, gate, and fee
conditions at landed definitions are explicit fields; strict
whole-cylinder price is the affine intercept/slope criterion. -/
structure ClosureCertificate where
  alpha : Int
  beta : Int
  lowerContact : Prop
  upperContact : Prop
  gate : Prop
  fee : Prop
  priceIntercept : Int
  priceSlope : Int
  budgetIntercept : Int
  budgetSlope : Int
  lower_ok : lowerContact
  upper_ok : upperContact
  gate_ok : gate
  fee_ok : fee
  price_ok : priceIntercept < budgetIntercept ∧
    priceSlope ≤ budgetSlope

/-- A closure certificate gives strict price at every cylinder
parameter `z ≥ 0`, together with its contact/gate/fee fields. -/
theorem ClosureCertificate.closes (cert : ClosureCertificate) :
    cert.lowerContact ∧ cert.upperContact ∧ cert.gate ∧ cert.fee ∧
      ∀ z : Int, 0 ≤ z →
        cert.priceIntercept + cert.priceSlope * z <
          cert.budgetIntercept + cert.budgetSlope * z :=
  ⟨cert.lower_ok, cert.upper_ok, cert.gate_ok, cert.fee_ok,
    (affine_price_iff _ _ _ _).2 cert.price_ok⟩

end K24SurvivorMassTable

#print axioms K24SurvivorMassTable.B_parent
#print axioms K24SurvivorMassTable.growth_gt_nine_tenths
#print axioms K24SurvivorMassTable.affine_price_iff
#print axioms K24SurvivorMassTable.ClosureCertificate.closes
