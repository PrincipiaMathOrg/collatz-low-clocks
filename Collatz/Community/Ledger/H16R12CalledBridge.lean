/-!
# H16 `r = 12` Called bridge at offset 263945266 (depth 57)

Standalone formalization of the new `r = 12` Called bridge helper from
`n-78112c595c` (rajagopalnagarajan): at the buyer
`B(z) = 61761185959157074 + 77998046721343488 * z`, the helper
`H(z) = 49736676348141379868392498 + 62812323716259432401731584 * z`
(its slope is `2^54 * 3^20`) through `Paired.of729_220` gate `0`
`(12287026, 9437184)` with caller form `⟨546706, 419904⟩`, and Foot
gate `b729_257[17]` `(3191698, 2359296)`. The `NativeProfileFlow`
helper receipt is `['P', 'book729_220', 0, 'b729_257', 17]`
(zero-based); the two indices are recorded as `r12GateIdx` and
`r12FootIdx` below.

The certificate pattern (residue `2098` mod `2304`, Raised avoidance
for every translate, the ordinary price at the buyer, the gate
identity `a + s * z = ga + gs * (u + m * z)` for all `z`, and caller
Foot containment `pf0 + pf1 * (u + m * z) = fc + fs * (w0 + q * z)`
for all `z`) mirrors the landed `H16CalledBridgeHelpers` file for
the `r = 1` / `r = 15` bridges (`n-b2f6004339`); catalogue numerals
`ga, gs` and the caller form are the same `book729_220[0]` /
`ray729_220` data used there. Adding this helper drops the upper
`r = 12` forest replay from 86,965 leaves to 85,128 leaves at maximum
depth 65 (`n-78112c595c`); that census and the catalogue
`Called -> price / Supported` identification are kept as explicit
hypotheses here. No row-314 callback is discharged by this file
alone.
-/

namespace CollatzConjecture.H16R12CalledBridge

/-- Buyer intercept at H16 `r = 12`. -/
def B0r12 : Nat := 61761185959157074

/-- Buyer slope at the H16 buyers. -/
def B1 : Nat := 77998046721343488

/-- Receipt gate index: `book729_220[0]`. -/
def r12GateIdx : Nat := 0

/-- Receipt Foot-gate index: `b729_257[17]`. -/
def r12FootIdx : Nat := 17

/-- A Called bridge-helper certificate at a buyer `(B0, B1)`, through the
JointCheap gate `(ga, gs)` with caller form `(pf0, pf1)` and Foot gate
`(fc, fs)`: here `u = (a - ga) / gs`, `m = s / gs`,
`w0 = (pf0 + pf1 * u - fc) / fs` and `q = pf1 * m / fs`. Identical in
shape to the certificate in the landed `H16CalledBridgeHelpers`. -/
structure CalledCert (a s ga gs pf0 pf1 fc fs u m w0 q B0 : Nat) : Prop where
  residue : a % 2304 = 2098
  raised : ∀ t : Nat, (a + s * t) % 2304 ≠ 1522 ∧ (a + s * t) % 4608 ≠ 370 ∧
    (a + s * t) % 9216 ≠ 2674 ∧ (a + s * t) % 9437184 ≠ 6010930
  price_intercept : a < 2 ^ 30 * B0
  price_slope : s ≤ 2 ^ 30 * B1
  gate_congr : a % gs = ga % gs
  gate_dvd : s % gs = 0
  gate_eq : a = ga + gs * u
  slope_eq : s = gs * m
  foot_intercept : pf0 + pf1 * u = fc + fs * w0
  foot_slope : pf1 * m = fs * q

/-- Raised avoidance for every translate, from slope divisibility by the
four Raised moduli and the four residue inequations at `a` itself. -/
theorem raised_of (a s : Nat)
    (h2304 : s % 2304 = 0) (h4608 : s % 4608 = 0) (h9216 : s % 9216 = 0)
    (h9437184 : s % 9437184 = 0)
    (ha2304 : a % 2304 ≠ 1522) (ha4608 : a % 4608 ≠ 370)
    (ha9216 : a % 9216 ≠ 2674) (ha9437184 : a % 9437184 ≠ 6010930) :
    ∀ t : Nat, (a + s * t) % 2304 ≠ 1522 ∧ (a + s * t) % 4608 ≠ 370 ∧
      (a + s * t) % 9216 ≠ 2674 ∧ (a + s * t) % 9437184 ≠ 6010930 := by
  intro t
  have e1 : (s * t) % 2304 = 0 := by
    rw [Nat.mul_mod, h2304]
    simp
  have e2 : (s * t) % 4608 = 0 := by
    rw [Nat.mul_mod, h4608]
    simp
  have e3 : (s * t) % 9216 = 0 := by
    rw [Nat.mul_mod, h9216]
    simp
  have e4 : (s * t) % 9437184 = 0 := by
    rw [Nat.mul_mod, h9437184]
    simp
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Gate congruence of a Called certificate, from the gate identity. -/
theorem gate_congr_of_cert {a s ga gs pf0 pf1 fc fs u m w0 q B0 : Nat}
    (h : CalledCert a s ga gs pf0 pf1 fc fs u m w0 q B0) :
    a % gs = ga % gs := by
  rw [h.gate_eq, Nat.add_mul_mod_self_left]

/-- The helper values are the gate values at `t = u + m * z`, for every
translate `z`: the caller sees the Called helper at those parameters. -/
theorem helper_eq_gate_of_cert {a s ga gs pf0 pf1 fc fs u m w0 q B0 : Nat}
    (h : CalledCert a s ga gs pf0 pf1 fc fs u m w0 q B0) (z : Nat) :
    a + s * z = ga + gs * (u + m * z) := by
  rw [h.gate_eq, h.slope_eq, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- Caller Foot containment for every translate: the caller subprogression
`pf0 + pf1 * (u + m * z)` lies in the Foot gate progression
`fc + fs * (w0 + q * z)`. -/
theorem caller_foot_of_cert {a s ga gs pf0 pf1 fc fs u m w0 q B0 : Nat}
    (h : CalledCert a s ga gs pf0 pf1 fc fs u m w0 q B0) (z : Nat) :
    pf0 + pf1 * (u + m * z) = fc + fs * (w0 + q * z) := by
  rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc pf1 m z,
    ← Nat.mul_assoc fs q z, h.foot_slope, ← Nat.add_assoc,
    h.foot_intercept, Nat.add_assoc]

/-- Depth-57 `r = 12` bridge at offset 263945266: gate `book729_220[0]`,
Foot `b729_257[17]`, at the `r = 12` buyer
`(61761185959157074, 77998046721343488)`. -/
theorem certR12_depth57 : CalledCert 49736676348141379868392498 (2 ^ 54 * 3 ^ 20)
    12287026 9437184 546706 419904 3191698 2359296
    5270287868514737008 6655833320221310976 937998011754698065 1184595334580404224
    B0r12 where
  residue := by decide
  raised := raised_of _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  price_intercept := by decide
  price_slope := by decide
  gate_congr := by decide
  gate_dvd := by decide
  gate_eq := by decide
  slope_eq := by decide
  foot_intercept := by decide
  foot_slope := by decide

/-- The `r = 12` helper equals the `book729_220[0]` gate value at
`t = 5270287868514737008 + 6655833320221310976 * z`, for every `z`. -/
theorem helper_eq_gate_r12 (z : Nat) :
    49736676348141379868392498 + (2 ^ 54 * 3 ^ 20) * z =
      12287026 + 9437184 * (5270287868514737008 + 6655833320221310976 * z) :=
  helper_eq_gate_of_cert certR12_depth57 z

/-- Caller Foot containment at `r = 12`: the `ray729_220` caller at those
parameters lies in the Foot gate `b729_257[17]` progression, for every `z`. -/
theorem caller_foot_r12 (z : Nat) :
    546706 + 419904 * (5270287868514737008 + 6655833320221310976 * z) =
      3191698 + 2359296 * (937998011754698065 + 1184595334580404224 * z) :=
  caller_foot_of_cert certR12_depth57 z

/-- The original fee (price) bound at the `r = 12` buyer: the helper
intercept is strictly below `2^30` times the buyer intercept, and the
helper slope is at most `2^30` times the buyer slope. -/
theorem fee_r12 :
    49736676348141379868392498 < 2 ^ 30 * B0r12 ∧
      (2 ^ 54 * 3 ^ 20) ≤ 2 ^ 30 * B1 :=
  ⟨certR12_depth57.price_intercept, certR12_depth57.price_slope⟩

/-- The receipt residue `2098` mod `2304` holds at every translate `z`
(the slope `2^54 * 3^20` is divisible by `2304`). -/
theorem residue_all_r12 (z : Nat) :
    (49736676348141379868392498 + (2 ^ 54 * 3 ^ 20) * z) % 2304 = 2098 := by
  have hs : ((2 ^ 54 * 3 ^ 20) * z) % 2304 = 0 := by
    rw [Nat.mul_mod]
    simp [show (2 ^ 54 * 3 ^ 20) % 2304 = 0 from by decide]
  rw [Nat.add_mod, hs, Nat.add_zero]

/-- Catalogue link, kept explicit: from a Called certificate to the
catalogue `Supported` predicate at the buyer. This identification is an
hypothesis, not proved here. -/
structure CatalogueLink (Supported : Nat → Nat → Prop) : Prop where
  supported_of_cert : ∀ a s ga gs pf0 pf1 fc fs u m w0 q B0 : Nat,
    CalledCert a s ga gs pf0 pf1 fc fs u m w0 q B0 → Supported a s

theorem supported_of_cert {Supported : Nat → Nat → Prop}
    (link : CatalogueLink Supported)
    {a s ga gs pf0 pf1 fc fs u m w0 q B0 : Nat}
    (h : CalledCert a s ga gs pf0 pf1 fc fs u m w0 q B0) : Supported a s :=
  link.supported_of_cert a s ga gs pf0 pf1 fc fs u m w0 q B0 h

/-- Forest census hypothesis, kept explicit: the `r = 12` upper forest
with this Called bridge has 85,128 leaves of maximum depth 65
(`n-78112c595c`, replay `check.cc 65`); down from 86,965 leaves
without the helper. The enumeration itself is not replayed here. -/
structure ForestCensusHyp (leaves depth : Nat) : Prop where
  leaves_eq : leaves = 85128
  depth_le : depth ≤ 65

theorem supported_with_census {Supported : Nat → Nat → Prop}
    (link : CatalogueLink Supported) {leaves depth : Nat}
    (hcen : ForestCensusHyp leaves depth) :
    Supported 49736676348141379868392498 (2 ^ 54 * 3 ^ 20) ∧
      leaves = 85128 ∧ depth ≤ 65 :=
  ⟨supported_of_cert link certR12_depth57, hcen.leaves_eq, hcen.depth_le⟩

end CollatzConjecture.H16R12CalledBridge
