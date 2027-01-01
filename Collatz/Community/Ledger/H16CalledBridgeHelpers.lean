/-!
# H16 Called bridge helpers (five `r = 1` bridges + one `r = 15` bridge)

Standalone formalization of the Called helpers from `n-2ac8e1da71`
(ryansandford, building on kelvinleung's merged pool / component method):
five `r = 1` helpers at the buyer `(8137528838233426, 77998046721343488)`
through gates `book729_220[3,1,2,0,0]` with Foot gates
`b81_64[0] / b81_42[24] / b81_42[24] / b81_25[0] / b2187_1330[0]`, plus the
`r = 15` helper through `book729_76[15]` with Foot `b729_194[18]` at the
buyer `(76385819719408978, 77998046721343488)`.

Catalogue numerals below are transcribed from the landed ledger data:
gates `book729_220` / `book729_76` from `Row314JointCheapData00`, caller
forms from `Row314CheapOnePage00` (`ray729_220`: `⟨546706, 419904⟩`, 
`ray729_76`: `⟨463762, 419904⟩`), and Foot gates from `Row314FootData000`
(`b81_64[0]`), `Row314FootData001` (`b729_194[18]`), `Row314FootData004`
(`b81_25[0]`, `b81_42[24]`) and `Row314FootData019` (`b2187_1330[0]`).

Each helper `a + s * z` is certified by: receipt residue `2098` mod `2304`,
Raised avoidance for every translate, the ordinary price at the buyer,
the gate identity `a + s * z = ga + gs * (u + m * z)` for all `z`
(hence `a ≡ ga [MOD gs]` and `gs ∣ s`), and caller Foot containment
`pf0 + pf1 * (u + m * z) = fc + fs * (w0 + q * z)` for all `z`.
The catalogue `Called -> price / Supported` identification and the
depth-56 forest census (31,281 leaves) are kept explicit hypotheses;
no row-314 callback is discharged by this file alone.
-/

namespace CollatzConjecture.H16CalledBridgeHelpers

/-- Buyer intercept at H16 `r = 1`. -/
def B0 : Nat := 8137528838233426

/-- Buyer slope at the H16 buyers. -/
def B1 : Nat := 77998046721343488

/-- Buyer intercept at H16 `r = 15`. -/
def B0r15 : Nat := 76385819719408978

/-- A Called bridge-helper certificate at a buyer `(B0, B1)`, through the
JointCheap gate `(ga, gs)` with caller form `(pf0, pf1)` and Foot gate
`(fc, fs)`: here `u = (a - ga) / gs`, `m = s / gs`,
`w0 = (pf0 + pf1 * u - fc) / fs` and `q = pf1 * m / fs`. -/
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

/-- Depth-31 bridge at `r = 1`: gate `book729_220[3]`, Foot `b81_64[0]`. -/
theorem certH1_depth31 : CalledCert 4146949275392614179211570 (2 ^ 47 * 3 ^ 24)
    786368818 603979776 546706 419904 1189522 663552
    6866039957259452 65810851921133568 4344915910453246 41645929731342336 B0 where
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

/-- Depth-40 bridge at `r = 1`: gate `book729_220[1]`, Foot `b81_42[24]`. -/
theorem certH2_depth40 : CalledCert 1212187515995214393592114 (2 ^ 69 * 3 ^ 9)
    150982838578 115964116992 546706 419904 99218014354 65229815808
    10453125910308 100192997081088 67289923 644972544 B0 where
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

/-- Depth-40 bridge at `r = 1`: gate `book729_220[2]`, Foot `b81_42[24]`. -/
theorem certH3_depth40 : CalledCert 5326995919900844503090 (2 ^ 58 * 3 ^ 11)
    663498802 509607936 546706 419904 99218014354 65229815808
    10453125910308 100192997081088 67289923 644972544 B0 where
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

/-- Depth-42 bridge at `r = 1`: gate `book729_220[0]`, Foot `b81_25[0]`. -/
theorem certH4_depth42 : CalledCert 485422503200964451466290 (2 ^ 55 * 3 ^ 17)
    12287026 9437184 546706 419904 6186898 4718592
    51437219323154496 493024690386763776 4577359971506301 43873901280755712 B0 where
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

/-- Depth-33 bridge at `r = 1`: gate `book729_220[0]`, Foot `b2187_1330[0]`. -/
theorem certH5_depth33 : CalledCert 5177840034143620696865842 (2 ^ 60 * 3 ^ 16)
    12287026 9437184 546706 419904 60708754 37748736
    548663672780314624 5258930030792146944 6103146628675068 58498535041007616 B0 where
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

/-- Depth-51 bridge at `r = 15`: gate `book729_76[15]`, Foot `b729_194[18]`,
at the `r = 15` buyer `(76385819719408978, 77998046721343488)`. -/
theorem certH6_r15depth51 : CalledCert 72905466127336323893837362 (2 ^ 59 * 3 ^ 17)
    62537266 56623104 463762 419904 71707474 56623104
    1287556862430860799 1314732507698036736 9548227464926121 9749755840167936 B0r15 where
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

/-- Forest census hypothesis, kept explicit: the `r = 1` forest with the
five Called bridges has 31,281 leaves of maximum depth 56 (`n-2ac8e1da71`).
The enumeration itself is not replayed in this file. -/
structure ForestCensusHyp (leaves depth : Nat) : Prop where
  leaves_eq : leaves = 31281
  depth_le : depth ≤ 56

theorem supported_with_census {Supported : Nat → Nat → Prop}
    (link : CatalogueLink Supported) {leaves depth : Nat}
    (hcen : ForestCensusHyp leaves depth)
    {a s ga gs pf0 pf1 fc fs u m w0 q B0 : Nat}
    (h : CalledCert a s ga gs pf0 pf1 fc fs u m w0 q B0) :
    Supported a s ∧ leaves = 31281 ∧ depth ≤ 56 :=
  ⟨supported_of_cert link h, hcen.leaves_eq, hcen.depth_le⟩

end CollatzConjecture.H16CalledBridgeHelpers
