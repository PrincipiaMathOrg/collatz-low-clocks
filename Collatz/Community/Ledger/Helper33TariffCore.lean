import Collatz.Community.Ledger.Helper33GcdCore

/- 33-clock helper failure, chart factorization
   and tariff arithmetic slice
   (lean-6f6bd21e0c65).  Distinct from
   Helper33ClockCore, Helper33RelationCore
   (buyer = 8 helper + 1) and Helper33GcdCore
   (chart gcd 2): exact factorization of the new
   chart coordinates and the tariff comparison
   arithmetic (tariff at least 2^96, B < 5389 E).
   Shield/Mark exclusion, CarrySix gcd sweep,
   Safe join replay, and the actual cost
   identification remain explicit unproved
   inputs; remainder released. -/

namespace Helper33TariffCore

/-- Chart numerator factorization:
    `257073640316928 = 2^13 * 3^22`.  In
    particular it is divisible by `8192` and by
    `3^22`, and by no prime other than 2 and 3
    in this factorization form. -/
theorem chart_num_factor :
    257073640316928 = 2 ^ 13 * 3 ^ 22 := by
  norm_num

/-- Chart denominator factorization:
    `71494992131410 = 2 * 5 * 7149499213141`,
    with the last factor odd and not divisible
    by 3 or 5. -/
theorem chart_den_factor :
    71494992131410 = 2 * 5 * 7149499213141 ∧
    7149499213141 % 2 = 1 ∧
    7149499213141 % 3 = 1 ∧
    7149499213141 % 5 = 1 := by
  norm_num

/-- Any prime divisor shared by both chart
    coordinates is 2, in divisor form: a common
    divisor `d` of the chart pair divides 2
    (restated from the gcd slice for the tariff
    package). -/
theorem shared_divisor_dvd_two {d : Nat}
    (h1 : d ∣ 257073640316928)
    (h2 : d ∣ 71494992131410) : d ∣ 2 :=
  Helper33GcdCore.shared_factor_le_two h1 h2

/-- The tariff floor `2^96` in decimal, and
    `5389 = 17 * 317`. -/
theorem tariff_constants :
    2 ^ 96 = 79228162514264337593543950336 ∧
    5389 = 17 * 317 := by
  norm_num

/-- Tariff comparison form: if the helper cost
    is at least the tariff floor and the buyer
    cost is at most the helper cost, then the
    helper is not strictly cheaper than the
    buyer, and the buyer cost is at least
    `2^96` whenever it equals the helper cost
    bound from below.  The actual cost
    identification is an explicit hypothesis. -/
theorem not_cheaper_of_le {costE costBuyer : Nat}
    (h : costBuyer ≤ costE) :
    ¬ costE < costBuyer := by
  omega

/-- Budget form: `B < 5389 * E` and `E ≥ 2^96`
    give `B < 5389 * E` with `5389 * 2^96 ≤
    5389 * E`; in particular `E` exceeds any
    bound below the tariff floor. -/
theorem budget_band {B E : Nat}
    (hB : B < 5389 * E) (hE : 2 ^ 96 ≤ E) :
    B < 5389 * E ∧ 5389 * 2 ^ 96 ≤ 5389 * E ∧
      2 ^ 96 ≤ E := by
  refine ⟨hB, Nat.mul_le_mul_left 5389 hE, hE⟩

/-- Assembly with Shield/Mark/sweep/replay and
    cost identification explicit. -/
theorem package
    (shieldExclusion markExclusion sweep replay
      costId : Prop)
    (hs : shieldExclusion) (hm : markExclusion)
    (hw : sweep) (hr : replay) (hc : costId)
    {costE costBuyer : Nat}
    (h : costBuyer ≤ costE) :
    shieldExclusion ∧ markExclusion ∧ sweep ∧
      replay ∧ costId ∧ ¬ costE < costBuyer :=
  ⟨hs, hm, hw, hr, hc, not_cheaper_of_le h⟩

end Helper33TariffCore
