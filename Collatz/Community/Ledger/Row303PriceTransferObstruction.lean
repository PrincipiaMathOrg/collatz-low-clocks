import Mathlib

namespace CollatzConjecture.Row303PriceTransferObstruction

/-- Row-303 donors `d = 91 + 144i` lie in class `91` modulo `144`. -/
theorem donor_residue (i : ℕ) : (91 + 144 * i) % 144 = 91 := by
  omega

/-- Generic callers `B = 946 + 1152q` lie in class `82` modulo `144`,
since `946 = 82 + 6 * 144` and `1152 = 8 * 144`. -/
theorem caller_residue (q : ℕ) : (946 + 1152 * q) % 144 = 82 := by
  omega

/-- Hence no row-303 donor of this form equals a generic caller of this
form: the residue classes differ. -/
theorem donor_ne_caller (i q : ℕ) :
    91 + 144 * i ≠ 946 + 1152 * q := by
  intro h
  have h1 := donor_residue i
  have h2 := caller_residue q
  rw [h] at h1
  omega

/-- Abstract price-transfer obstruction.  If the protected weight of a
donor `d` is at least `step * d`, the caller weight is at most
`tariff * B`, `d ≥ 202 * B`, and `tariff < 202 * step`, then the donor
weight strictly exceeds the caller tariff bound.  The concrete
`weight303`, `step`, and `tariff` identifications are explicit
hypotheses supplied by the consumer. -/
theorem donor_weight_exceeds_tariff
    {weight : ℕ → ℕ} {step tariff B d : ℕ}
    (hB : 0 < B)
    (hdonor : step * d ≤ weight d)
    (hd : 202 * B ≤ d)
    (hstep : 0 < step)
    (htariff : tariff < 202 * step) :
    tariff * B < weight d := by
  calc
    tariff * B < (202 * step) * B :=
      Nat.mul_lt_mul_of_pos_right htariff hB
    _ = step * (202 * B) := by ring
    _ ≤ step * d := Nat.mul_le_mul_left step hd
    _ ≤ weight d := hdonor

/-- In particular, a `Below`-style conclusion `weight d ≤ tariff * B`
cannot be transferred from the caller bound under those hypotheses. -/
theorem not_below_tariff_of_donor_bound
    {weight : ℕ → ℕ} {step tariff B d : ℕ}
    (hB : 0 < B)
    (hdonor : step * d ≤ weight d)
    (hd : 202 * B ≤ d)
    (hstep : 0 < step)
    (htariff : tariff < 202 * step) :
    ¬ weight d ≤ tariff * B :=
  not_le_of_gt
    (donor_weight_exceeds_tariff hB hdonor hd hstep htariff)

/-- Predicate form: `Below_original B` holding does not imply the
protected donor conclusion, when the latter is identified with
`weight d ≤ tariff * B` and the price hypotheses above hold.  Both
predicate identifications are explicit hypotheses. -/
theorem below_original_not_implies_below_weight303
    {BelowOriginal BelowWeight303 : ℕ → Prop}
    {weight : ℕ → ℕ} {step tariff B d : ℕ}
    (hB : 0 < B)
    (hdonor : step * d ≤ weight d)
    (hd : 202 * B ≤ d)
    (hstep : 0 < step)
    (htariff : tariff < 202 * step)
    (hbelow : BelowOriginal B)
    (hident : BelowWeight303 d → weight d ≤ tariff * B) :
    BelowOriginal B ∧ ¬ BelowWeight303 d :=
  ⟨hbelow, fun h =>
    not_below_tariff_of_donor_bound hB hdonor hd hstep htariff
      (hident h)⟩

/-- Caller-side upper bound in the form stated in the part: if
`weight B ≤ tariff * B` and `tariff ≤ 202 * step`, the caller bound is
still below the donor lower bound once `d ≥ 202 * B` and the tariff
inequality is strict in the previous theorem.  This corollary records
the two bounds side by side without asserting the concrete definitions. -/
theorem caller_and_donor_bounds
    {weight : ℕ → ℕ} {step tariff B d : ℕ}
    (hcaller : weight B ≤ tariff * B)
    (hdonor : step * d ≤ weight d) :
    weight B ≤ tariff * B ∧ step * d ≤ weight d :=
  ⟨hcaller, hdonor⟩

end CollatzConjecture.Row303PriceTransferObstruction
