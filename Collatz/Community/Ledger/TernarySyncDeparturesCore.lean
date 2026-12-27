import Mathlib

/-!
# Ternary donor synchronization, slice 2: departure difference

Part `lean-7c3da278cf1f`, staged remainder after
`TernarySyncCore` landed (note `n-0af13b44d5`).

This slice proves the departure-count half of the synchronization
statement at the residual-equation interface level: if the two
arms meet at equal clock `i = l` with centered residuals
`2^i * (W + 1) = 3^fV * (V + 1) + R` and
`2^i * (W + 1) = 3^fU * (U + 1) + R` sharing the same residual
`R`, and `V + 1 = 3^j * (U + 1)`, then `fU = fV + j`: the `U`
arm has exactly `j` more odd departures.  Also: residual
uniqueness at fixed clock and departure count, and the
contrapositive separation when departure counts differ by
other than `j`.

Explicit remaining, not proved here: the `shortcutStep`
instantiation of the residual equations (including why the
residuals coincide), the Laurent power-gap bound, and the
`StepOnS` / `OneFamilyChainEndToEnd` link toward
`noDivergentOrbit` and `noNontrivialCycle`.  Collatz is not
proved.
-/

namespace TernarySyncDeparturesCore

/-- Powers of three are injective in the exponent. -/
theorem pow_three_inj {a b : ℕ} (h : 3 ^ a = 3 ^ b) : a = b := by
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) h

/-- Departure difference: equal clock, equal residual, and
`V + 1 = 3^j * (U + 1)` force `fU = fV + j`. -/
theorem departures_diff {U V W i fU fV j R : ℕ}
    (hV : V + 1 = 3 ^ j * (U + 1))
    (harmV : 2 ^ i * (W + 1) = 3 ^ fV * (V + 1) + R)
    (harmU : 2 ^ i * (W + 1) = 3 ^ fU * (U + 1) + R) :
    fU = fV + j := by
  have h1 : 3 ^ fV * (V + 1) = 3 ^ fU * (U + 1) := by omega
  rw [hV] at h1
  have h2 : 3 ^ (fV + j) * (U + 1) = 3 ^ fU * (U + 1) := by
    rw [pow_add]; linarith [h1]
  have h3 : 3 ^ (fV + j) = 3 ^ fU :=
    Nat.mul_right_cancel (Nat.succ_pos U) h2
  exact (pow_three_inj h3).symm

/-- Residual uniqueness: at fixed clock, meeting value and
departure count, the centered residual is determined. -/
theorem residual_unique {x W i f R₁ R₂ : ℕ}
    (h₁ : 2 ^ i * (W + 1) = 3 ^ f * (x + 1) + R₁)
    (h₂ : 2 ^ i * (W + 1) = 3 ^ f * (x + 1) + R₂) :
    R₁ = R₂ := by omega

/-- Separation: if the departure counts do not differ by `j`,
the two arms cannot meet at equal clock with equal residual. -/
theorem no_meet_of_diff_ne {U V W i fU fV j R : ℕ}
    (hV : V + 1 = 3 ^ j * (U + 1))
    (hne : fU ≠ fV + j)
    (harmV : 2 ^ i * (W + 1) = 3 ^ fV * (V + 1) + R) :
    2 ^ i * (W + 1) ≠ 3 ^ fU * (U + 1) + R := by
  intro harmU
  exact hne (departures_diff hV harmV harmU)

/-- The donor relation in the part statement gives
`V + 1 = 3^j * (U + 1)` whenever `j ≥ 1`. -/
theorem donor_succ_eq {U j : ℕ} (hj : 1 ≤ j) :
    (3 ^ j * (U + 1) - 1) + 1 = 3 ^ j * (U + 1) := by
  have h : 1 ≤ 3 ^ j * (U + 1) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

/-- Package: for the literal donor `V = 3^j * (U + 1) - 1`,
equal-clock equal-residual meeting forces `fU = fV + j`. -/
theorem donor_departures {U W i fU fV j R : ℕ} (hj : 1 ≤ j)
    (harmV : 2 ^ i * (W + 1)
      = 3 ^ fV * ((3 ^ j * (U + 1) - 1) + 1) + R)
    (harmU : 2 ^ i * (W + 1) = 3 ^ fU * (U + 1) + R) :
    fU = fV + j :=
  departures_diff (donor_succ_eq hj) harmV harmU

end TernarySyncDeparturesCore
