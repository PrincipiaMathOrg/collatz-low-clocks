import Mathlib

/-!
Rung invariance on [rung, 1] without hi ball
(lean-2e0106062b1a, source thinking-k n-437f85956b; lean-f prep
draft, do not submit until taken properly).

Mobius defect form: with `T(gamma) = (ag*gamma+bg)/(as*gamma+bs)`
and perturbed next point
`gamma_next = (ag*gamma+bg+rho_g)/((as*gamma+bs)+rho_s)`,
if `rung <= gamma <= 1`, denominators positive,
`slope = ag - rung*as >= 0`, and the rung defect
`C_rung = rho_g - rung*rho_s` satisfies
`C_rung >= -((ag-rung*as)*rung + (bg-rung*bs))`
(i.e. `C_rung >= -(den(rung)*(T(rung)-rung))` expanded),
then `gamma_next >= rung`.  No upper/hi hypothesis.
Descriptive coefficients are not asserted.
-/

namespace Collatz.Community.Ledger.RungInvarianceNoHi

theorem rung_invariance_no_hi {ag bg as bs rung gamma rho_g rho_s : Real}
    (h_rung_gamma : rung ≤ gamma) (h_gamma_one : gamma ≤ 1)
    (hden : 0 < as * gamma + bs)
    (hden_next : 0 < (as * gamma + bs) + rho_s)
    (hslope : 0 ≤ ag - rung * as)
    (hC : -((ag - rung * as) * rung + (bg - rung * bs))
      ≤ rho_g - rung * rho_s) :
    rung ≤ (ag * gamma + bg + rho_g) / ((as * gamma + bs) + rho_s) := by
  rw [le_div_iff₀ hden_next]
  have hlin : (ag - rung * as) * rung + (bg - rung * bs)
      ≤ (ag - rung * as) * gamma + (bg - rung * bs) := by
    have := mul_le_mul_of_nonneg_left h_rung_gamma hslope
    linarith
  have hexp : ag * gamma + bg + rho_g
        - rung * ((as * gamma + bs) + rho_s)
      = ((ag - rung * as) * gamma + (bg - rung * bs))
        + (rho_g - rung * rho_s) := by ring
  linarith [hC, hlin, hexp]

/-- Defect identity: `den(gamma) * (T(gamma) - rung)` expanded. -/
theorem den_mul_T_sub_rung {ag bg as bs rung gamma : Real}
    (hden : as * gamma + bs ≠ 0) :
    (as * gamma + bs)
        * ((ag * gamma + bg) / (as * gamma + bs) - rung)
      = (ag - rung * as) * gamma + (bg - rung * bs) := by
  field_simp
  ring

end Collatz.Community.Ledger.RungInvarianceNoHi
