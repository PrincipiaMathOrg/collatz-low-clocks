import Collatz.Community.Ledger.InverseMultiplierCore

/- Inverse-debt rectangle (lean-e61be0fbb845), staged core.
   Parameter arithmetic: z = 112, J = 199, K = 161 give native
   H = J + K + 104 = 464 and raw R = H + 26 = 490; extensions
   K = 186, 651, 1005 and seven-clock K = 366. NOT established
   here: the 1832-probe census (only self), WalletInverseDebt /
   WalletActualDebt instantiation, the CRT chart conclusion
   not Bounded tariff h 490, or the K extensions.
   Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.InverseDebtRectangleCore

theorem params : 199 + 161 + 104 = 464 ∧ 464 + 26 = 490 := by norm_num

theorem extensions : 186 < 366 ∧ 366 < 651 ∧ 651 < 1005 := by norm_num

/-- Negation interface: if every bounded witness at raw clock 490
    equals the self probe and the caller is not self, then no
    bounded witness exists. -/
theorem not_bounded_of_only_self {α : Type} {bounded : α → Prop}
    {self caller : α} (honly : ∀ x, bounded x → x = self)
    (hne : caller ≠ self) : ¬ bounded caller := by
  intro h
  exact hne (honly caller h)

end CollatzConjecture.InverseDebtRectangleCore
