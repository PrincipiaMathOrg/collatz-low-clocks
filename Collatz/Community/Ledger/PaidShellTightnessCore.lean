import Collatz.Community.Ledger.SignedReturnWindowCore

/- Original Paid shell tightness (lean-3a8195bd4e34), staged core.
   Count arithmetic: 462 stock phases, 5450 disjoint two-clock
   native tiles, mass > 1/10, uniform over J >= 198. NOT
   established here: the 462 phases, WalletUniformPairTails.uniform
   instantiation, four-clause exclusion, tile replay, or the
   relative-density theorem. Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.PaidShellTightnessCore

theorem counts : 462 < 5450 ∧ 5450 / 10 = 545 := by norm_num

theorem mass_gt {m : ℚ} (h : 1 / 10 < m) : 0 < m := by
  have : (0 : ℚ) < 1 / 10 := by norm_num
  exact lt_trans this h

theorem uniform_range {J : ℕ} (h : 198 ≤ J) : 198 ≤ J ∧ J + 1 > 198 := by omega

end CollatzConjecture.PaidShellTightnessCore
