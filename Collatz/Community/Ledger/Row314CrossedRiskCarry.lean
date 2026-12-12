import Collatz.Community.Ledger.Row314CrossedRiskCore
import Collatz.Community.Ledger.Row314CarrySixCatalog

namespace CollatzConjecture.Row314CrossedRiskCarry

open Row314CrossedRiskCore (srcVal missForm missForm_sound)

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem carrySix_miss_check {f gs} (reg : Row314CarrySix.Book f gs) :
    gs.all (fun g => missForm g.form) = true := by
  cases reg <;> decide +kernel

theorem carrySix_miss (z a : ℕ) : ¬ Row314CarrySix.Edge a (srcVal z) := by
  rintro ⟨f, gs, reg, g, hg, t, _, eq⟩
  have ok := List.all_eq_true.mp (carrySix_miss_check reg) g hg
  exact missForm_sound ok eq

#print axioms carrySix_miss_check
#print axioms carrySix_miss

end CollatzConjecture.Row314CrossedRiskCarry
