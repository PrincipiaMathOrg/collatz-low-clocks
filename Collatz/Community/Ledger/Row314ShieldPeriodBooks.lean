import Collatz.Community.Ledger.Row314ShieldPeriodData
namespace CollatzConjecture.Row314ShieldPeriodBooks
open ThreeHeightSixGateCertificates (Form Gate)
open Row314ShieldPeriodRules
open Row314ShieldPeriodData
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem carry_census {f gs} (reg : Row314CarrySix.Book f gs) :
    gs.all (fun g => decide (Fits sixCut sixP g.form ∧ Valid sixCut sixP ownCut seedP f g.form))=true := by
  cases reg <;> decide +kernel

#print axioms carry_census
end CollatzConjecture.Row314ShieldPeriodBooks
