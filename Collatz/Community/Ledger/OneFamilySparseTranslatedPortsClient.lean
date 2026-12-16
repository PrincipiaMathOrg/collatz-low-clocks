import Collatz.Community.Ledger.OneFamilySparseTranslatedPorts

namespace CollatzConjecture.OneFamilySparseTranslatedPortsClient
open OneFamilySparseTranslatedPorts
open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)

theorem all_rows : rows.length = 116 ∧
    (rows.filter (fun r => r.residue%3 == 0)).length = 43 ∧
    (rows.filter (fun r => r.residue%3 == 2)).length = 73 := counts

theorem different_classes : (rows.map (fun r => r.residue%3^8)).Nodup ∧
    rows.all (fun r => decide (8 ≤ r.depth)) = true := separated

theorem wallet {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ)
    (found : covers v = true) (below : TriplingAgreementBelowWith V P (10+144*v)) :
    (P (10+144*v) ↔ P 1) ∧ (P (9*(10+144*v)-1) ↔ P 1) := paid inv found below

theorem original : StepOn Residual4 ↔
    StepOn (fun b => Residual4 b ∧ covers (b/144) = false) := residual_iff

theorem phase_zero_control : covers 106279327100364062215614 = true := by decide +kernel
theorem phase_two_control : covers 265993523813223312687077 = true := by decide +kernel

#print axioms OneFamilySparseTranslatedPorts.table_valid
#print axioms OneFamilySparseTranslatedPorts.paid_of_sources
#print axioms different_classes
#print axioms all_rows
#print axioms wallet
#print axioms original
#print axioms phase_zero_control
#print axioms phase_two_control
end CollatzConjecture.OneFamilySparseTranslatedPortsClient
