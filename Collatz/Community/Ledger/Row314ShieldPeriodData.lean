import Collatz.Community.Ledger.Row314ShieldPeriodRules
namespace CollatzConjecture.Row314ShieldPeriodData
open ThreeHeightSixGateCertificates (Form Gate)
open Row314ShieldPeriodRules
def sixCut : ℕ := 141928398431212690
def sixP : ℕ := 2^38*3^22
def ownCut : ℕ := 72327838184402969769120658
def seedP : ℕ := 2^64*3^34
def ownP : ℕ := 2^64*3^36

def Fits (b q : ℕ) (g : Form) := 0<g.slope ∧ g.constant≤b ∧ q%g.slope=0
instance (b q : ℕ) (g : Form) : Decidable (Fits b q g) := by unfold Fits; infer_instance
instance (a p b q : ℕ) (f g : Form) : Decidable (Valid a p b q f g) := by unfold Valid; infer_instance

theorem used_census {rs} (reg : Row314TwoFamilyIndependentOne.Used rs) :
    rs.all (fun r => decide (Fits sixCut sixP r.gate.form)) = true := by
  cases reg <;> decide +kernel

theorem interior_census {f rs} (reg : Row314ConditionalInterior.Registered f rs) :
    rs.all (fun r =>
      decide ((r.gate.form.constant%576≠82 ∧ r.gate.form.slope%576=0) ∨
        Valid ownCut seedP ownCut ownP f r.gate.form))=true := by
  cases reg <;> decide +kernel

#print axioms used_census
#print axioms interior_census
end CollatzConjecture.Row314ShieldPeriodData
