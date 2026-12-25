import Collatz.Community.Ledger.Row314SignedDirectPage0
import Collatz.Community.Ledger.Row314SignedDirectPage1
import Collatz.Community.Ledger.Row314SignedDirectPage2
import Collatz.Community.Ledger.Row314SignedDirectPage3
import Collatz.Community.Ledger.Row314SignedDirectPage4
import Collatz.Community.Ledger.Row314SignedDirectPage5
import Collatz.Community.Ledger.Row314SignedDirectPage6
import Collatz.Community.Ledger.Row314SignedDirectPage7

namespace CollatzConjecture.Row314SignedDirectCatalogue
open Row314SignedDirectBuyer (Chart Child buyer)
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

def charts : List Chart := [Row314SignedDirectPage0.charts, Row314SignedDirectPage1.charts, Row314SignedDirectPage2.charts, Row314SignedDirectPage3.charts, Row314SignedDirectPage4.charts, Row314SignedDirectPage5.charts, Row314SignedDirectPage6.charts, Row314SignedDirectPage7.charts].flatten

theorem count : charts.length = 474 ∧ (charts.flatMap Chart.children).length = 720 := by decide +kernel

private theorem valid : charts.all Chart.verify = true := by
  simp [charts, Row314SignedDirectPage0.checked, Row314SignedDirectPage1.checked, Row314SignedDirectPage2.checked, Row314SignedDirectPage3.checked, Row314SignedDirectPage4.checked, Row314SignedDirectPage5.checked, Row314SignedDirectPage6.checked, Row314SignedDirectPage7.checked]

theorem certified (c : Chart) (listed : c ∈ charts) : c.verify = true :=
  List.all_eq_true.mp valid c listed

/-- All natural inputs of the 720 listed cofactor classes satisfy the original buyer comparison. -/
theorem original {c : Chart} (hc : c ∈ charts) (e : Child) (he : e ∈ c.children)
    (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    P (buyer (e.input n)) ↔ P (9*buyer (e.input n)-1) :=
  Row314SignedDirectBuyer.original (List.all_eq_true.mp valid c hc) e he n inv

#print axioms count
#print axioms original
end CollatzConjecture.Row314SignedDirectCatalogue
