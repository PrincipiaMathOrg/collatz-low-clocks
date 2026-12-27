import Collatz.Ledger.ATGExcursionData

/-!
# The three first-excursion bounds at threshold 23

The arithmetic, grid semantics and tails are all discharged. The final
cost comparison still requires a local inequality for the caller's labels.
A zero-child excursion need not have zero terminal cost.
-/

namespace CollatzConjecture.ATGExcursionCertificate
noncomputable section

open Finset ATGExcursionTree ATGExcursionEdges ATGExcursionTail ATGExcursionRows
open ATGExcursionData ATGExcursionGrid ATGExcursionAt23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
set_option exponentiation.threshold 20000 in
theorem numerical : together cut code = joint := by decide +kernel

theorem finite (i : Kind) : FiniteBound i :=
  certify cut_ok graph_ok roots_ok numerical i

theorem bounds (i : Kind) (n : ℕ) :
    (∑ t ∈ range n, children i 23 1 t) < unweighted i ∧
    (∑ t ∈ range n, children i 23 beta t) < 99/100 :=
  ⟨mean i (finite i) n, child_moment i (finite i) n⟩

theorem three_mass (bound d : ℕ) (i : Kind) :
    (three bound).total (weight beta (fun _ => 1)) d i 0 ≤ 100 :=
  ATGExcursionAt23.three_mass finite bound d i

variable {ι : Type} (tag : ι → Kind) (n : ι → ℕ) (dest : ∀ i, Child (tag i) (n i) → ι)

theorem contraction (i : ι) :
    (tree tag n dest).moment beta (fun _ => 1) i < 99/100 :=
  lt_of_le_of_lt (actual_moment tag n dest i) (bounds (tag i) (n i)).2

theorem mass (d : ℕ) (i : ι) :
    (tree tag n dest).total (weight beta (fun _ => 1)) d i 0 ≤ 100 :=
  ATGExcursionAt23.mass tag n dest finite d i

theorem last_events (H d : ℕ) (i : ι) :
    (tree tag n dest).total ((last tag n).overflow H) d i 0 ≤ 24100 * beta⁻¹^H :=
  ATGExcursionAt23.last_events tag n dest finite H d i

theorem residual (x paid : Cost ι) (H : ℕ)
    (halt : ∀ i s, H < s → x i s = 0)
    (step : ∀ i s, x i s ≤ (paid i s + (last tag n).overflow H i s) +
      (tree tag n dest).act x i s) (i : ι) :
    x i 0 ≤ (tree tag n dest).total paid (H+1) i 0 + 24100 * beta⁻¹^H :=
  ATGExcursionAt23.residual tag n dest finite x paid H halt step i

end
end CollatzConjecture.ATGExcursionCertificate

#print axioms CollatzConjecture.ATGExcursionCertificate.numerical
#print axioms CollatzConjecture.ATGExcursionCertificate.finite
#print axioms CollatzConjecture.ATGExcursionCertificate.bounds
#print axioms CollatzConjecture.ATGExcursionCertificate.three_mass
#print axioms CollatzConjecture.ATGExcursionCertificate.contraction
#print axioms CollatzConjecture.ATGExcursionCertificate.mass
#print axioms CollatzConjecture.ATGExcursionCertificate.last_events
#print axioms CollatzConjecture.ATGExcursionCertificate.residual
