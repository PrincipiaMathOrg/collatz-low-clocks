import Collatz.Community.Ledger.OneFamilySparseMaximalSubrows
import Collatz.Community.Ledger.OriginalSparseFirstFailure
namespace CollatzConjecture.OneFamilySparseMaximalSubrowsClient
open OneFamilySparseMaximalSubrows
open OneFamilyChainEndToEnd (V)
open HeightOneSparseJacobiOriginal (Accepts)
open TriplingOneFamilySparseRequests (Q)

theorem first_physical_reading : Accepts 4558259142214789905802 14774265540001162 15407021574586368 := by
  apply (reading _ .first).mpr
  exact ⟨295855,by decide +kernel⟩

theorem second_physical_reading : Accepts 295185704655714029682058 51556675573005706 554652776685109248 := by
  apply (reading _ .second).mpr
  exact ⟨532199,by decide +kernel⟩

theorem funded_physical {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P 4558259142214789905802) :
    (P 4558259142214789905802 ↔ P 1) ∧ (P (9*4558259142214789905802-1) ↔ P 1) :=
  pay inv ⟨.first,first_physical_reading⟩ below

theorem cheaper_root_separates (r : Row) (t : ℕ) (bad : ¬ReachesOne (source r t))
    (prior : ∀ y, 0<y → y<source r t → ReachesOne y) :
    Q ReachesOne (buyer r t) ∧ ¬Q ReachesOne (288*source r t+298) := by
  obtain ⟨l,u,x,y⟩ := exact_separator OneFamilyChainEndToEnd.reachesOne_shortcut_invariant r t bad prior
  exact ⟨⟨fun _ => u,fun _ => l⟩,fun h => x (h.mpr y)⟩

#print axioms first_physical_reading
#print axioms second_physical_reading
#print axioms funded_physical
#print axioms cheaper_root_separates
end CollatzConjecture.OneFamilySparseMaximalSubrowsClient
