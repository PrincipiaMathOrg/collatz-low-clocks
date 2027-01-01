import Collatz.Community.Ledger.OneFamilySparseJointSiblings
import Collatz.Community.Ledger.OriginalSparseFirstFailure

namespace CollatzConjecture.OneFamilySparseJointSiblingsClient
open OneFamilySparseJointSiblings
open OneFamilySparseMaximalSubrows (Row)
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (Q)
open HeightOneSparseJacobiOriginal (Accepts)

/-- The two guarded controls occur on genuine cheap Jacobi degrees. -/
theorem actual_readings :
    Accepts 6677137415353696138 559128018826 2028908190892032 ∧
    Accepts 432400934554268598154 20911358738314 24346898290704384 :=
  ⟨(reading .first _).mpr ⟨3291,by decide +kernel⟩,
   (reading .second _).mpr ⟨17760,by decide +kernel⟩⟩

theorem both_physical_comparisons {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Q P 6677137415353696138 ∧ Q P 432400934554268598154 :=
  ⟨pay inv ⟨.first,actual_readings.1⟩,pay inv ⟨.second,actual_readings.2⟩⟩

theorem root_if_earlier (r : Row) (n : ℕ)
    (prior : ∀ y, 0<y → y<OneFamilySparseMaximalSubrows.source r (highIndex r n) → ReachesOne y) :
    ReachesOne (OneFamilySparseMaximalSubrows.source r (highIndex r n)) :=
  source_if_earlier OneFamilyChainEndToEnd.reachesOne_shortcut_invariant r n prior

theorem first_four_anchors {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P 4558259142214789905802) :
    (P 4558259142214789905802 ↔ P 1) ∧ (P (9*4558259142214789905802-1) ↔ P 1) ∧
    (P 6677137415353696138 ↔ P 1) ∧ (P (9*6677137415353696138-1) ↔ P 1) :=
  both_buyers inv .first 4 below

theorem second_four_anchors {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P 295185704655714029682058) :
    (P 295185704655714029682058 ↔ P 1) ∧ (P (9*295185704655714029682058-1) ↔ P 1) ∧
    (P 432400934554268598154 ↔ P 1) ∧ (P (9*432400934554268598154-1) ↔ P 1) :=
  both_buyers inv .second 8 below

#print axioms actual_readings
#print axioms both_physical_comparisons
#print axioms root_if_earlier
#print axioms first_four_anchors
#print axioms second_four_anchors
end CollatzConjecture.OneFamilySparseJointSiblingsClient
