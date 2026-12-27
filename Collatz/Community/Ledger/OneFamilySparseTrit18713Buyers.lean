import Collatz.Community.Ledger.OneFamilySparseTrit18713Page000
import Collatz.Community.Ledger.OneFamilySparseTrit18713Page001
import Collatz.Community.Ledger.OneFamilySparseTrit18713Page002
import Collatz.Community.Ledger.OneFamilySparseTrit18713Page003
import Collatz.Community.Ledger.OneFamilySparseTrit18713Page004
namespace CollatzConjecture.OneFamilySparseTrit18713Buyers
open OneFamilySparseVariableClockBuyers
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def pages : List (List Chart) := [OneFamilySparseTrit18713Page000.entries, OneFamilySparseTrit18713Page001.entries, OneFamilySparseTrit18713Page002.entries, OneFamilySparseTrit18713Page003.entries, OneFamilySparseTrit18713Page004.entries]
theorem checked : pages.all (fun p => p.all good) = true := by
  unfold pages
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, OneFamilySparseTrit18713Page000.verified, OneFamilySparseTrit18713Page001.verified, OneFamilySparseTrit18713Page002.verified, OneFamilySparseTrit18713Page003.verified, OneFamilySparseTrit18713Page004.verified]
theorem selected_original (b : ℕ) (hit : ∃ c ∈ pages.flatten, HeightOneSparseJacobiOriginal.Accepts b c.base (period c))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P b) :
    TriplingOneFamilySparseRequests.Q P b := by
  obtain ⟨c,cm,h⟩ := hit
  obtain ⟨p,pm,mem⟩ := List.mem_flatten.mp cm
  exact OneFamilySparseVariableClockBuyers.selected_original c (List.all_eq_true.mp (List.all_eq_true.mp checked p pm) c mem) b h inv below
#print axioms checked
#print axioms selected_original
end CollatzConjecture.OneFamilySparseTrit18713Buyers
