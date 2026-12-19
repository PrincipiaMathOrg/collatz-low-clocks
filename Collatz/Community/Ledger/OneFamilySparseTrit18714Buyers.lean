import Collatz.Community.Ledger.OneFamilySparseTrit18714Page000
import Collatz.Community.Ledger.OneFamilySparseTrit18714Page001
import Collatz.Community.Ledger.OneFamilySparseTrit18714Page002
import Collatz.Community.Ledger.OneFamilySparseTrit18714Page003
import Collatz.Community.Ledger.OneFamilySparseTrit18714Page004
import Collatz.Community.Ledger.OneFamilySparseTrit18714Page005
import Collatz.Community.Ledger.OneFamilySparseTrit18714Page006
import Collatz.Community.Ledger.OneFamilySparseTrit18714Page007
import Collatz.Community.Ledger.OneFamilySparseTrit18714Page008
import Collatz.Community.Ledger.OneFamilySparseTrit18714Page009
namespace CollatzConjecture.OneFamilySparseTrit18714Buyers
open OneFamilySparseVariableClockBuyers
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def pages : List (List Chart) := [OneFamilySparseTrit18714Page000.entries, OneFamilySparseTrit18714Page001.entries, OneFamilySparseTrit18714Page002.entries, OneFamilySparseTrit18714Page003.entries, OneFamilySparseTrit18714Page004.entries, OneFamilySparseTrit18714Page005.entries, OneFamilySparseTrit18714Page006.entries, OneFamilySparseTrit18714Page007.entries, OneFamilySparseTrit18714Page008.entries, OneFamilySparseTrit18714Page009.entries]
theorem checked : pages.all (fun p => p.all good) = true := by
  unfold pages
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, OneFamilySparseTrit18714Page000.verified, OneFamilySparseTrit18714Page001.verified, OneFamilySparseTrit18714Page002.verified, OneFamilySparseTrit18714Page003.verified, OneFamilySparseTrit18714Page004.verified, OneFamilySparseTrit18714Page005.verified, OneFamilySparseTrit18714Page006.verified, OneFamilySparseTrit18714Page007.verified, OneFamilySparseTrit18714Page008.verified, OneFamilySparseTrit18714Page009.verified]
theorem selected_original (b : ℕ) (hit : ∃ c ∈ pages.flatten, HeightOneSparseJacobiOriginal.Accepts b c.base (period c))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P b) :
    TriplingOneFamilySparseRequests.Q P b := by
  obtain ⟨c,cm,h⟩ := hit
  obtain ⟨p,pm,mem⟩ := List.mem_flatten.mp cm
  exact OneFamilySparseVariableClockBuyers.selected_original c (List.all_eq_true.mp (List.all_eq_true.mp checked p pm) c mem) b h inv below
#print axioms checked
#print axioms selected_original
end CollatzConjecture.OneFamilySparseTrit18714Buyers
