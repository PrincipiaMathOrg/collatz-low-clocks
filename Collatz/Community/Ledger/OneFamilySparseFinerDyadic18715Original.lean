import Collatz.Community.Ledger.OneFamilySparseFinerDyadic18715Page000
import Collatz.Community.Ledger.OneFamilySparseFinerDyadic18715Page001
import Collatz.Community.Ledger.OneFamilySparseFinerDyadic18715Page002
namespace CollatzConjecture.OneFamilySparseFinerDyadic18715Original
open OneFamilySparseVariableClockBuyers
def pages : List (List Chart) := [
  OneFamilySparseFinerDyadic18715Page000.entries,
  OneFamilySparseFinerDyadic18715Page001.entries,
  OneFamilySparseFinerDyadic18715Page002.entries]
theorem checked : pages.all (fun p => p.all good) = true := by
  unfold pages
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.true_and,
    OneFamilySparseFinerDyadic18715Page000.verified,
    OneFamilySparseFinerDyadic18715Page001.verified,
    OneFamilySparseFinerDyadic18715Page002.verified]
theorem selected_original (b : ℕ)
    (hit : ∃ c ∈ pages.flatten, HeightOneSparseJacobiOriginal.Accepts b c.base (period c))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P b) : TriplingOneFamilySparseRequests.Q P b := by
  obtain ⟨c,m,h⟩ := hit
  obtain ⟨p,pm,cm⟩ := List.mem_flatten.mp m
  exact OneFamilySparseVariableClockBuyers.selected_original c (List.all_eq_true.mp (List.all_eq_true.mp checked p pm) c cm) b h inv below
#print axioms selected_original
end CollatzConjecture.OneFamilySparseFinerDyadic18715Original
