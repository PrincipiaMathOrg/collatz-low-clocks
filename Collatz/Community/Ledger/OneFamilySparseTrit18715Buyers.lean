import Collatz.Community.Ledger.OneFamilySparseTrit18715Page000
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page001
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page002
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page003
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page004
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page005
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page006
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page007
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page008
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page009
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page010
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page011
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page012
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page013
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page014
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page015
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page016
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page017
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page018
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page019
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page020
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page021
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page022
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page023
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page024
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page025
import Collatz.Community.Ledger.OneFamilySparseTrit18715Page026
namespace CollatzConjecture.OneFamilySparseTrit18715Buyers
open OneFamilySparseVariableClockBuyers
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def pages : List (List Chart) := [OneFamilySparseTrit18715Page000.entries, OneFamilySparseTrit18715Page001.entries, OneFamilySparseTrit18715Page002.entries, OneFamilySparseTrit18715Page003.entries, OneFamilySparseTrit18715Page004.entries, OneFamilySparseTrit18715Page005.entries, OneFamilySparseTrit18715Page006.entries, OneFamilySparseTrit18715Page007.entries, OneFamilySparseTrit18715Page008.entries, OneFamilySparseTrit18715Page009.entries, OneFamilySparseTrit18715Page010.entries, OneFamilySparseTrit18715Page011.entries, OneFamilySparseTrit18715Page012.entries, OneFamilySparseTrit18715Page013.entries, OneFamilySparseTrit18715Page014.entries, OneFamilySparseTrit18715Page015.entries, OneFamilySparseTrit18715Page016.entries, OneFamilySparseTrit18715Page017.entries, OneFamilySparseTrit18715Page018.entries, OneFamilySparseTrit18715Page019.entries, OneFamilySparseTrit18715Page020.entries, OneFamilySparseTrit18715Page021.entries, OneFamilySparseTrit18715Page022.entries, OneFamilySparseTrit18715Page023.entries, OneFamilySparseTrit18715Page024.entries, OneFamilySparseTrit18715Page025.entries, OneFamilySparseTrit18715Page026.entries]
theorem checked : pages.all (fun p => p.all good) = true := by
  unfold pages
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, OneFamilySparseTrit18715Page000.verified, OneFamilySparseTrit18715Page001.verified, OneFamilySparseTrit18715Page002.verified, OneFamilySparseTrit18715Page003.verified, OneFamilySparseTrit18715Page004.verified, OneFamilySparseTrit18715Page005.verified, OneFamilySparseTrit18715Page006.verified, OneFamilySparseTrit18715Page007.verified, OneFamilySparseTrit18715Page008.verified, OneFamilySparseTrit18715Page009.verified, OneFamilySparseTrit18715Page010.verified, OneFamilySparseTrit18715Page011.verified, OneFamilySparseTrit18715Page012.verified, OneFamilySparseTrit18715Page013.verified, OneFamilySparseTrit18715Page014.verified, OneFamilySparseTrit18715Page015.verified, OneFamilySparseTrit18715Page016.verified, OneFamilySparseTrit18715Page017.verified, OneFamilySparseTrit18715Page018.verified, OneFamilySparseTrit18715Page019.verified, OneFamilySparseTrit18715Page020.verified, OneFamilySparseTrit18715Page021.verified, OneFamilySparseTrit18715Page022.verified, OneFamilySparseTrit18715Page023.verified, OneFamilySparseTrit18715Page024.verified, OneFamilySparseTrit18715Page025.verified, OneFamilySparseTrit18715Page026.verified]
theorem selected_original (b : ℕ) (hit : ∃ c ∈ pages.flatten, HeightOneSparseJacobiOriginal.Accepts b c.base (period c))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P b) :
    TriplingOneFamilySparseRequests.Q P b := by
  obtain ⟨c,cm,h⟩ := hit
  obtain ⟨p,pm,mem⟩ := List.mem_flatten.mp cm
  exact OneFamilySparseVariableClockBuyers.selected_original c (List.all_eq_true.mp (List.all_eq_true.mp checked p pm) c mem) b h inv below
#print axioms checked
#print axioms selected_original
end CollatzConjecture.OneFamilySparseTrit18715Buyers
