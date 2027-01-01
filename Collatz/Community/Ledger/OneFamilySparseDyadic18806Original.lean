import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page000
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page001
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page002
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page003
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page004
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page005
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page006
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page007
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page008
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page009
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page010
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page011
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page012
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page013
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page014
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page015
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page016
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page017
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page018
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page019
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page020
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page021
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page022
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page023
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page024
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page025
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page026
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page027
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page028
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page029
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page030
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page031
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Page032
namespace CollatzConjecture.OneFamilySparseDyadic18806Original
open OneFamilySparseVariableClockBuyers
def pages : List (List Chart) := [
  OneFamilySparseDyadic18806Page000.entries,
  OneFamilySparseDyadic18806Page001.entries,
  OneFamilySparseDyadic18806Page002.entries,
  OneFamilySparseDyadic18806Page003.entries,
  OneFamilySparseDyadic18806Page004.entries,
  OneFamilySparseDyadic18806Page005.entries,
  OneFamilySparseDyadic18806Page006.entries,
  OneFamilySparseDyadic18806Page007.entries,
  OneFamilySparseDyadic18806Page008.entries,
  OneFamilySparseDyadic18806Page009.entries,
  OneFamilySparseDyadic18806Page010.entries,
  OneFamilySparseDyadic18806Page011.entries,
  OneFamilySparseDyadic18806Page012.entries,
  OneFamilySparseDyadic18806Page013.entries,
  OneFamilySparseDyadic18806Page014.entries,
  OneFamilySparseDyadic18806Page015.entries,
  OneFamilySparseDyadic18806Page016.entries,
  OneFamilySparseDyadic18806Page017.entries,
  OneFamilySparseDyadic18806Page018.entries,
  OneFamilySparseDyadic18806Page019.entries,
  OneFamilySparseDyadic18806Page020.entries,
  OneFamilySparseDyadic18806Page021.entries,
  OneFamilySparseDyadic18806Page022.entries,
  OneFamilySparseDyadic18806Page023.entries,
  OneFamilySparseDyadic18806Page024.entries,
  OneFamilySparseDyadic18806Page025.entries,
  OneFamilySparseDyadic18806Page026.entries,
  OneFamilySparseDyadic18806Page027.entries,
  OneFamilySparseDyadic18806Page028.entries,
  OneFamilySparseDyadic18806Page029.entries,
  OneFamilySparseDyadic18806Page030.entries,
  OneFamilySparseDyadic18806Page031.entries,
  OneFamilySparseDyadic18806Page032.entries]
theorem checked : pages.all (fun p => p.all good) = true := by
  unfold pages
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.true_and,
    OneFamilySparseDyadic18806Page000.verified,
    OneFamilySparseDyadic18806Page001.verified,
    OneFamilySparseDyadic18806Page002.verified,
    OneFamilySparseDyadic18806Page003.verified,
    OneFamilySparseDyadic18806Page004.verified,
    OneFamilySparseDyadic18806Page005.verified,
    OneFamilySparseDyadic18806Page006.verified,
    OneFamilySparseDyadic18806Page007.verified,
    OneFamilySparseDyadic18806Page008.verified,
    OneFamilySparseDyadic18806Page009.verified,
    OneFamilySparseDyadic18806Page010.verified,
    OneFamilySparseDyadic18806Page011.verified,
    OneFamilySparseDyadic18806Page012.verified,
    OneFamilySparseDyadic18806Page013.verified,
    OneFamilySparseDyadic18806Page014.verified,
    OneFamilySparseDyadic18806Page015.verified,
    OneFamilySparseDyadic18806Page016.verified,
    OneFamilySparseDyadic18806Page017.verified,
    OneFamilySparseDyadic18806Page018.verified,
    OneFamilySparseDyadic18806Page019.verified,
    OneFamilySparseDyadic18806Page020.verified,
    OneFamilySparseDyadic18806Page021.verified,
    OneFamilySparseDyadic18806Page022.verified,
    OneFamilySparseDyadic18806Page023.verified,
    OneFamilySparseDyadic18806Page024.verified,
    OneFamilySparseDyadic18806Page025.verified,
    OneFamilySparseDyadic18806Page026.verified,
    OneFamilySparseDyadic18806Page027.verified,
    OneFamilySparseDyadic18806Page028.verified,
    OneFamilySparseDyadic18806Page029.verified,
    OneFamilySparseDyadic18806Page030.verified,
    OneFamilySparseDyadic18806Page031.verified,
    OneFamilySparseDyadic18806Page032.verified]
theorem selected_original (b : ℕ)
    (hit : ∃ c ∈ pages.flatten, HeightOneSparseJacobiOriginal.Accepts b c.base (period c))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P b) : TriplingOneFamilySparseRequests.Q P b := by
  obtain ⟨c,m,h⟩ := hit
  obtain ⟨p,pm,cm⟩ := List.mem_flatten.mp m
  exact OneFamilySparseVariableClockBuyers.selected_original c (List.all_eq_true.mp (List.all_eq_true.mp checked p pm) c cm) b h inv below
#print axioms selected_original
end CollatzConjecture.OneFamilySparseDyadic18806Original
