import Collatz.Community.Ledger.Row314SelectedReceiverData
import Collatz.Community.Ledger.Row314BoardTernaryGraphClosed

namespace CollatzConjecture.Row314SelectedReceiverTest
open Row314CompFiveGraph (book)
open Row314CompFiveData (header)
open Row314SelectedReceiverData (bad target)

def sample (i : ℕ) : Bool := match book.get i with
  | none => true
  | some n => Row314ReceiverModularTree.node header target bad i n

def Good (a n : ℕ) := ∀ i, a ≤ i → i < a+n → sample i=true

theorem page {a n : ℕ} (ok : (List.range n).all (fun k => sample (a+k))=true) : Good a n := by
  intro i l h
  have e := List.all_eq_true.mp ok (i-a) (List.mem_range.mpr (by omega))
  simpa only [show a+(i-a)=i by omega] using e

theorem join {a n m : ℕ} (one : Good a n) (two : Good (a+n) m) : Good a (n+m) := by
  intro i lo hi
  by_cases h : i < a+n
  · exact one i lo h
  · exact two i (by omega) (by omega)

theorem excluded (ok : Good 0 4865) {i u c : ℕ} (path : Row314CompFiveGraph.Used i u c)
    (safe : Row314GraphModularAvoid.Safe bad i u) : ¬Row314ReceiverModularTree.Reads target c := by
  apply Row314ReceiverModularTree.excluded _ path safe
  intro j n hit
  by_cases small : j < 4865
  · have e := ok j (Nat.zero_le _) small
    simpa only [sample,hit] using e
  · have e := Row314BoardTernaryGraphClosed.after_end (j-4865)
    rw [show j-4865+4865=j by omega,hit] at e
    contradiction

#print axioms excluded
end CollatzConjecture.Row314SelectedReceiverTest
