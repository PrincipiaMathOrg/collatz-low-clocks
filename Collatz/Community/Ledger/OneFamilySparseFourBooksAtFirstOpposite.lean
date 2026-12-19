import Collatz.Community.Ledger.OneFamilySparseFirstOppositeSelection
import Collatz.Community.Ledger.OneFamilySparseDyadic18713Original
import Collatz.Community.Ledger.OneFamilySparseDyadic18714Original
import Collatz.Community.Ledger.OneFamilySparseDyadic18715Original
import Collatz.Community.Ledger.OneFamilySparseDyadic18806Original

namespace CollatzConjecture.OneFamilySparseFourBooksAtFirstOpposite
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparse2828EarlierBuyer (buyer)
open OneFamilySparse2828UnitBuyer (issued)
open OneFamilySparse2828StopPayment (first)
open OneFamilySparseVariableClockBuyers (Chart good period)

def books : List (List (List Chart)) :=
  [OneFamilySparseDyadic18713Original.pages,
   OneFamilySparseDyadic18714Original.pages,
   OneFamilySparseDyadic18715Original.pages,
   OneFamilySparseDyadic18806Original.pages]

def Selected (b : ℕ) : Prop :=
  ∃ pages ∈ books, ∃ page ∈ pages, ∃ c ∈ page,
    HeightOneSparseJacobiOriginal.Accepts b c.base (period c)

private theorem validated (pages : List (List Chart)) (mem : pages ∈ books) :
    pages.all (fun l => l.all good) = true := by
  simp only [books, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with h | h | h | h
  · rw [h]; exact OneFamilySparseDyadic18713Original.checked
  · rw [h]; exact OneFamilySparseDyadic18714Original.checked
  · rw [h]; exact OneFamilySparseDyadic18715Original.checked
  · rw [h]; exact OneFamilySparseDyadic18806Original.checked

theorem issued_original (r : RequestRay) (mem : r ∈ paperRequests) (j : ℕ)
    (hit : Selected (parent r j)) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (smaller : ∀ y, 0 < y → y < source r j → (P y ↔ P 1)) : Q P (parent r j) := by
  obtain ⟨pages,bm,page,pm,c,cm,h⟩ := hit
  have ok := List.all_eq_true.mp (List.all_eq_true.mp (validated pages bm) page pm) c cm
  exact OneFamilySparseIssuedChartSelection.issued r mem j c ok h inv smaller

theorem remaining (t : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer t)) (bad : ¬ Q P (buyer t)) :
    ∃ (z : ℕ) (r : RequestRay) (j : ℕ),
      first (issued t) (Nat.size (issued t)) (issued t) = some z ∧
      r ∈ paperRequests ∧ source r j ≤ z ∧ (∀ f, drops (source r j) f (source r j) = false) ∧
      S (parent r j) ∧ V (buyer t) ≤ parent r j ∧ ¬ Selected (parent r j) := by
  obtain ⟨z,r,j,drop,mem,le,keep,live,cost,_,miss⟩ :=
    OneFamilySparseFirstOppositeSelection.residual t inv below bad
  refine ⟨z,r,j,drop,mem,le,keep,live,cost,?_⟩
  rintro ⟨pages,bm,page,pm,c,cm,h⟩
  exact miss c (List.all_eq_true.mp (List.all_eq_true.mp (validated pages bm) page pm) c cm) h

#print axioms issued_original
#print axioms remaining
end CollatzConjecture.OneFamilySparseFourBooksAtFirstOpposite
