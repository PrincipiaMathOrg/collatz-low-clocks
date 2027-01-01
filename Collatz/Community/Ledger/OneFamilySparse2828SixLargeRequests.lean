import Collatz.Community.Ledger.OneFamilySparse2828FirstOpposite
import Collatz.Community.Ledger.OneFamilySparseTenBandCatalogue

namespace CollatzConjecture.OneFamilySparse2828SixLargeRequests
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparseTenBand (catalogue exceptional cheap_or_six)
open OneFamilySparse2828EarlierBuyer (buyer)
open OneFamilySparse2828UnitBuyer (issued)
open OneFamilySparse2828StopPayment (first)

/-- A first drop on this price tier routes an unpaid original buyer to one of six
actual paper requests, with all smaller positive labels already determined. -/
theorem original (t : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer t))
    (band : ∀ z, first (issued t) (Nat.size (issued t)) (issued t) = some z →
      8388608*z < 81*buyer t)
    (settled : ∀ r ∈ exceptional, ∀ j,
      (∀ y, 0 < y → y < source r j → (P y ↔ P 1)) →
      S (parent r j) → V (buyer t) ≤ parent r j → Q P (parent r j)) :
    Q P (buyer t) := by
  classical
  by_contra bad
  obtain ⟨z,m,r,j,firstHit,mz,_,_,earlier,_,mem,coord,live,cost,opposed,_⟩ :=
    OneFamilySparse2828FirstOpposite.necessary t inv below bad
  have floor : buyer t ≤ V (buyer t) := by unfold V rank; split <;> omega
  have low := band z firstHit
  rcases cheap_or_six r (List.all_eq_true.mp catalogue r mem) j with small | selected
  · rw [coord] at small
    omega
  · rw [← coord] at earlier
    exact opposed (settled r selected j earlier live cost)

#print axioms original
end CollatzConjecture.OneFamilySparse2828SixLargeRequests
