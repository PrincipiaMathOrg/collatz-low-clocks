import Collatz.Community.Ledger.OneFamilySparseIssuedChartSelection
import Collatz.Community.Ledger.OneFamilySparse2828FirstOpposite

namespace CollatzConjecture.OneFamilySparseFirstOppositeSelection
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparse2828EarlierBuyer (buyer)
open OneFamilySparse2828UnitBuyer (issued)
open OneFamilySparse2828StopPayment (first)
open OneFamilySparseVariableClockBuyers (Chart good period)

theorem residual (t : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer t)) (bad : ¬ Q P (buyer t)) :
    ∃ (z : ℕ) (r : RequestRay) (j : ℕ),
      first (issued t) (Nat.size (issued t)) (issued t) = some z ∧
      r ∈ paperRequests ∧ source r j ≤ z ∧ (∀ f, drops (source r j) f (source r j) = false) ∧
      S (parent r j) ∧ V (buyer t) ≤ parent r j ∧ ¬ Q P (parent r j) ∧
      (∀ c : Chart, good c = true →
        ¬ HeightOneSparseJacobiOriginal.Accepts (parent r j) c.base (period c)) := by
  obtain ⟨z,m,r,j,drop,le,_,_,small,keep,mem,eqn,live,cost,opposed,_⟩ :=
    OneFamilySparse2828FirstOpposite.necessary t inv below bad
  subst m
  refine ⟨z,r,j,drop,mem,le,keep,live,cost,opposed,?_⟩
  intro c ok hit
  exact opposed (OneFamilySparseIssuedChartSelection.issued r mem j c ok hit inv small)

theorem original (t : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer t))
    (cover : ∀ (z : ℕ) (r : RequestRay) (j : ℕ),
      first (issued t) (Nat.size (issued t)) (issued t) = some z →
      r ∈ paperRequests → source r j ≤ z → (∀ f, drops (source r j) f (source r j) = false) →
      S (parent r j) → V (buyer t) ≤ parent r j →
      ∃ c : Chart, good c = true ∧ HeightOneSparseJacobiOriginal.Accepts (parent r j) c.base (period c)) :
    Q P (buyer t) := by
  classical
  by_contra bad
  obtain ⟨z,r,j,drop,mem,le,keep,live,cost,_,miss⟩ := residual t inv below bad
  obtain ⟨c,ok,hit⟩ := cover z r j drop mem le keep live cost
  exact miss c ok hit

#print axioms residual
#print axioms original
end CollatzConjecture.OneFamilySparseFirstOppositeSelection
