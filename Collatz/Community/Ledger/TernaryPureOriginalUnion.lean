import Collatz.Community.Ledger.TernaryReversalResidual
import Collatz.Community.Ledger.PureOriginalClassPayments
namespace CollatzConjecture.TernaryPureOriginalUnion
open Finset MixedLateSquare PureOriginalClassLift TriplingNineStackedThree EvenCoverActualParent IndependentParentFrontier
open FundedParentGeometry (outer)
open TernaryReversal33Frontier (frontierOf)
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open PureOriginalGuard (covered)

def prior (b : ℕ) := frontierOf (fun x=>TernaryReversal33Price.covers x || covered x) b
def frontier (b : ℕ) := frontierOf (fun x=>TernaryReversal36Frontier.covers x || covered x) b

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontier b,Q P d) :=
  TernaryReversal36Frontier.extend inv covered (fun _ _ below hit=>PureOriginalClassPayments.pay_covered inv below hit)

theorem extend {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (g : ℕ→Bool)
    (extra : ∀ b,Bottom b → TriplingAgreementBelowWith W P b → g b=true → Q P b) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b →
      ∀ d∈frontierOf (fun x=>TernaryReversal36Frontier.covers x || (covered x || g x)) b,Q P d) := by
  apply TernaryReversal36Frontier.extend inv
  intro b bot below h
  rcases Bool.or_eq_true_iff.mp h with old|later
  · exact PureOriginalClassPayments.pay_covered inv below old
  exact extra b bot below later

theorem pure_empty (t q : ℕ) (hm : t<192) : frontier (originalClass t q)=∅ := by
  have hit:=(PureOriginalGuard.covered_iff (originalClass t q)).mpr ⟨t,q,hm,rfl⟩
  simp [frontier,frontierOf,hit]

theorem outer_off (t : ℕ) : covered (outer t)=false := by
  apply Bool.eq_false_iff.mpr;intro h
  have row:=PureOriginalGuard.row _ h
  obtain ⟨z,eq⟩:=FundedParentGeometry.address t
  rw [eq] at row;omega

theorem outer_menus (t : ℕ) :
    prior (outer t)=TernaryReversal33Frontier.frontier (outer t) ∧
    frontier (outer t)=TernaryReversal36Frontier.frontier (outer t) := by
  simp [prior,frontier,TernaryReversal33Frontier.frontier,TernaryReversal36Frontier.frontier,frontierOf,outer_off]

theorem strict (u : ℕ) : let b:=outer (TernaryReversal36Address.idx u)
    (∃ w∈prior b,b≤w ∧ w<2*b+1430 ∧ w%3456=2026) ∧ frontier b=∅ := by
  dsimp only
  rw [(outer_menus _).1,(outer_menus _).2]
  exact TernaryReversal36Frontier.strict u

theorem remaining (u : ℕ) : ∃ w∈frontier (outer (81*u)),
    outer (81*u)≤w ∧ w<2*outer (81*u)+1430 ∧ w%3456=2026 := by
  rw [(outer_menus _).2]
  exact TernaryReversalResidual.live u
#print axioms criterion
#print axioms pure_empty
#print axioms strict
#print axioms remaining
end CollatzConjecture.TernaryPureOriginalUnion
