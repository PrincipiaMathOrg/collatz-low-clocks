import Collatz.Community.Ledger.TernaryReversal33Strict
import Collatz.Community.Ledger.TernaryReversal36Address
namespace CollatzConjecture.TernaryReversal36Frontier
open Finset TriplingNineStackedThree EvenCoverActualParent IndependentParentFrontier
open FundedParentGeometry (outer)
open TernaryReversal36Address (idx)
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
def covers (b : ℕ) := TernaryReversal33Price.covers b || TernaryReversal36Rescue.covers b
def frontier := TernaryReversal33Frontier.frontierOf covers
theorem pay {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (b : ℕ) (bot : Bottom b)
    (below : TriplingAgreementBelowWith W P b) (h : covers b=true) : Q P b := by
  rcases Bool.or_eq_true_iff.mp h with prior|rescue
  · exact TernaryReversal33Price.pay inv b bot below prior
  exact TernaryReversal36Rescue.pay inv b bot below rescue

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontier b,Q P d) :=
  TernaryReversal33Frontier.criterionOf inv covers (fun b bot below h=>pay inv b bot below h)

theorem extend {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (f : ℕ→Bool)
    (extra : ∀ b,Bottom b → TriplingAgreementBelowWith W P b → f b=true → Q P b) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b →
      ∀ d∈TernaryReversal33Frontier.frontierOf (fun x=>covers x || f x) b,Q P d) := by
  apply TernaryReversal33Frontier.criterionOf inv
  intro b bot below h
  rcases Bool.or_eq_true_iff.mp h with prior|later
  · exact pay inv b bot below prior
  exact extra b bot below later

theorem previous_on_hole (u : ℕ) :
    TernaryReversal33Frontier.frontier (outer (1+9*u))=FundedFullFrontier.frontier (outer (1+9*u)) := by
  simp [TernaryReversal33Frontier.frontier,TernaryReversal36Rescue.prior_misses (TernaryReversal36Address.whole_hole u)]

theorem strict (u : ℕ) :
    (∃ w∈TernaryReversal33Frontier.frontier (outer (idx u)),outer (idx u)≤w ∧ w<2*outer (idx u)+1430 ∧
      w%3456=2026) ∧ frontier (outer (idx u))=∅ := by
  let t:=idx u
  have rescue:=TernaryReversal36Address.hits u
  have no:=TernaryReversal36Rescue.prior_misses (TernaryReversal36Rescue.phase rescue)
  have old : TernaryReversal33Frontier.frontier (outer t)=FundedFullFrontier.frontier (outer t) := by
    simp only [TernaryReversal33Frontier.frontier,no,Bool.false_eq_true,ite_false,t]
  obtain ⟨bot,fee,_⟩:=FundedParentCosts.costs t
  constructor
  · change ∃ w∈TernaryReversal33Frontier.frontier (outer t),_
    rw [old]
    exact FundedPopulationResidual.surviving_gate (TernaryReversal33Strict.growth t).1 bot fee
      (FundedFullFrontier.previous_false t) (fun j h=>(FundedParentGeometry.inside t j h).2.1)
  simp [frontier,TernaryReversal33Frontier.frontierOf,covers,rescue]

theorem cofinal (N : ℕ) : ∃ b,N<b ∧ (TernaryReversal33Frontier.frontier b).Nonempty ∧ frontier b=∅ := by
  have large:=(TernaryReversal33Strict.growth (idx N)).2
  have gt : N<outer (idx N) := by unfold idx at large ⊢;omega
  obtain ⟨⟨w,keep,_⟩,empty⟩:=strict N
  exact ⟨outer (idx N),gt,⟨w,keep⟩,empty⟩
#print axioms extend
#print axioms criterion
#print axioms strict
#print axioms cofinal
end CollatzConjecture.TernaryReversal36Frontier
