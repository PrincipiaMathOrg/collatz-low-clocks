import Collatz.Community.Ledger.Row314PairedFrontier
import Collatz.Community.Ledger.Row314DetachedAudit
import Collatz.Community.Ledger.Row314SparseTransport
import Collatz.Community.Ledger.Row314Ray40Prior
import Collatz.Community.Ledger.RaySiblingClass10033

namespace CollatzConjecture.Row314FilteredPairs
open Row314SparseTransport (Old Transfer)
open OneFamilyChainEndToEnd (V label_iterate)
open OneFamilyRetainedSource (ForwardPaid)
open Row314SparseIntersection (on_sparse Block)
open Row314CriticalTransfer (Active Inv)
open Row314CommonRank (parent Below)
open Row314CriticalOriginal (old)
open Row314ResidualBuyerRank (rank)
open Row314RequestedPromotion (weight)
open Row314RequestedHead (Here)
open Row314PairedFrontier (Kept keep)
open Row314Ray40Price (buyer)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxHeartbeats 35000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 8192

variable {h j c m t : ℕ}

theorem guards (a : Active V c) : Old c ∧ ¬ForwardPaid c ∧ ∀ d, ¬Transfer c d := by
  obtain ⟨s,v⟩ := on_sparse a
  obtain ⟨valid,P,inv,low,bad⟩ := a
  have no (hit : SparseReversePaid.Paid c) : False := bad (hit P inv low)
  refine ⟨⟨valid.1,s,fun pair => no (SparseReversePaid.paid s pair),
    fun mix => no (SparseReverseClock.mixed_paid s mix),?_,?_,?_,?_⟩,?_,
    fun _ e => no e.paid⟩
  · rintro ⟨k,rfl,w,l,r⟩
    exact no (SparseGate881Paid.paid_at w l r)
  · rintro ⟨l,q,w,x,rfl,e,hit,z⟩
    exact no (SparseMixedPurchase.paid e hit z)
  · rintro ⟨k,p,q,w,x,rfl,e,hit,z⟩
    exact no (SparseBalancedPurchase.paid e hit z)
  · rintro ⟨k,d,q,z,w,x,rfl,e,hit,phase⟩
    exact no (SparseLinearPurchase.paid e hit phase)
  rintro ⟨i,k,l,kl,r,kr⟩
  have u := TriplingOneFamilySparseRequests.interval
    OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv low l (kl.trans_eq v.symm)
  have w := TriplingOneFamilySparseRequests.interval
    OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv low r (kr.trans_eq v.symm)
  exact bad (((label_iterate inv i c).trans u).trans
    ((label_iterate inv k (9*c-1)).trans w).symm)

theorem sibling (a : Active old (buyer t)) : t%8192≠1841 := by
  intro cls
  have eq : buyer t=RaySiblingClass10033.family (t/8192) := by
    unfold buyer RaySiblingClass10033.family
    omega
  rw [eq] at a
  obtain ⟨_,P,inv,low,bad⟩ := a
  exact bad (RaySiblingClass10033.family_support _ P inv low)

structure Filtered (h j c m : ℕ) : Prop where
  kept : Kept h j c m
  detached : ¬Row314DetachedData.Family (parent j)
  paper : Old c
  forward : ¬ForwardPaid c
  transfer : ∀ d, ¬Transfer c d
  ray : ∀ t, parent h=buyer t → t%8192≠1841 ∧ 1917*m<buyer t ∧ c<103*buyer t

theorem need (p : Kept h j c m) (x : Here h j c m) : Filtered h j c m := by
  obtain ⟨o,f,e⟩ := guards x.last.flip.active
  refine ⟨p,Row314DetachedAudit.outside p.1.revised.2.1,o,f,e,?_⟩
  intro u eq
  change Block old (parent h) weight (parent j) c m at x
  rw [eq] at x
  obtain ⟨l,r,_⟩ := Row314Ray40Prior.limit x
  exact ⟨sibling x.old.active,l,r⟩

def Original (P : ℕ → Prop) : Prop :=
  ∀ h, (∃ j c m, Filtered h j c m) → Below rank P (parent h) → Q P (parent h)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Original ReachesOne := by
  refine Row314PairedFrontier.original_iff.trans ⟨?_,?_⟩
  · rintro all h ⟨j,c,m,p⟩
    exact all h ⟨j,c,m,p.kept⟩
  intro solve h _ low
  by_contra no
  have a : Active old (parent h) := (Row314CriticalHead.active_iff _).mpr
    ⟨⟨by unfold parent; omega,by unfold parent; omega⟩,ReachesOne,invariant,low,no⟩
  obtain ⟨j,c,m,p,x⟩ := Row314RequestedHead.from_old a
  exact no (solve h ⟨j,c,m,need (keep p x) x⟩ low)

theorem escape_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    (∀ h j c m, Filtered h j c m → Here h j c m →
      ∃ z, 0<z ∧ z < m ∧ Row314RequestedHead.Colour h j c m z) := by
  refine Row314PairedFrontier.escape_iff.trans ⟨?_,?_⟩
  · exact fun all h j c m f => all h j c m f.kept
  exact fun all h j c m p x => all h j c m (need p x) x

#print axioms guards
#print axioms sibling
#print axioms need
#print axioms open_steps_iff
#print axioms escape_iff
end CollatzConjecture.Row314FilteredPairs
