import Collatz.Ledger.Row314ThreadHead
import Collatz.Ledger.Row314RequestMatch
import Collatz.Ledger.Row314Ray40Contacts

namespace CollatzConjecture.Row314RequestedHead

open Row314ThreadHead (Reduced)
open Row314CommonRank (parent Below)
open Row314CriticalOriginal (old)
open Row314ResidualBuyerRank (rank)
open Row314CriticalTransfer (Active Inv)
open Row314RequestedPromotion (weight)
open Row314SixthAudit (Source)
open Row314RequestMatch (Candidate Label)
open Row314SparseIntersection (Block)
open Row314SparseForward (Pivot Four)
open Row314Ray40Price (buyer)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 50000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 8192

def Contact (b c m : ℕ) : Prop :=
  ∀ t, b=buyer t → 673*m<b ∧ c<292*b

structure Pair (h j c m : ℕ) : Prop where
  original : Reduced h
  revised : Source j
  necessary : Candidate (parent h) (parent j) c m
  contacts : Contact (parent h) c m

abbrev Here (h j c m : ℕ) := Block old (parent h) weight (parent j) c m
abbrev Colour (h j c m : ℕ) := Label (parent h) (parent j) c m

variable {h j c m : ℕ}

theorem paired (x : Here h j c m) : Pair h j c m := by
  obtain ⟨i,ei,head⟩ := Row314CriticalHead.guards x.old.active
  obtain ⟨k,ek,source⟩ := Row314RequestMatch.partner x.old.flip.active
  have ih : i=h := by unfold parent at ei; omega
  have kj : k=j := by unfold parent at ek; omega
  subst i
  subst k
  refine ⟨Row314ThreadHead.keep head x.old.active,source,Row314RequestMatch.candidate x,?_⟩
  intro t eq
  have z : Block old (buyer t) weight (parent j) c m := eq ▸ x
  have hit := Row314Ray40Contacts.bound z
  rw [eq]
  exact ⟨hit.1,hit.2.1⟩

theorem from_old (a : Active old (parent h)) :
    ∃ j c m, Pair h j c m ∧ Here h j c m := by
  obtain ⟨j,c,m,u,_,_,x,_⟩ := Row314RequestMatch.obstruction a
  exact ⟨j,c,m,paired x,x⟩

theorem from_new (a : Active weight (parent j)) :
    ∃ h c m, Pair h j c m ∧ Here h j c m := by
  obtain ⟨b,pair,_⟩ := Row314RequestedExchange.unique_original a
  obtain ⟨h,rfl,_⟩ := Row314CriticalHead.guards pair.active
  obtain ⟨c,m,x⟩ := Row314SparseIntersection.exists_block pair
  exact ⟨h,c,m,paired x,x⟩

def Original (P : ℕ → Prop) : Prop :=
  ∀ h, (∃ j c m, Pair h j c m) → Below rank P (parent h) → Q P (parent h)

def Revised (P : ℕ → Prop) : Prop :=
  ∀ j, (∃ h c m, Pair h j c m) → Below weight P (parent j) → Q P (parent j)

theorem original_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Original ReachesOne := by
  refine Row314ThreadHead.open_steps_iff.trans ⟨?_,?_⟩
  · rintro all h ⟨j,c,m,p⟩
    exact all h p.original
  intro solve h _ low
  by_contra no
  have a : Active old (parent h) := (Row314CriticalHead.active_iff _).mpr
    ⟨⟨by unfold parent; omega,by unfold parent; omega⟩,ReachesOne,invariant,low,no⟩
  obtain ⟨j,c,m,p,_⟩ := from_old a
  exact no (solve h ⟨j,c,m,p⟩ low)

/-- All the older exclusions are retained at the paired original
caller. Induction in this statement uses only the requested rank. -/
theorem revised_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Revised ReachesOne := by
  refine Row314SixthAudit.open_steps_iff.trans ⟨?_,?_⟩
  · rintro all j ⟨h,c,m,p⟩
    exact all j p.revised
  intro solve j _ low
  by_contra no
  have a : Active weight (parent j) :=
    ⟨⟨by unfold parent; omega,by unfold parent; omega⟩,ReachesOne,invariant,low,no⟩
  obtain ⟨h,c,m,p,_⟩ := from_new a
  exact no (solve j ⟨h,c,m,p⟩ low)

def Escape : Prop :=
  ∀ h j c m, Pair h j c m → Here h j c m →
    ∃ z, 0<z ∧ z < m ∧ Colour h j c m z

theorem escape_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Escape := by
  refine Row314ThreadHead.active_iff.trans ⟨?_,?_⟩
  · exact fun all h _ _ _ p x => (all h p.original x.old.active).elim
  intro solve h _ act
  obtain ⟨j,c,m,p,x⟩ := from_old act
  obtain ⟨z,zp,lt,hit⟩ := solve h j c m p x
  exact (not_le_of_gt lt) (x.cut.least z zp hit)

theorem localized {P : ℕ → Prop} (inv : Inv P)
    (solve : ∀ j c m u, Pair h j c m → Here h j c m →
      Pivot (Colour h j c m) u → Four (Colour h j c m) u)
    (low : Below rank P (parent h)) : Q P (parent h) := by
  by_contra no
  have a : Active old (parent h) := (Row314CriticalHead.active_iff _).mpr
    ⟨⟨by unfold parent; omega,by unfold parent; omega⟩,P,inv,low,no⟩
  obtain ⟨j,c,m,u,_,_,x,p⟩ := Row314RequestMatch.obstruction a
  exact p.apart (solve j c m u (paired x) x p)

#print axioms paired
#print axioms original_iff
#print axioms revised_iff
#print axioms escape_iff
#print axioms localized
end CollatzConjecture.Row314RequestedHead
