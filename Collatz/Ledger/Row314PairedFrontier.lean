import Collatz.Ledger.Row314RequestedHead
import Collatz.Community.Ledger.RayFortyClass1841

namespace CollatzConjecture.Row314PairedFrontier
open Row314CommonRank (parent Below)
open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Inv Active)
open Row314ResidualBuyerRank (rank)
open Row314RequestedPromotion (weight)
open Row314RequestedHead (Pair Here Colour)
open Row314Ray40Price (buyer)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 50000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 8192

def Kept (h j c m : ℕ) : Prop :=
  Pair h j c m ∧ ∀ t, parent h=buyer t → t%16384≠1841

variable {h j c m : ℕ}

theorem keep (p : Pair h j c m) (x : Here h j c m) : Kept h j c m := by
  refine ⟨p,?_⟩
  intro t eq cls
  have addr : parent h=RayFortyLabelGraph.B (t/16384) := by
    rw [eq,RayFortyClass1841.on_ray]
    unfold buyer RayFortyClass1841.t
    omega
  have act := x.old.active
  rw [addr] at act
  obtain ⟨_,P,inv,low,bad⟩ := act
  exact bad (RayFortyClass1841.original_rank inv _ low)

def Original (P : ℕ → Prop) : Prop :=
  ∀ h, (∃ j c m, Kept h j c m) → Below rank P (parent h) → Q P (parent h)

def Revised (P : ℕ → Prop) : Prop :=
  ∀ j, (∃ h c m, Kept h j c m) → Below weight P (parent j) → Q P (parent j)

/-- The original caller keeps all Ray40ThreeGates guards, the walk
exclusion, the 1841 payment, and the necessary partner and sparse data. -/
theorem original_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Original ReachesOne := by
  refine Row314RequestedHead.original_iff.trans ⟨?_,?_⟩
  · rintro all h ⟨j,c,m,p⟩
    exact all h ⟨j,c,m,p.1⟩
  intro solve h _ low
  by_contra no
  have a : Active old (parent h) := (Row314CriticalHead.active_iff _).mpr
    ⟨⟨by unfold parent; omega,by unfold parent; omega⟩,ReachesOne,invariant,low,no⟩
  obtain ⟨j,c,m,p,x⟩ := Row314RequestedHead.from_old a
  exact no (solve h ⟨j,c,m,keep p x⟩ low)

/-- On the revised rank, an original caller satisfying all the original
guards is still necessary, even if that caller is no longer a source. -/
theorem revised_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Revised ReachesOne := by
  refine Row314RequestedHead.revised_iff.trans ⟨?_,?_⟩
  · rintro all j ⟨h,c,m,p⟩
    exact all j ⟨h,c,m,p.1⟩
  intro solve j _ low
  by_contra no
  have a : Active weight (parent j) :=
    ⟨⟨by unfold parent; omega,by unfold parent; omega⟩,ReachesOne,invariant,low,no⟩
  obtain ⟨h,c,m,p,x⟩ := Row314RequestedHead.from_new a
  exact no (solve j ⟨h,c,m,keep p x⟩ low)

theorem escape_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    (∀ h j c m, Kept h j c m → Here h j c m →
      ∃ z, 0<z ∧ z < m ∧ Colour h j c m z) := by
  refine Row314RequestedHead.escape_iff.trans ⟨?_,?_⟩
  · exact fun all h j c m p => all h j c m p.1
  exact fun all h j c m p x => all h j c m (keep p x) x

#print axioms keep
#print axioms original_iff
#print axioms revised_iff
#print axioms escape_iff
end CollatzConjecture.Row314PairedFrontier
