import Collatz.Community.Ledger.Row314B02H11Shield
import Collatz.Community.Ledger.Row314B02H11Unmarked
import Collatz.Community.Ledger.Row314CriticalOriginal

namespace CollatzConjecture.Row314B02H11GuardedCover
open Row314CommonRank (Below parent)
open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Inv Active)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314GraphModularAvoid (Ray)
open Row314CostedPointed (K)
open ThreeLowPairRank (Q)
open private Discounted Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

def buyer (t : ℕ) := 4640914+9437184*t
def carrier : Ray := (16239699611794,80244904034304)
def nested : Ray := (3707505285189778,20542695432781824)
def required := Row314B02H11Shield.buyers.filter (fun r => r != nested)

def Settled (P : ℕ → Prop) (r : Ray) : Prop :=
  ∀ j : ℕ, old (r.1+r.2*j) = K*(2^30*(r.1+r.2*j)) →
    Below old P (r.1+r.2*j) → Q P (r.1+r.2*j)

theorem roster : required.length = 12 ∧ carrier ∈ required := by decide +kernel

theorem support (t : ℕ) (a : Active old (buyer t)) :
    old (buyer t) = K*(2^30*buyer t) ∧ ∃ r ∈ required, ∃ j : ℕ, buyer t = r.1+r.2*j := by
  have unmarked : ¬Discounted (buyer t) := Row314B02H11Unmarked.no_discount Extra t
  obtain ⟨h,address,_,cb,_,_⟩ := Row314CriticalOriginal.critical a
  have nd : ¬Discounted (parent h) := by rw [←address]; exact unmarked
  have held : Shield (parent h) := by
    rcases (cb.resolve_right nd).1.1 with ⟨_,on⟩ | ⟨five,_⟩
    · exact on
    · have one := (Row314CostedPointed.only_height_one cb).1
      change (82+288*h)%576=82 at one
      omega
  rw [←address] at held
  constructor
  · have one : buyer t%576=82 := by unfold buyer; omega
    simpa only [Row314CriticalOriginal.L,Nat.mul_assoc] using
      Row314CriticalOriginal.at_shield one held unmarked
  · obtain ⟨r,mem,j,eq⟩ := Row314B02H11Shield.support t held
    by_cases hit : r = nested
    · subst r
      refine ⟨carrier,roster.2,46+256*j,?_⟩
      change 4640914+9437184*t = 3707505285189778+20542695432781824*j at eq
      change 4640914+9437184*t = 16239699611794+80244904034304*(46+256*j)
      omega
    · exact ⟨r,List.mem_filter.mpr ⟨mem,by simp [hit]⟩,j,eq⟩

theorem coverage (t : ℕ) {P : ℕ → Prop} (inv : Inv P)
    (below : Below old P (buyer t)) (paid : ∀ r ∈ required, Settled P r) : Q P (buyer t) := by
  classical
  by_contra bad
  have a : Active old (buyer t) :=
    ⟨⟨by unfold buyer; omega,by unfold buyer; omega⟩,P,inv,below,bad⟩
  obtain ⟨price,r,mem,j,eq⟩ := support t a
  rw [eq] at price below bad
  exact bad (paid r mem j price below)

#print axioms roster
#print axioms support
#print axioms coverage
end CollatzConjecture.Row314B02H11GuardedCover
