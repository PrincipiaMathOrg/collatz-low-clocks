import Collatz.Ledger.PowerTriplingBand
import Collatz.Ledger.PowerGapExclusion

/-!
# Joint restrictions on the two minima

Both the ordinary first failure and any winner for the 13/12 price
satisfy the same five consecutive tests. They may be distinct.
The former gives the full interval of earlier ordinary labels.
-/

namespace CollatzConjecture.PowerTriplingMinimum
open CatalanDimerPartner (Bad Least price)
open PowerSixBand (First first)
open PowerPairTransfer (Inv)
open PowerTriplingBand (Near Pattern large pattern at_first)
open PowerLateMarkers (Separated)
open PowerGapThirteen (Long Blocks)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 3200000
set_option maxRecDepth 60000
variable {K : Prop → Prop} {x m : ℕ}

def Good (K : Prop → Prop) (x : ℕ) := K (HasBoundedOrbit x) → ReachesOne x

theorem inv (K : Prop → Prop) : Inv (Good K) := by
  intro x
  have b:=hasBoundedOrbit_iff_of_commonShortcutEndpoint
    (t:=1) (u:=0) (n:=x) (r:=shortcutStep x) rfl
  unfold Good
  rw [b,invariant x]

theorem one (K : Prop → Prop) : Good K 1 := fun _ => ⟨0,rfl⟩

theorem bad_iff (p : 0 < x) : Bad K x ↔ ¬Good K x := by
  unfold Good
  constructor
  · exact fun h a => h.2.1 (a h.2.2)
  intro h
  obtain ⟨a,b⟩:=not_imp.mp h
  exact ⟨p,b,a⟩

theorem price_near (h : First (Good K) m) (l : Least K x) : Near m x := by
  have g:=large (inv K) h
  have p:=l.1.1
  have t:=l.2 m ((bad_iff (by omega)).mpr h.missing)
  unfold price at t
  refine ⟨p,?_⟩
  split_ifs at t <;> omega

theorem both (l : Least K x) :
    ∃ m ≤ x, First (Good K) m ∧ Near m x ∧ Pattern (Good K) m ∧ Pattern (Good K) x := by
  have f:=(bad_iff l.1.1).mp l.1
  obtain ⟨m,e,h⟩:=first (one K) l.1.1 f
  have n:=price_near h l
  exact ⟨m,e,h,n,at_first (inv K) h,pattern (inv K) h n f⟩

theorem no_both (l : Least K x) : ¬ Bad K (3*x) := by
  obtain ⟨_,_,_,_,_,q⟩:=both l
  exact fun t => t.2.1 (q.paid t.2.2)

theorem bounded (l : Least (fun b => ¬b) x) : HasBoundedOrbit (3*x) := by
  by_contra u
  obtain ⟨_,_,_,_,_,q⟩:=both l
  obtain ⟨j,v⟩:=q.paid u
  apply u
  rw [←hasBoundedOrbit_iterate_iff (3*x) j,v]
  exact ⟨4,fun j => by have := iterate_one_mem j;omega⟩

theorem cycle (l : Least (fun b => b) x) :
    HasBoundedOrbit (3*x) → ReachesOne (3*x) := by
  obtain ⟨_,_,_,_,_,q⟩:=both l
  exact q.paid

def Remaining (K : Prop → Prop) :=
  ∃ m x t : ℕ, First (Good K) m ∧ m ≤ x ∧ Near m x ∧ Pattern (Good K) m ∧
    Pattern (Good K) x ∧ Least K x ∧ Separated x ∧ ¬Long x ∧ ¬Blocks x ∧
    (collatzStep^[t] x % 8 = 5 ∨ collatzStep^[t] x % 8 = 7) ∧
    ∀ j < t, collatzStep^[j] x % 8 ≠ 5 ∧ collatzStep^[j] x % 8 ≠ 7

theorem exact_remaining (K : Prop → Prop) :
    PowerGapThirteen.Remaining K ↔ Remaining K := by
  constructor
  · rintro ⟨x,t,l,h⟩
    obtain ⟨m,b,f,n,u,v⟩:=both l
    exact ⟨m,x,t,f,b,n,u,v,l,h⟩
  rintro ⟨_,x,t,_,_,_,_,_,l,h⟩
  exact ⟨x,t,l,h⟩

theorem cycles : NoNontrivialCycle ↔ ¬Remaining (fun b => b) :=
  PowerGapThirteen.cycles.trans (not_congr (exact_remaining _))

theorem escape : NoDivergentOrbit ↔ ¬Remaining (fun b => ¬b) :=
  PowerGapThirteen.escape.trans (not_congr (exact_remaining _))

#print axioms inv
#print axioms one
#print axioms bad_iff
#print axioms price_near
#print axioms both
#print axioms no_both
#print axioms bounded
#print axioms cycle
#print axioms exact_remaining
#print axioms cycles
#print axioms escape
end CollatzConjecture.PowerTriplingMinimum
