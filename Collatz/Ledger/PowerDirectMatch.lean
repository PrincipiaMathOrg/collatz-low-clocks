import Collatz.Ledger.PowerDirectForest
import Collatz.Ledger.PowerSparseDisjoint

/-!
# Carry a physical exclusion through a change of rank

The link is a bijection of genuinely active requests. Its two inputs
can be different. Keep the previous sparse tests and require that the
original input also survives each proved exclusion. For the unmoved
case, the filter is tested at the physical address without a Link premise.
-/
namespace CollatzConjecture.PowerDirectMatch
open Row314CommonRank (Below parent)
open Row314PrepaidFrontier (old)
open Row314ResidualBuyerRank (Source)
open Row314CriticalTransfer (Valid Inv Active Link)
open Row314CommonSparse (cost Moved Paid)
open Row314Ray29Transfer (B)
open PowerSparseDisjoint (Required a cheap)
open PowerDirectForest (Outside)
open ThreeLowPairRank (Q)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
set_option maxHeartbeats 12000000
set_option maxRecDepth 50000
variable {h b d : ℕ}

theorem exact_source : Source h ↔ Active old (parent h) := by
  constructor
  · intro src
    by_contra deny
    apply Row314ExternalPartners.original_wall src
    intro P inv low
    by_contra bad
    exact deny ⟨⟨by unfold parent; omega,by unfold parent; omega⟩,P,inv,low,bad⟩
  intro act
  obtain ⟨j,eq,src,_⟩ := Row314CriticalHead.guards act
  have same : h=j := by unfold parent at eq; omega
  exact same.symm ▸ src

theorem physical (act : Active cost d) : Outside d := by
  obtain ⟨_,P,inv,low,bad⟩ := act
  exact ⟨fun c => bad (PowerGate504AAll.chart_sparse inv c low),
    fun c => bad (PowerDirectForest.sparse inv c low)⟩

theorem original (l : Link cost d old b) : Outside b := by
  obtain ⟨j,rfl,src,_⟩ := Row314CriticalHead.guards l.flip.active
  exact PowerDirectForest.outside src

def Match (h d : ℕ) :=
  Link cost d old (parent h) ∧ Outside (parent h) ∧ Outside d ∧ Required d ∧
    (d=parent h ∨ (Moved d ∧ 1917*d < 1729*parent h ∧ 100*d < 91*parent h))

theorem matched (l : Link cost d old (parent h)) : Match h d := by
  refine ⟨l,original l,physical l.active,PowerSparseDisjoint.required l.active,?_⟩
  exact (Row314CommonSparse.shifted l).imp And.left id

theorem forward : Source h ↔ ∃! d, Match h d := by
  constructor
  · intro src
    obtain ⟨d,l,u⟩ := Row314CommonSparse.forward (exact_source.mp src)
    exact ⟨d,matched l.flip,fun _ m => u _ m.1.flip⟩
  rintro ⟨d,m,_⟩
  exact exact_source.mpr m.1.flip.active

theorem reverse : Active cost d ↔ ∃! h, Match h d := by
  constructor
  · intro act
    obtain ⟨b,l,u⟩ := Row314CommonSparse.reverse act
    obtain ⟨h,rfl,_⟩ := Row314CriticalHead.guards l.flip.active
    refine ⟨h,matched l,?_⟩
    intro j m
    have eq := u _ m.1
    unfold parent at eq
    omega
  rintro ⟨h,m,_⟩
  exact m.1.active

theorem no_link (cut : ¬Outside b) (d : ℕ) : ¬Link cost d old b :=
  fun l => cut (original l)

def Entry (E : ℕ → Prop) (d : ℕ) :=
  (∃ h, d=parent h ∧ E h) ∨
  (Moved d ∧ ∃ h, E h ∧ Link cost d old (parent h) ∧
      1917*d < 1729*parent h ∧ 100*d < 91*parent h)

def Demand (E : ℕ → Prop) (d : ℕ) :=
  Required d ∧ Outside d ∧ Entry E d

def Remaining (E : ℕ → Prop) :=
  (∀ t, Demand E (B t) → (∀ u, t≠a u) → Row314SparseWindow.Exit t) ∧
    ∀ d, Valid d → Demand E d → (∀ t, d≠B t) → Paid d

variable {E : ℕ → Prop}

theorem demand (keep : ∀ j, Source j → E j) (act : Active cost d) : Demand E d := by
  obtain ⟨h,⟨l,_,phys,req,e⟩,_⟩ := reverse.mp act
  have ok := keep h (exact_source.mpr l.flip.active)
  refine ⟨req,phys,?_⟩
  rcases e with eq|⟨m,lt⟩
  · exact .inl ⟨h,eq,ok⟩
  exact .inr ⟨m,h,ok,l,lt⟩

theorem carry (keep : ∀ j, Source j → E j) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining E := by
  constructor
  · intro ok
    have r := PowerSparseDisjoint.open_steps_iff.mp ok
    exact ⟨fun t q => r.1 t q.1,fun d v q => r.2 d v q.1⟩
  intro remain
  apply Row314DirectRelays.open_steps_iff.mpr
  intro d v _ l
  by_contra miss
  have need := demand (d:=d) keep ⟨v,ReachesOne,reachesOne_shortcut_invariant,l,miss⟩
  have pay : Paid d := by
    by_cases row : ∃ t, d=B t
    · obtain ⟨t,rfl⟩ := row
      by_cases group : ∃ u, t=a u
      · obtain ⟨u,rfl⟩ := group
        exact cheap u
      exact Row314SparseWindow.paid_iff.mpr (remain.1 t need (fun u f => group ⟨u,f⟩))
    exact remain.2 d v need (fun t f => row ⟨t,f⟩)
  exact miss (pay ReachesOne reachesOne_shortcut_invariant l)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Remaining (fun h => Outside (parent h)) :=
  carry (fun _ src => PowerDirectForest.outside src)

#print axioms exact_source
#print axioms physical
#print axioms original
#print axioms matched
#print axioms forward
#print axioms reverse
#print axioms no_link
#print axioms demand
#print axioms carry
#print axioms open_steps_iff
end CollatzConjecture.PowerDirectMatch
