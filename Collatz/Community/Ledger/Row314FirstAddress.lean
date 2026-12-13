import Collatz.Community.Ledger.Row314UpperAddress
import Collatz.Community.Ledger.Row314FirstCut
import Collatz.Community.Ledger.Row314FirstMeet
import Collatz.Community.Ledger.Row314PeriodPrefix

namespace CollatzConjecture.Row314FirstAddress
open Row314CriticalTransfer (Active Inv Valid)
open Row314CriticalOriginal (old original_distinct)
open Row314UnitSingle (Root)
open Row314OrbitSource (Orbit self invariant)
open Row314OrbitRank (Origin)
open Row314UpperAddress (AtTop HasTop bound cost_le)
open Row314FirstCut (Genuine)
open Row314FirstMeet (Initial Earlier Split)
open Row314JointUnit (Source source)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 36000000
set_option maxRecDepth 46000

variable {b n d m c : ℕ}

theorem order (f : Genuine n) (r : Root m) : n ≤ m := by
  have big := r.1
  by_contra! lt
  have yes := Row314FirstCut.early f (x:=m) (by omega) r.2.1 lt
  exact r.2.2 1 (by decide) (by decide) big
    ((Row314FirstCut.label (invariant m) yes).mp (self m))

theorem physical (f : Genuine n) (a : Active old d) :
    16*n+2 ≤ 81*d ∧ 81*d ≤ 81*old d := by
  obtain ⟨m,q,_⟩ := Row314OrbitRank.assigned a
  have h := order f q.root
  obtain ⟨_,l,r⟩ := bound q
  exact ⟨by omega,r⟩

theorem first (f : Genuine n) (q : Origin old b n) (s : 81*old b=16*n+2) :
    Initial old b := by
  have act := Row314FirstCut.active q
  obtain ⟨_,P,inv,_,no⟩ := act
  have fail : ¬Orbit b (9*b-1) := fun t => no (t.labels inv)
  refine ⟨(Row314FirstCut.active q).1,?_,fail⟩
  intro d v l
  by_contra bad
  have ex : ∃ k, ∃ c, Valid c ∧ old c=k ∧ ¬Orbit c (9*c-1) :=
    ⟨old d,d,v,rfl,bad⟩
  classical
  obtain ⟨c,w,e,m⟩ := Nat.find_spec ex
  have small : Earlier old c := by
    intro y vy lt
    by_contra no
    exact Nat.find_min ex (lt.trans_eq e) ⟨y,vy,rfl,no⟩
  have top : Initial old c := ⟨w,small,m⟩
  obtain ⟨p,r⟩ := physical f top.active
  have le : old c ≤ old d := e.trans_le (Nat.find_min' ex ⟨d,v,rfl,bad⟩)
  omega

/-- Before the issuing buyer every active address belongs to a
different component, with a strictly larger least positive unit. -/
theorem inversion (f : Genuine n) (q : Origin old b n)
    (t : Origin old d m) (lt : old d < old b) :
    n+4 ≤ m ∧ ¬Orbit n m ∧ ¬ReachesOne m ∧
      16*m+2 ≤ 81*d ∧ 81*d ≤ 81*old d := by
  have ne : n≠m := by
    intro eq
    subst m
    have key := q.unique t original_distinct
    exact lt.ne (congrArg old key.symm)
  have le := order f t.root
  have a := Row314PeriodPrefix.starts q.root
  have c := Row314PeriodPrefix.starts t.root
  have big := t.root.1
  have pos := f.large
  have no : ¬Orbit n m := fun w =>
    t.root.2.2 n (by omega) f.unit (by omega) w.rev
  have fail : ¬ReachesOne m := fun h =>
    t.root.2.2 1 (by decide) (by decide) big ((Row314FirstCut.label (invariant m) h).mp (self m))
  exact ⟨by omega,no,fail,(bound t).2⟩

theorem point (f : Genuine n) (q : Origin old b n)
    (i : Initial old d) (t : Origin old d m) :
    (d=b ∧ m=n) ∨
    (old d < old b ∧ n+4 ≤ m ∧ ¬Orbit n m ∧ ¬ReachesOne m ∧
      16*m+2 ≤ 81*d ∧ 81*d ≤ 81*old d) := by
  rcases (i.lower (Row314FirstCut.active q)).eq_or_lt with eq|lt
  · have s := original_distinct i.active (Row314FirstCut.active q) eq
    subst d
    obtain ⟨k,_,u⟩ := Row314OrbitRank.assigned i.active
    exact .inl ⟨rfl,(u _ t).trans (u _ q).symm⟩
  exact .inr ⟨lt,inversion f q t lt⟩

theorem cheapest (f : Genuine n) (v : Valid d) (bad : ¬Orbit d (9*d-1)) :
    16*n+2 ≤ 81*old d ∧
    (81*old d=16*n+2 → HasTop n) := by
  classical
  have ex : ∃ k, ∃ c, Valid c ∧ old c=k ∧ ¬Orbit c (9*c-1) :=
    ⟨old d,d,v,rfl,bad⟩
  obtain ⟨c,w,e,m⟩ := Nat.find_spec ex
  have i : Initial old c := by
    refine ⟨w,?_,m⟩
    intro y vy lt
    by_contra no
    exact Nat.find_min ex (lt.trans_eq e) ⟨y,vy,rfl,no⟩
  obtain ⟨p,r⟩ := physical f i.active
  have le : old c ≤ old d := e.trans_le (Nat.find_min' ex ⟨d,v,rfl,bad⟩)
  exact ⟨by omega,fun h => ⟨c,(Row314CriticalOriginal.two_original i.active).1,by omega,by omega⟩⟩

theorem tight (f : Genuine n) :
    HasTop n ↔ ∃ d, Valid d ∧ ¬Orbit d (9*d-1) ∧ 81*old d=16*n+2 := by
  constructor
  · rintro ⟨b,s⟩
    have q := Row314UpperAddress.assigned s (Row314FirstCut.root f)
    have e := (Row314UpperAddress.exact_charge q).mp ⟨b,s⟩
    have i := first f q e
    exact ⟨b,i.1,i.2.2,e⟩
  rintro ⟨_,v,a,e⟩
  exact (cheapest f v a).2 e

def One (b n : ℕ) :=
  Initial old b ∧ Split n b (9*b-1)

def Two (b n : ℕ) :=
  ∃ d m, Source d m ∧ Initial old d ∧ Split m d (9*d-1) ∧
    old d < old b ∧ n+4 ≤ m ∧ ¬Orbit n m ∧ ¬ReachesOne m ∧
    16*m+2 ≤ 81*d ∧ 81*d ≤ 81*old d

theorem fork (f : Genuine n) (q : Origin old b n) : One b n ∨ Two b n := by
  obtain ⟨d,i⟩ := Row314FirstMeet.existence old (fun done => Row314FirstCut.absent done f)
  obtain ⟨m,t,_⟩ := Row314OrbitRank.assigned i.active
  have g := Row314FirstMeet.physical i.2.1 t
  rcases point f q i t with ⟨rfl,rfl⟩|dual
  · exact .inl ⟨i,g⟩
  exact .inr ⟨d,m,source t,i,g,dual⟩

def Remaining : Prop :=
  ∀ n b, Genuine n → Source b n → (One b n → Orbit b (9*b-1)) ∧
    (Two b n → Row314FirstCut.Base old b n)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining := by
  constructor
  · exact fun done _ _ f _ => (Row314FirstCut.absent done f).elim
  intro solve
  apply Row314FirstCut.eliminate
  intro n f
  obtain ⟨b,q,_⟩ := Row314FirstCut.source f original_distinct
  have ok := solve n b f (source q)
  rcases fork f q with once|dup
  · exact once.1.2.2 (ok.1 once)
  exact Row314FirstCut.fails original_distinct q f (ok.2 dup)

#print axioms order
#print axioms physical
#print axioms first
#print axioms inversion
#print axioms point
#print axioms cheapest
#print axioms tight
#print axioms fork
#print axioms open_steps_iff
end CollatzConjecture.Row314FirstAddress
