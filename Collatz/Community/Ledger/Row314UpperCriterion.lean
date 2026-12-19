import Collatz.Community.Ledger.Row314UpperRank
import Collatz.Community.Ledger.Row314FirstAddress
import Collatz.Community.Ledger.Row314TerminalEdge

namespace CollatzConjecture.Row314UpperCriterion
open Row314CommonRank (Guard Below)
open Row314CriticalOriginal (old original_distinct two_original)
open Row314CriticalTransfer (Active Inv Valid)
open Row314UnitSingle (Root)
open Row314OrbitRank (Origin Agree single)
open Row314JointUnit (Source source unit)
open Row314MinimumRank (Paid paid_iff)
open Row314FirstCut (Genuine)
open Row314FirstMeet (Initial Split)
open Row314OrbitSource (invariant self)
open Row314UpperAddress (AtTop HasTop)
open Row314UpperRank (cost Choice active_iff criterion label height_one)
open Row314FirstAddress (One Two)
open Row314RepriceLower (DirectImages)
open ThreeLowPairRank (Q)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)

set_option maxHeartbeats 32000000
set_option maxRecDepth 50000

variable {n b d : ℕ}

theorem initial : Initial cost d ↔ ∃ n, Genuine n ∧ Choice n d := by
  constructor
  · intro i
    obtain ⟨n,r,s⟩ := active_iff.mp i.active
    have a := (criterion r s reachesOne_shortcut_invariant).mp
      (i.2.1.below reachesOne_shortcut_invariant)
    obtain ⟨b,q,_⟩ := Row314OrbitRank.represented original_distinct r
    exact ⟨n,Row314FirstCut.genuine_of_prior q a,s⟩
  rintro ⟨n,f,s⟩
  have r := Row314FirstCut.root f
  refine ⟨Row314UpperRank.valid s,?_,?_⟩
  · intro x v l
    have low := (criterion r s (invariant x)).mpr (Row314FirstCut.earlier f (invariant x))
    exact (low x v.1 v.2 l).mp (self x)
  intro hit
  exact f.differs ((label r s reachesOne_shortcut_invariant f.prior).mp
    (hit.labels reachesOne_shortcut_invariant))

theorem physical (r : Root n) (s : Choice n d) : Split n d (9*d-1) :=
  (Row314FirstMeet.split_iff r).mp (fun _ inv => label r s inv)

theorem prior_height (w : b%72=10) : unit b=6*b := by
  rcases (Row314OrbitRank.upper single b).eq_or_lt with e|l
  · exact e
  have h := (Row314OrbitRank.at_price l).2
  exact ((single.right h).1.2.1 w).elim

theorem retained (q : Origin old b n) : Active cost b ↔ AtTop b n := by
  have row := (two_original (Row314UpperAddress.issued q)).1
  constructor
  · intro a
    obtain ⟨m,r,s⟩ := (height_one (d:=b) (by omega)).mp a
    obtain ⟨k,_,u⟩ := Row314OrbitRank.assigned (Row314UpperAddress.issued q)
    have e : m=n := (u m (Row314UpperAddress.assigned s r)).trans (u n q).symm
    exact e ▸ s
  exact fun s => Row314UpperRank.activated q.root (.inl s)

theorem replaced (q : Origin old b n) :
    Paid cost b ↔ 16*n+2 < 81*old b := by
  rw [paid_iff (Row314UpperAddress.issued q).1,retained q]
  constructor
  · intro no
    apply Row314UpperAddress.strict q
    rintro ⟨d,h⟩
    exact no ((Row314UpperAddress.owner q h).symm ▸ h)
  exact fun l s => l.ne ((Row314UpperAddress.exact_charge q).mp ⟨b,s⟩).symm

theorem transfer (q : Origin old b n) (no : ¬HasTop n) (p : single.pick n=some d) :
    d%72≠10 ∧ cost d=32*n+5 ∧ cost d < cost b ∧
    Paid cost b ∧ Active cost d ∧ Split n d (9*d-1) := by
  have w := (two_original (Row314UpperAddress.issued q)).1
  have e := Row314UpperRank.price_unit q.root no p
  have strict := Row314UpperAddress.strict q no
  have price : cost d < cost b := by
    rw [e]
    change 32*n+5 < min (162*old b) (32*unit b+5)
    rw [prior_height (by omega : b%72=10)]
    have h := (Row314UpperAddress.bound q).2.1
    omega
  have s : Choice n d := .inr ⟨no,p⟩
  exact ⟨(single.right p).1.2.1,e,price,(replaced q).mpr strict,
    Row314UpperRank.activated q.root s,physical q.root s⟩

def Terminal (b n : ℕ) : Prop :=
  AtTop b n ∧ Initial old b ∧ Initial cost b ∧ ¬DirectImages b ∧
    ∃ h, Guard h ∧ h%8=7 ∧ Row314TerminalEdge.Selected h b

def Moved (b n d : ℕ) : Prop :=
  (One b n ∨ Two b n) ∧ 16*n+2 < 81*old b ∧ ¬HasTop n ∧
    single.pick n=some d ∧ d%72≠10 ∧ cost d=32*n+5 ∧ cost d < cost b ∧
    Paid cost b ∧ Initial cost d ∧ Split n d (9*d-1)

theorem branches (f : Genuine n) (q : Origin old b n) :
    Terminal b n ∨ ∃ d, Moved b n d := by
  by_cases h : HasTop n
  · have price := (Row314UpperAddress.exact_charge q).mp h
    obtain ⟨d,s⟩ := h
    have eq := Row314UpperAddress.owner q s
    subst d
    obtain ⟨j,g,u,t⟩ := Row314UpperAddress.terminal s q.root
    exact .inl ⟨s, Row314FirstAddress.first f q price, initial.mpr ⟨n,f,.inl s⟩,
      Row314UpperAddress.off_direct s q.root,j,g,u,Row314TerminalEdge.selected t q.root s.2.2⟩
  obtain ⟨d,p⟩ := single.total q.root
  obtain ⟨v,e,l,w,_,sp⟩ := transfer q h p
  exact .inr ⟨d,Row314FirstAddress.fork f q,Row314UpperAddress.strict q h,h,p,v,e,l,w,
    initial.mpr ⟨n,f,.inr ⟨h,p⟩⟩,sp⟩

def Remaining : Prop :=
  ∀ n b, Source b n → Agree ReachesOne n →
    (Terminal b n → Below cost ReachesOne b → Q ReachesOne b) ∧
    (∀ d, Moved b n d → Below cost ReachesOne d → Q ReachesOne d)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining := by
  constructor
  · exact fun done _ _ src a =>
      (Row314FirstCut.absent done (Row314FirstCut.genuine_of_prior src.paired a)).elim
  intro solve
  apply Row314FirstCut.eliminate
  intro n f
  obtain ⟨b,q,_⟩ := Row314FirstCut.source f original_distinct
  have ok := solve n b (source q) f.prior
  apply f.differs
  rcases branches f q with t|⟨d,m⟩
  · exact (Row314UpperRank.requirement q.root (.inl t.1) reachesOne_shortcut_invariant).mp
      (ok.1 t) f.prior
  have s : Choice n d := .inr ⟨m.2.2.1,m.2.2.2.1⟩
  exact (Row314UpperRank.requirement q.root s reachesOne_shortcut_invariant).mp
    (ok.2 d m) f.prior

#print axioms initial
#print axioms physical
#print axioms prior_height
#print axioms retained
#print axioms replaced
#print axioms transfer
#print axioms branches
#print axioms open_steps_iff
end CollatzConjecture.Row314UpperCriterion
