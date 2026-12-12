import Collatz.Community.Ledger.Row314PairedFrontier
import Collatz.Community.Ledger.Row314JointTests

namespace CollatzConjecture.Row314Simultaneous
open Row314ComparisonExtension (Rule Allowed Same Boundary component)
open Row314JointTests (Tests Filtered total)
open Row314CriticalTransfer (Valid Inv)
open Row314CommonRank (parent Below)
open Row314CriticalOriginal (old)
open Row314RequestedPromotion (weight)
open Row314SourceContact (Minimum)
open Row314SourcePrice (Ticket Tracked)
open Row314PairedFrontier (Kept)
open Row314RequestedHead (Here)
open Row314SparseForward (Four)
open Row314Ray40Price (buyer)
open OneFamilyChainEndToEnd (V)
open ThreeLowPairRank (Q)

set_option maxHeartbeats 35000000
set_option maxRecDepth 80000
set_option exponentiation.threshold 8192

def prior (h j c : ℕ) : Rule := fun x y =>
  Valid x ∧ y=9*x-1 ∧
    (old x < old (parent h) ∨ weight x < weight (parent j) ∨ V x < V c)

abbrev Label (h j c d a b z : ℕ) := Same (total (prior h j c) d a b) z

variable {h j c m d a b z n t : ℕ} {P : ℕ → Prop}

theorem allowed : Allowed (prior h j c) P ↔
    Inv P ∧ Below old P (parent h) ∧ Below weight P (parent j) ∧ Below V P c := by
  constructor
  · rintro ⟨inv,g⟩
    exact ⟨inv,fun x xp adm lt => g _ _ ⟨⟨xp,adm⟩,rfl,.inl lt⟩,
      fun x xp adm lt => g _ _ ⟨⟨xp,adm⟩,rfl,.inr (.inl lt)⟩,
      fun x xp adm lt => g _ _ ⟨⟨xp,adm⟩,rfl,.inr (.inr lt)⟩⟩
  rintro ⟨inv,l,r,s⟩
  refine ⟨inv,?_⟩
  rintro x _ ⟨⟨xp,adm⟩,rfl,lt|lt|lt⟩
  · exact l x xp adm lt
  · exact r x xp adm lt
  exact s x xp adm lt

theorem apart (x : Here h j c m) : ¬Same (prior h j c) (parent h) (9*parent h-1) := by
  obtain ⟨inv,l,r,s,bad,_⟩ := x.budgets
  exact fun connect => bad (connect _ (allowed.mpr ⟨inv,l,r,s⟩))

structure Case (h j c m d a b z n : ℕ) : Prop where
  original : Kept h j c m
  block : Here h j c m
  tests : Tests (prior h j c) (parent h) (9*parent h-1) d a b
  boundary : Boundary (total (prior h j c) d a b) (parent h) (9*parent h-1) z
  minimum : Minimum (Label h j c d a b z) n

theorem force (p : Kept h j c m) (x : Here h j c m) :
    ∃ d a b z n, Case h j c m d a b z n := by
  have pos := x.old.first.1
  obtain ⟨d,a,b,z,tests,cut⟩ :=
    Row314JointTests.obstruction pos (by omega : 0 < 9*parent h-1) (apart x)
  obtain ⟨n,_,keep⟩ := Row314SourceContact.two_arms (P:=Label h j c d a b z)
    cut.split pos x.old.first.2
  exact ⟨d,a,b,z,n,p,x,tests,cut,keep⟩

/-- The old, requested and physical budgets and all the new strict
initial segments hold at once on one invariant label. -/
theorem Case.failures (s : Case h j c m d a b z n) :
    let D := Label h j c d a b z
    Inv D ∧ Below old D (parent h) ∧ Below weight D (parent j) ∧ Below V D c ∧
    (∀ i, i < d → Tracked i → Q D i) ∧
    (∀ i, i < a → Four D (48*i+41)) ∧ (∀ i, i < b → Four D (48*i+25)) ∧
    ¬Q D (parent h) ∧ ¬Q D (parent j) ∧ ¬Q D c ∧ ¬Q D d ∧
    ¬Four D (48*a+41) ∧ ¬Four D (48*b+25) := by
  have ok := component (total (prior h j c) d a b) z
  obtain ⟨oldok,ld,la,lb,ed,ea,eb⟩ := s.tests.labels ok
  obtain ⟨inv,l,r,v⟩ := allowed.mp oldok
  have bad := s.boundary.split
  have pair := (Row314SparseIntersection.both s.block.old).mpr ⟨l,r⟩
  exact ⟨inv,l,r,v,ld,la,lb,bad,
    fun hit => bad ((s.block.old.agreement inv l r).mpr hit),
    fun hit => bad ((s.block.last.agreement inv pair v).mpr hit),
    fun hit => bad (ed.mpr hit),fun hit => bad (ea.mpr hit),fun hit => bad (eb.mpr hit)⟩

theorem Case.absent (s : Case h j c m d a b z n) : ¬Label h j c d a b z 1 := by
  intro hit
  exact (not_le_of_gt s.boundary.large) (s.boundary.least _ (by decide) hit)

theorem Case.common (s : Case h j c m d a b z n) :
    Label h j c d a b z n ∧ z≤n ∧ 2*n≤3*z+1 := by
  let D := Label h j c d a b z
  have keep := s.minimum
  have mem : D n := by
    by_contra no
    exact keep.differs (iff_of_false no s.absent)
  have l := s.boundary.least _ keep.positive mem
  refine ⟨mem,l,?_⟩
  have zp := s.boundary.large
  have vz : D z := Same.refl _ z
  by_cases k : OneFamilyRetainedSource.Keep z
  · have le : n≤z := le_of_not_gt (fun lt => s.absent ((keep.prior z lt (by omega) k).mp vz))
    omega
  have odd : z%2=1 := by
    by_contra no
    exact k (.inl (by omega))
  have eq := s.failures.1 z
  rw [OneFamilyRetainedSource.step_odd odd] at eq
  by_contra no
  exact s.absent ((keep.prior ((3*z+1)/2) (by omega) (by omega)
    (.inr (.inl (by omega)))).mp (eq.mp vz))

theorem Case.ticket (s : Case h j c m d a b z n) :
    c≤d ∧ (Tracked c → c=d) ∧ Tracked d ∧
    ∃ e, Ticket n e ∧ d≤e ∧ e<196609*n ∧ ¬Q (Label h j c d a b z) e := by
  obtain ⟨inv,_,_,v,priorD,_,_,_,_,fc,fd,_⟩ := s.failures
  have td := s.tests.member
  have row := Row314SourcePrice.tracked.profile td
  have orig := Row314JointTests.retained td
  have vc := s.block.sparse.2
  have vd : V d=d := TriplingOneFamilySparseRequests.rank_at_sparse orig
  have le : c≤d := by
    by_contra no
    exact fd (v _ (by omega) (by omega) (by omega : V d < V c))
  refine ⟨le,fun tc => le.antisymm (le_of_not_gt (fun lt => fc (priorD _ lt tc))),td,?_⟩
  obtain ⟨e,t,bad⟩ := Row314SourcePrice.obligation inv s.minimum
  exact ⟨e,t,le_of_not_gt (fun lt => bad (priorD _ lt ⟨n,t⟩)),
    (Row314SourceContact.data t.1).2.2.1,bad⟩

theorem Case.windows (s : Case h j c m d a b z n) :
    48*a+41≤4096*z ∧ z≤64*(48*a+41)-1 ∧
    48*b+25≤4096*z ∧ z≤64*(48*b+25)-1 :=
  s.tests.prices (component _ z) s.boundary.split s.boundary.large
    (Same.refl _ z) s.boundary.least

theorem Case.ray40 (s : Case h j c m d a b z n) (eq : parent h=buyer t) :
    673*n<buyer t ∧ d<292*buyer t ∧ 7*a<buyer t ∧ 7*b<buyer t := by
  obtain ⟨inv,low,_,_,_,_,_,bad,_⟩ := s.failures
  rw [eq] at low bad
  let D := Label h j c d a b z
  have gap : ¬(D (Row314Ray40Contacts.X t) ↔ D (Row314Ray40Contacts.W t)) := by
    intro hit
    apply bad
    apply (Row314Ray40Contacts.equivalent inv low).mpr
    rw [show 27*Row314Ray40Contacts.W t-145=Row314Ray40Contacts.X t by
      unfold Row314Ray40Contacts.W Row314Ray40Contacts.X; omega]
    exact hit
  obtain ⟨wp,lt,mul,_,smallfee,_⟩ := Row314Ray40Contacts.numbers t
  have small : n≤Row314Ray40Contacts.X t := by
    by_contra no
    have a1 := s.minimum.prior (Row314Ray40Contacts.X t) (by omega) (by omega)
      (.inr (.inl (by unfold Row314Ray40Contacts.X; omega)))
    have a2 := s.minimum.prior (Row314Ray40Contacts.W t) (by omega) wp
      (.inr (.inl (by unfold Row314Ray40Contacts.W; omega)))
    exact gap (a1.trans a2.symm)
  have zn := s.common.2.1
  obtain ⟨_,_,_,e,_,de,fee,_⟩ := s.ticket
  obtain ⟨u,_,v,_⟩ := s.windows
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    (∀ h j c m d a b z n, Case h j c m d a b z n →
      ∃ y, 0<y ∧ y < n ∧ OneFamilyRetainedSource.Keep y ∧ Label h j c d a b z y) := by
  refine Row314PairedFrontier.escape_iff.trans ⟨?_,?_⟩
  · intro solve h j c m d a b z n x
    obtain ⟨y,yp,lt,hit⟩ := solve h j c m x.original x.block
    exact ((not_le_of_gt lt) (x.block.cut.least y yp hit)).elim
  intro solve h j c m p x
  obtain ⟨d,a,b,z,n,s⟩ := force p x
  obtain ⟨y,yp,lt,k,hit⟩ := solve h j c m d a b z n s
  exact (s.absent ((s.minimum.prior y lt yp k).mp hit)).elim

#print axioms allowed
#print axioms force
#print axioms Case.failures
#print axioms Case.common
#print axioms Case.ticket
#print axioms Case.windows
#print axioms Case.ray40
#print axioms open_steps_iff
end CollatzConjecture.Row314Simultaneous
