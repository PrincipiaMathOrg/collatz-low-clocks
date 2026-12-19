import Collatz.Community.Ledger.Row314FirstSource
import Collatz.Community.Ledger.Row314SourcePrice
import Collatz.Community.Ledger.Row314OrbitSource
import Collatz.Community.Ledger.Row314DualSource

namespace CollatzConjecture.Row314FirstFailure
open Row314FirstSource (Table Listed Book level rank Paid issued least)
open Row314OrbitSource (Root Orbit self invariant root_of no_roots_iff)
open Row314SourcePrice (Ticket)
open Row314SourceContact (Minimum minimum)
open Row314CriticalTransfer (Inv Valid Active)
open Row314CommonRank (Below)
open OneFamilyRetainedSource (Keep)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open ThreeLowPairRank (Q)

set_option maxHeartbeats 25000000
set_option maxRecDepth 50000

structure Order (R : Table) (K : ℕ) : Prop extends Book R K where
  source : ∀ ⦃n c⦄, R n c → Root n

theorem paper : Order Ticket 196609 where
  positive := by decide
  bounds := by
    intro n c h
    obtain ⟨p,r,b,_⟩ := Row314SourceContact.data h.1
    exact ⟨p,r,b⟩
  request := fun _ inv _ m => Row314SourcePrice.obligation inv m
  source := fun _ _ h => root_of h.1.1

structure Least (n : ℕ) : Prop where
  root : Root n
  small : ∀ k, Root k → n≤k

variable {R : Table} {K n c d z : ℕ} {P : ℕ → Prop}

theorem start (no : ¬(NoNontrivialCycle ∧ NoDivergentOrbit)) : ∃ n, Least n := by
  classical
  have ex : ∃ n, Root n := by
    by_contra none
    exact no (no_roots_iff.mpr (fun n h => none ⟨n,h⟩))
  exact ⟨Nat.find ex,Nat.find_spec ex,fun k r => Nat.find_min' ex r⟩

theorem Least.early (l : Least n) (inv : Inv P)
    (lt : z<n) (p : 0<z) (k : Keep z) : P z ↔ P 1 := by
  by_contra miss
  obtain ⟨m,b,h⟩ := minimum miss p k
  obtain ⟨e,t,_⟩ := h.request inv
  exact (not_le_of_gt (b.trans_lt lt)) (l.small m (root_of t.1))

theorem Least.minimum (l : Least n) (inv : Inv P)
    (bad : ¬(P n ↔ P 1)) : Minimum P n :=
  ⟨l.root.pos,l.root.2.1,bad,fun _ lt p k => l.early inv lt p k⟩

theorem Least.official (l : Least n) : Minimum ReachesOne n := by
  apply l.minimum reachesOne_shortcut_invariant
  intro eq
  obtain ⟨i,e⟩ := (reachesOne_iff_shortcut n).mp (eq.mpr ⟨0,rfl⟩)
  exact l.root.absent ⟨i,0,e⟩

theorem Order.height (v : Order R K) (l : Least n) (t : R n c) : level R c=n :=
  (least t).antisymm (l.small _ (v.source (issued ⟨n,t⟩)))

theorem Order.before (v : Order R K) (l : Least n) (t : R n c) (u : R n d) :
    rank R K c < rank R K d ↔ c<d := by
  unfold rank
  rw [v.height l t,v.height l u]
  omega

structure Crossing (R : Table) (K n : ℕ) (P : ℕ → Prop) (c : ℕ) : Prop where
  call : R n c
  level_eq : level R c=n
  prior : Below (rank R K) P c
  diff : ¬Q P c
  slow : ¬Paid R c

theorem Order.first (v : Order R K) (l : Least n) (inv : Inv P) (m : Minimum P n) :
    ∃ c, Crossing R K n P c := by
  classical
  obtain ⟨d,t,no⟩ := v.request inv m
  have ex : ∃ k, ∃ b, Valid b ∧ rank R K b=k ∧ ¬Q P b :=
    ⟨rank R K d,d,v.valid ⟨n,t⟩,rfl,no⟩
  obtain ⟨e,ve,eq,miss⟩ := Nat.find_spec ex
  have prior : Below (rank R K) P e := by
    intro f fp adm lt
    by_contra bad
    exact Nat.find_min ex (lt.trans_eq eq) ⟨f,⟨fp,adm⟩,rfl,bad⟩
  have act : Active (rank R K) e := ⟨ve,P,inv,prior,miss⟩
  obtain ⟨s,slow⟩ := v.active act
  have hi : level R e ≤ n := by
    by_contra! gt
    have smaller : level R d < level R e := by rw [v.height l t]; exact gt
    have vd := v.valid ⟨n,t⟩
    exact no (prior d vd.1 vd.2 (v.earlier ⟨n,t⟩ smaller))
  have atN : level R e=n := hi.antisymm (l.small _ (v.source (issued s)))
  have call := issued s
  rw [atN] at call
  exact ⟨e,call,atN,prior,miss,slow⟩

def Broken (c : ℕ) : Prop := ¬Orbit c (9*c-1)

theorem broken (inv : Inv P) (bad : ¬Q P c) : Broken c :=
  fun e => bad (e.labels inv)

structure Earliest (R : Table) (K n c : ℕ) : Prop where
  call : R n c
  level_eq : level R c=n
  broken : Broken c
  cheaper : ∀ d, Valid d → rank R K d < rank R K c → Orbit d (9*d-1)
  slow : ¬Paid R c

theorem Order.force (v : Order R K) (l : Least n) : ∃ c, Earliest R K n c := by
  classical
  obtain ⟨d,t,no⟩ := v.request (invariant n) l.root.minimum
  have ex : ∃ k, ∃ b, Valid b ∧ rank R K b=k ∧ Broken b :=
    ⟨rank R K d,d,v.valid ⟨n,t⟩,rfl,broken (invariant n) no⟩
  obtain ⟨e,ve,eq,miss⟩ := Nat.find_spec ex
  have prior : ∀ f, Valid f → rank R K f < rank R K e → Orbit f (9*f-1) := by
    intro f vf lt
    by_contra bad
    exact Nat.find_min ex (lt.trans_eq eq) ⟨f,vf,rfl,bad⟩
  have act : Active (rank R K) e :=
    ⟨ve,Orbit e,invariant e,fun f p a lt => (prior f ⟨p,a⟩ lt).labels (invariant e),
      fun same => miss (same.mp (self _))⟩
  obtain ⟨s,slow⟩ := v.active act
  have hi : level R e ≤ n := by
    by_contra! gt
    have smaller : level R d < level R e := by rw [v.height l t]; exact gt
    exact broken (invariant n) no (prior d (v.valid ⟨n,t⟩) (v.earlier ⟨n,t⟩ smaller))
  have atN : level R e=n := hi.antisymm (l.small _ (v.source (issued s)))
  have call := issued s
  rw [atN] at call
  exact ⟨e,call,atN,miss,prior,slow⟩

theorem Earliest.bound (a : Earliest R K n c) (v : Order R K) (l : Least n) (t : R n d) (bad : Broken d) : c≤d :=
  le_of_not_gt (fun lt => bad (a.cheaper _ (v.valid ⟨n,t⟩) ((v.before l t a.call).mpr lt)))

theorem open_steps_iff (v : Order R K) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ n c, Least n → Earliest R K n c → Orbit c (9*c-1) := by
  constructor
  · exact fun done n _ l => (no_roots_iff.mp done n l.root).elim
  intro solve
  by_contra no
  obtain ⟨m,l⟩ := start no
  obtain ⟨e,f⟩ := v.force l
  exact f.broken (solve m e l f)

#print axioms paper
#print axioms Least.early
#print axioms Least.official
#print axioms Order.before
#print axioms Order.first
#print axioms Order.force
#print axioms Earliest.bound
#print axioms open_steps_iff
end CollatzConjecture.Row314FirstFailure

namespace CollatzConjecture.Row314FirstComponents
open Row314FirstSource (Table rank)
open Row314FirstFailure (Least Earliest Crossing Broken broken)
open Row314OrbitSource (Root Orbit self invariant root_of touched)
open Row314DualSource (Second)
open Row314CriticalTransfer (Inv Valid)
open Row314CommonRank (Below)
open OneFamilyRetainedSource (Keep step_odd)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant label_iterate)
open ThreeLowPairRank (Q)

set_option maxHeartbeats 30000000
set_option maxRecDepth 60000

theorem alt : Row314FirstFailure.Order Second 4096 where
  positive := by decide
  bounds := by
    intro n c h
    obtain ⟨p,r,_,b,_⟩ := Row314DualSource.info h
    exact ⟨p,r,b⟩
  request := by
    intro P inv n h
    obtain ⟨_,d,_,ticket,_,diff⟩ := Row314DualSource.both inv h
    exact ⟨d,ticket,diff⟩
  source := fun _ _ h => root_of h.1

variable {R : Table} {K n c a b e x y : ℕ} {P : ℕ → Prop}

theorem reach : ReachesOne x ↔ Orbit x 1 := by
  constructor
  · intro h
    obtain ⟨i,v⟩ := (reachesOne_iff_shortcut x).mp h
    exact ⟨i,0,v⟩
  intro h
  exact (h.labels reachesOne_shortcut_invariant).mpr ⟨0,rfl⟩

theorem representative (l : Least n) (p : 0<x) (k : Keep x) (bad : ¬ReachesOne x) :
    ∃ j, Root j ∧ n≤j ∧ j≤x ∧ Orbit j x := by
  have absent : ¬Orbit x 1 := fun h => bad (reach.mpr h)
  obtain ⟨j,le,m⟩ := Row314SourceContact.minimum (P:=Orbit x)
    (fun same => absent (same.mp (self _))) p k
  obtain ⟨d,t,_⟩ := m.request (invariant x)
  have root := root_of t.1
  have mem : Orbit x j := by
    by_contra no
    exact m.differs (iff_of_false no absent)
  exact ⟨j,root,l.small j root,le,mem.rev⟩

abbrev u (c : ℕ) := c/8
abbrev w (c : ℕ) := 6*c-1

theorem arms (r : c%144=10) :
    c=8*u c+2 ∧ 0<u c ∧ u c%3=1 ∧ u c<w c ∧ w c%3=2 ∧
    Orbit c (u c) ∧ Orbit (9*c-1) (w c) := by
  have p : 0<c := by omega
  have f : c=8*u c+2 := by unfold u; omega
  have o : u c%2=1 := by unfold u; omega
  have h1 : shortcutStep c=4*u c+1 := by
    rw [shortcutStep,if_pos (Nat.even_iff.mpr (by omega))]
    omega
  have h2 : shortcutStep (4*u c+1)=6*u c+2 := by
    rw [step_odd (by omega : (4*u c+1)%2=1)]
    omega
  have h3 : shortcutStep (6*u c+2)=3*u c+1 := by
    rw [shortcutStep,if_pos (Nat.even_iff.mpr (by omega))]
    omega
  have h4 : shortcutStep (3*u c+1)=shortcutStep (u c) := by
    rw [step_odd o,shortcutStep,if_pos (Nat.even_iff.mpr (by omega))]
  have h5 : shortcutStep (w c)=9*c-1 := by
    unfold w
    rw [step_odd (by omega : (6*c-1)%2=1)]
    omega
  refine ⟨f,by unfold u; omega,by unfold u; omega,by unfold w; omega,
    by unfold w; omega,⟨4,1,?_⟩,⟨0,1,h5.symm⟩⟩
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep c)))=shortcutStep (u c)
  rw [h1,h2,h3,h4]

theorem large (l : Least n) (r : c%144=10) (miss : Broken c) : n≤w c := by
  obtain ⟨_,p,k,h,j,f,g⟩ := arms r
  by_contra! lt
  have low := l.early reachesOne_shortcut_invariant (h.trans lt) p (.inr (.inl (by omega)))
  have high := l.early reachesOne_shortcut_invariant lt (p.trans h) (.inr (.inl (by omega)))
  exact miss ((f.chain (reach.mp (low.mpr ⟨0,rfl⟩))).chain
    (g.chain (reach.mp (high.mpr ⟨0,rfl⟩))).rev)

theorem short (l : Least n) (r : c%144=10) (miss : Broken c) (small : c≤8*n) :
    ReachesOne c ∧ ¬ReachesOne (9*c-1) := by
  obtain ⟨z,p,k,_,_,f,_⟩ := arms r
  have low := l.early reachesOne_shortcut_invariant (by omega : u c < n) p (.inr (.inl (by omega)))
  have left := f.chain (reach.mp (low.mpr ⟨0,rfl⟩))
  exact ⟨reach.mpr left,fun h => miss (left.chain (reach.mp h).rev)⟩

theorem two_roots (l : Least n) (r : c%144=10) (miss : Broken c)
    (same : Q ReachesOne c) :
    8*n+2≤c ∧ ∃ i j, Root i ∧ Root j ∧ i ≠ j ∧ n ≤ i ∧ n ≤ j ∧
      i ≤ u c ∧ j ≤ w c ∧ Orbit i c ∧ Orbit j (9*c-1) := by
  obtain ⟨eq,p,k,h,t,f,g⟩ := arms r
  have no : ¬ReachesOne c :=
    fun hit => miss ((reach.mp hit).chain (reach.mp (same.mp hit)).rev)
  have lo : ¬ReachesOne (u c) := fun hit => no ((f.labels reachesOne_shortcut_invariant).mpr hit)
  have hi : ¬ReachesOne (w c) :=
    fun hit => no (same.mpr ((g.labels reachesOne_shortcut_invariant).mpr hit))
  obtain ⟨i,ri,ni,iu,fi⟩ := representative l p (.inr (.inl (by omega))) lo
  obtain ⟨j,rj,nj,jw,gj⟩ := representative l (p.trans h) (.inr (.inl (by omega))) hi
  have x := fi.chain f.rev
  have y := gj.chain g.rev
  refine ⟨by omega,i,j,ri,rj,?_,ni,nj,iu,jw,x,y⟩
  rintro rfl
  exact miss (x.rev.chain y)

structure Case (R : Table) (K n e a b : ℕ) : Prop where
  initial : Least n
  absolute : Earliest R K n e
  onRoot : Crossing R K n (Orbit n) a
  onOne : Crossing R K n ReachesOne b

variable (v : Row314FirstFailure.Order R K)
include v

theorem force (l : Least n) : ∃ e a b, Case R K n e a b := by
  obtain ⟨d,m⟩ := v.force l
  obtain ⟨i,p⟩ := v.first l (invariant n) l.root.minimum
  obtain ⟨j,q⟩ := v.first l reachesOne_shortcut_invariant l.official
  exact ⟨d,i,j,l,m,p,q⟩

theorem Case.prices (q : Case R K n e a b) :
    n≤w e ∧ e≤a ∧ e≤b ∧ a<K*n ∧ b<K*n ∧ (e≤8*n → e=b) := by
  have r := (v.bounds q.absolute.call).2.1
  have f := q.absolute.bound v q.initial q.onRoot.call (broken (invariant n) q.onRoot.diff)
  have g := q.absolute.bound v q.initial q.onOne.call (broken reachesOne_shortcut_invariant q.onOne.diff)
  refine ⟨large q.initial r q.absolute.broken,f,g,(v.bounds q.onRoot.call).2.2,
    (v.bounds q.onOne.call).2.2,?_⟩
  intro lt
  apply le_antisymm g
  apply le_of_not_gt
  intro smaller
  have vd := v.valid ⟨n,q.absolute.call⟩
  have same := q.onOne.prior _ vd.1 vd.2 ((v.before q.initial q.absolute.call q.onOne.call).mpr smaller)
  obtain ⟨yes,no⟩ := short q.initial r q.absolute.broken lt
  exact no (same.mp yes)

theorem Case.fork (q : Case R K n e a b) (prior : e<b) :
    8*n+2≤e ∧ ∃ i j, Root i ∧ Root j ∧ i ≠ j ∧ n ≤ i ∧ n ≤ j ∧
      i ≤ u e ∧ j ≤ w e ∧ Orbit i e ∧ Orbit j (9*e-1) := by
  have vd := v.valid ⟨n,q.absolute.call⟩
  exact two_roots q.initial (v.bounds q.absolute.call).2.1 q.absolute.broken
    (q.onOne.prior _ vd.1 vd.2 ((v.before q.initial q.absolute.call q.onOne.call).mpr prior))

omit v in
theorem Case.direct (q : Case R K n e a b) (eq : a=b) :
    (Orbit n a ∧ ReachesOne (9*a-1)) ∨ (Orbit n (9*a-1) ∧ ReachesOne a) := by
  subst b
  rcases touched q.onRoot.diff with h|h
  · left
    refine ⟨h,?_⟩
    by_contra no
    exact q.onOne.diff (iff_of_false (fun y => q.initial.root.absent (h.chain (reach.mp y))) no)
  right
  refine ⟨h,?_⟩
  by_contra no
  exact q.onOne.diff (iff_of_false no (fun y => q.initial.root.absent (h.chain (reach.mp y))))

#print axioms alt
#print axioms representative
#print axioms arms
#print axioms large
#print axioms short
#print axioms two_roots
#print axioms force
#print axioms Case.prices
#print axioms Case.fork
#print axioms Case.direct
end CollatzConjecture.Row314FirstComponents
