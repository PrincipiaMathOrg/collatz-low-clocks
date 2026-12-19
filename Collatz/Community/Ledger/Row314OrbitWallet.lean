import Collatz.Community.Ledger.Row314OrbitSource
import Collatz.Community.Ledger.Row314PairedFrontier
import Collatz.Community.Ledger.Row314PhysicalRank
import Collatz.Community.Ledger.Row314FourFortyOne
import Collatz.Community.Ledger.Row314FourTwentyFive
import Collatz.Community.Ledger.Row314SourcePrice

namespace CollatzConjecture.Row314OrbitWallet
open Row314OrbitSource (Orbit First Root Touch invariant touched first)
open Row314CommonRank (parent Below)
open Row314CriticalTransfer (Valid Distinct Link)
open Row314CriticalOriginal (old)
open Row314RequestedPromotion (weight)
open Row314RequestedHead (Here)
open Row314PairedFrontier (Kept)
open Row314PhysicalRank (W)
open Row314SourcePrice (Ticket)
open Row314SparseForward (Four)
open Row314Ray40Price (buyer)
open Row314Ray40Contacts (X)
open OneFamilyChainEndToEnd (V)
open ThreeLowPairRank (Q)

set_option maxRecDepth 80000
set_option maxHeartbeats 28000000
set_option exponentiation.threshold 8192

variable {U T : ℕ → ℕ} {n z x e b h j k c m d a v t : ℕ}

structure Minimum (n z : ℕ) : Prop where
  gt : 1 < z
  mem : Orbit n z
  least : ∀ y, 0<y → Orbit n y → z≤y

theorem minimum (r : Root n) : ∃ z, Minimum n z := by
  classical
  have nz : ∃ y, 0<y ∧ Orbit n y := ⟨n,r.pos,Row314OrbitSource.self n⟩
  obtain ⟨p,mem⟩ := Nat.find_spec nz
  have ne : Nat.find nz≠1 := fun e => r.absent (e ▸ mem)
  exact ⟨Nat.find nz,by omega,mem,fun _ yp h => Nat.find_min' nz ⟨yp,h⟩⟩

theorem Minimum.compare (q : Minimum n z) (r : Root n) :
    z≤n ∧ 2*n≤3*z+1 := by
  refine ⟨q.least n r.pos (Row314OrbitSource.self _),?_⟩
  have zp := q.gt
  by_cases ky : OneFamilyRetainedSource.Keep z
  · have := r.least (by omega) ky q.mem
    omega
  have odd : z%2=1 := by
    by_contra no
    exact ky (.inl (by omega))
  have l := (invariant n z).mp q.mem
  rw [OneFamilyRetainedSource.step_odd odd] at l
  have := r.least (by omega) (.inr (.inl (by omega))) l
  omega

/-- The matched price is an upper bound for the first crossing of
one given ordinary component. -/
theorem ceiling (p : First U n b) (q : First T n d) (link : Link U b T e) :
    T d≤T e := by
  by_contra no
  have all : ∀ y, 0<y → y%9=1 → T y≤T e → Q (Orbit n) y :=
    fun y yp v le => q.below y yp v (le.trans_lt (by omega))
  exact p.fails (link.reached _ (invariant n) p.below all)

theorem inversion (p : First U n b) (q : First T n d) (link : Link U b T e)
    (other : Link U x T d) (su : Distinct U) (st : Distinct T) :
    (d=e ∧ b=x) ∨ (T d<T e ∧ U b<U x) := by
  by_cases eq : d=e
  · subst d
    exact .inl ⟨rfl,link.flip.unique other.flip su⟩
  have ne : b≠x := by
    intro same
    subst x
    exact eq (other.unique link st)
  exact .inr ⟨lt_of_le_of_ne (ceiling p q link) (fun a => eq (st q.active link.flip.active a)),
    lt_of_le_of_ne (ceiling q p other.flip) (fun a => ne (su p.active other.active a))⟩

def Window (n z a v : ℕ) : Prop :=
  (0<a ∧ a%48=41 ∧ a≤4096*z ∧ z≤64*a-1 ∧
    (∀ u, 0<u → Row314FourFortyOne.rank u < Row314FourFortyOne.rank a → Four (Orbit n) u) ∧
    ¬Four (Orbit n) a) ∧
  (0<v ∧ v%48=25 ∧ v≤4096*z ∧ z≤64*v-1 ∧
    (∀ u, 0<u → Row314FourTwentyFive.rank u < Row314FourTwentyFive.rank v → Four (Orbit n) u) ∧
    ¬Four (Orbit n) v)

structure Case (n z h j c m k d b e a v : ℕ) : Prop where
  root : Root n
  least : Minimum n z
  kept : Kept h j c m
  pair : Here h j c m
  original : First old n (parent h)
  revised : First weight n (parent k)
  paper : First V n d
  small : First W n b
  ticket : Ticket n e
  fails : ¬Q (Orbit n) e
  windows : Window n z a v

theorem force (r : Root n) :
    ∃ z h j c m k d b e a v, Case n z h j c m k d b e a v := by
  obtain ⟨z,l⟩ := minimum r
  obtain ⟨u,p⟩ := first old r
  obtain ⟨h,rfl,_⟩ := Row314CriticalHead.guards p.active
  obtain ⟨j,c,m,s,f⟩ := Row314RequestedHead.from_old p.active
  obtain ⟨y,q⟩ := first weight r
  obtain ⟨k,rfl,_⟩ := Row314RequestMatch.partner q.active
  obtain ⟨d,w⟩ := first V r
  obtain ⟨b,g⟩ := first W r
  obtain ⟨e,tk,fail⟩ := Row314SourcePrice.obligation (invariant n) r.minimum
  obtain ⟨a,A⟩ := Row314FourFortyOne.obstruction (invariant n) l.gt l.mem l.least
  obtain ⟨v,B⟩ := Row314FourTwentyFive.obstruction (invariant n) l.gt l.mem l.least
  exact ⟨z,h,j,c,m,k,d,b,e,a,v,r,l,Row314PairedFrontier.keep s f,f,p,q,w,g,tk,fail,A,B⟩

variable (s : Case n z h j c m k d b e a v)
include s

theorem Case.contacts :
    Touch n (parent h) ∧ Touch n (parent k) ∧ Touch n d ∧ Touch n b ∧ Touch n e :=
  ⟨touched s.original.fails,touched s.revised.fails,touched s.paper.fails,
    touched s.small.fails,touched s.fails⟩

theorem Case.prices :
    d≤e ∧ e<196609*n ∧ b<4096*z ∧ weight (parent k)≤weight (parent j) ∧
    (k=j → d≤c) := by
  have low := ceiling s.original s.revised s.pair.old
  obtain ⟨ep,row,lt,_⟩ := Row314SourceContact.data s.ticket.1
  have ok := (Row314SourcePrice.retains ⟨n,s.ticket⟩).2.2
  have vd := (Row314SparseIntersection.on_sparse s.paper.active).2
  have ve : V e=e := TriplingOneFamilySparseRequests.rank_at_sparse ok
  have deb := s.paper.cheapest (d:=e) ⟨ep,by omega⟩ s.fails
  rw [vd,ve] at deb
  have wb := (Row314PhysicalRank.active s.small.active).2.1
  have small : b<4096*z := by
    by_contra no
    have pos := s.least.gt
    exact s.root.absent ((Row314PhysicalRank.interval (invariant n) s.small.below
      (n:=z) (by omega) (by omega)).mp s.least.mem)
  refine ⟨deb,lt,small,low,?_⟩
  intro same
  subst k
  have link := s.pair.old
  have f : First (Row314SparseIntersection.unionCost old (parent h) weight (parent j))
      n (parent h) := ⟨s.original.valid,(Row314SparseIntersection.both link).mpr
        ⟨s.original.below,s.revised.below⟩,s.original.fails⟩
  exact vd.symm.le.trans ((ceiling f s.paper s.pair.last).trans_eq s.pair.sparse.2)

theorem Case.support :
    TriplingMersenneSupport.S d ∧ Row314PhysicalRank.S b ∧
    (b < d → ¬TriplingMersenneSupport.S b) ∧ (d < b → ¬Row314PhysicalRank.S d) := by
  obtain ⟨sd,vd⟩ := Row314SparseIntersection.on_sparse s.paper.active
  obtain ⟨sb,wb,_⟩ := Row314PhysicalRank.active s.small.active
  refine ⟨sd,sb,?_,?_⟩
  · intro lt mem
    have vb : V b=b := TriplingOneFamilySparseRequests.rank_at_sparse mem
    have h := s.paper.cheapest s.small.valid s.small.fails
    omega
  intro lt mem
  have wd := Row314PhysicalRank.inside mem
  have h := s.small.cheapest s.paper.valid s.paper.fails
  omega

abbrev Y := Row314Ray40Contacts.W

theorem Case.ray40 (addr : parent h=buyer t) :
    (Orbit n (X t) ∧ ¬Orbit n (Y t) ∧ 673*n<buyer t ∧ e<292*buyer t ∧ b<7*buyer t) ∨
    (Orbit n (Y t) ∧ ¬Orbit n (X t) ∧ 18183*n<buyer t ∧ e<11*buyer t ∧ 4*b<buyer t) := by
  have p := s.original
  rw [addr] at p
  have gap : ¬(Orbit n (X t) ↔ Orbit n (Y t)) := by
    intro hit
    apply p.fails
    apply (Row314Ray40Contacts.equivalent (invariant n) p.below).mpr
    rw [show 27*Row314Ray40Contacts.W t-145=X t by
      unfold Row314Ray40Contacts.W X; omega]
    exact hit
  obtain ⟨yp,lt,_,_,_,_⟩ := Row314Ray40Contacts.numbers t
  obtain ⟨_,fee,small,_⟩ := s.prices
  have le := (s.least.compare s.root).1
  by_cases x : Orbit n (X t)
  · have max := s.root.least (yp.trans lt) (.inr (.inl (by unfold X; omega))) x
    have mul : 196609*X t<292*buyer t := by unfold X buyer; omega
    have m : 673*X t<buyer t := by unfold X buyer; omega
    exact .inl ⟨x,fun y => gap (iff_of_true x y),by omega,by omega,by omega⟩
  have y : Orbit n (Y t) := by
    by_contra no
    exact gap (iff_of_false x no)
  have max := s.root.least yp (.inr (.inl (by unfold Row314Ray40Contacts.W; omega))) y
  have mul : 196609*Y t<11*buyer t := by unfold Y Row314Ray40Contacts.W buyer; omega
  have m : 18183*Y t<buyer t := by unfold Y Row314Ray40Contacts.W buyer; omega
  exact .inr ⟨y,x,by omega,by omega,by omega⟩

omit s in
theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ n z h j c m k d b e a v, Case n z h j c m k d b e a v →
      OneFamilyRetainedSource.Meet e := by
  refine Row314OrbitSource.no_roots_iff.trans ⟨?_,?_⟩
  · intro no n z h j c m k d b e a v s
    exact (no n s.root).elim
  intro pay n r
  obtain ⟨z,h,j,c,m,k,d,b,e,a,v,s⟩ := force r
  exact s.fails (OneFamilyRetainedSource.q_of_meet (invariant n) (pay _ _ _ _ _ _ _ _ _ _ _ _ s))

#print axioms minimum
#print axioms ceiling
#print axioms inversion
#print axioms force
#print axioms Case.contacts
#print axioms Case.prices
#print axioms Case.support
#print axioms Case.ray40
#print axioms open_steps_iff
end CollatzConjecture.Row314OrbitWallet
