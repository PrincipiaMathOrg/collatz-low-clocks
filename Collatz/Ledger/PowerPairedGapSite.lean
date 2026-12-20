import Collatz.Ledger.PowerPairedKudeba

/-!
# The least positive contact at a retained S46 site

All hypotheses of PowerPairedLists.joint_iff are retained. If a single
affordable B fails in the proof tree, then the least index of any Goal
meeting, the least missing B and the reversed left index are identical.
No ordinary contact at the supplied failure is assumed.
-/
namespace CollatzConjecture.PowerPairedGaps
open PowerCofactorJoins (A B left right turn)
open PowerPairedContact (Frame Located Remaining Contact)
open PowerPairedThird (Tree inv early minfail)
open PowerPairedLists (Prices Cross Goal)
open PowerAdjacentRules (Slot)
open PowerAdjacentRoom (Anchor Balance)
open PowerPhaseBoundary (Demand)
open PowerTwinPrice (Site Buy)
open PowerSquareFirst (Limit)
open PowerInterior (Residual)
open PowerLeftRay (iterate)
open PowerTradedPrice (factor)
open Row314CriticalTransfer (Inv)

set_option maxHeartbeats 6500000
set_option maxRecDepth 64000

structure Data where
  d : ℕ
  b : ℕ
  a : ℕ
  y : ℕ
  x : ℕ
  z : ℕ
  h : ℕ
  r : ℕ
  k : ℕ
  l : ℕ
  j : ℕ
  t : Slot → ℕ
  m : ℕ
  w : ℕ
  u : ℕ
  c : ℕ
  e : ℕ
  f : ℕ

abbrev Data.P (s : Data) := Tree s.d s.b s.a s.x s.z s.m s.t s.w s.u s.c s.e s.f
abbrev Data.G (s : Data) := Goal s.x s.z s.m s.y s.t s.w s.u s.c s.e s.f
abbrev Data.C (s : Data) := Price s.d s.m

structure U (s : Data) : Prop where
  demand : Demand s.d
  site : Site s.d s.b s.a s.y s.x s.z s.h s.r s.k s.l s.j
  lim : Limit s.d s.b s.a s.x s.z s.h s.r s.k s.l
  anchor : Anchor s.d s.b s.a s.y s.x s.z s.t s.m
  balance : Balance s.d s.b s.a s.x s.z s.m s.t
  residual : Residual s.x s.z s.m s.t
  up : s.x≤203*s.m
  down : s.z≤769*s.m
  prices : Prices s.m s.x s.t s.w s.u s.c s.e s.f
  unpaid : ¬Buy s.d s.b s.a s.x s.z s.r s.k s.j
  blocked : ¬Cross s.d s.b s.a s.y s.x s.z s.m s.t s.w s.u s.c s.e s.f

def Common (x y : ℕ) := ∃ i j, shortcutStep^[i] x=shortcutStep^[j] y

def Arrives (s : Data) (p : ℕ) := ∃ n, s.G n ∧ Common n (B p)

def Affordable (s : Data) := ∃ p, Arrives s p ∧ s.C p

structure Reverse (s : Data) (q : ℕ) : Prop where
  price : s.C q
  buyer : s.d=left q
  direction : s.a=9*s.d-1 ∧ s.y=s.d

variable {s : Data} {n x y p q k : ℕ} {P : ℕ → Prop}

theorem Common.labels (r : Common x y) (i : Inv P) : P x ↔ P y := by
  obtain ⟨a,b,c⟩:=r
  rw [iterate i a x,iterate i b y,c]

theorem Common.stable (x : ℕ) : Inv (fun y => Common y x) := by
  intro y
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨a,b+1,by rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',
      c,Function.iterate_succ_apply']⟩
  rintro ⟨a,b,c⟩
  exact ⟨a+1,b,by rw [Function.iterate_succ_apply,c]⟩

theorem common_of_labels (r : ∀ P : ℕ → Prop, Inv P → (P x ↔ P y)) :
    Common x y :=
  (r _ (Common.stable y)).mpr ⟨0,0,rfl⟩

theorem U.hi (u : U s) : 1<s.m := by have := u.anchor.price.high; omega
theorem U.frame (u : U s) : Frame s.P s.d s.b s.m :=
  PowerPairedContact.frame u.site u.hi u.blocked

theorem U.bad (u : U s) (o : s.G n) : ¬s.P n := fun h => u.blocked ⟨n,o,h⟩

theorem U.missing (u : U s) (a : Arrives s p) : ¬s.P (B p) := by
  obtain ⟨n,o,c⟩:=a
  exact fun z => u.bad o ((c.labels u.frame.inv).mpr z)

theorem Reverse.arrives (r : Reverse s q) : Arrives s q := by
  refine ⟨s.y,.inr (.inl rfl),?_⟩
  rw [r.direction.2,r.buyer]
  exact common_of_labels fun _ i => PowerPairedContact.lower i r.price.pos

structure Pinned (s : Data) (q : ℕ) : Prop extends Reverse s q where
  located : Located s.P s.d s.b q q
  remaining : Remaining s.d s.b s.a s.y s.m s.w q q
  first : ∀ p, 0<p → Arrives s p → q≤p

theorem U.locate (u : U s) (c : s.C p) (a : ¬s.P (B p)) :
    ∃ q, q≤p ∧ Pinned s q := by
  have cp:=c.small
  have o:=c.pos
  obtain ⟨q,l⟩:=u.frame.locate o (by unfold A; omega) c.right a
  have l₀ : Located s.P s.d s.b q q :=
    ⟨l.buyer,l.pos,le_rfl,l.low,l.bad,l.before,l.other⟩
  have g:=l₀.reduce u.site u.hi u.blocked
  refine ⟨q,l.upper,⟨⟨c.down l.pos l.upper,l.buyer,g.direction⟩,l₀,g,?_⟩⟩
  intro r h y
  exact le_of_not_gt (fun b => u.missing y (l.before _ h b))

theorem U.pin (u : U s) (r : Reverse s q) : Pinned s q := by
  obtain ⟨v,_,h⟩:=u.locate r.price (u.missing r.arrives)
  have a:=r.buyer.symm.trans h.buyer
  have b:=r.price.pos
  have c:=h.price.pos
  unfold left at a
  rwa [show q=v by omega]

theorem U.affordable_iff (u : U s) :
    Affordable s ↔ ∃ p, s.C p ∧ ¬s.P (B p) := by
  constructor
  · rintro ⟨p,w,c⟩
    exact ⟨p,c,u.missing w⟩
  rintro ⟨p,c,h⟩
  obtain ⟨q,_,r⟩:=u.locate c h
  exact ⟨q,r.toReverse.arrives,r.price⟩

theorem U.pinned_iff (u : U s) : Affordable s ↔ ∃ q, Pinned s q := by
  constructor
  · intro h
    obtain ⟨p,c,w⟩:=u.affordable_iff.mp h
    obtain ⟨q,_,r⟩:=u.locate c w
    exact ⟨q,r⟩
  rintro ⟨q,w⟩
  exact ⟨q,w.toReverse.arrives,w.price⟩

theorem U.from_bad (u : U s) (b : ¬s.P x) (r : Land x k p) (c : s.C p) :
    ∃ q, q≤p ∧ Pinned s q :=
  u.locate c (fun z => b ((r.labels u.frame.inv).mp z))

theorem Pinned.minimum (r : Pinned s q) (o : 0<p) (b : ¬s.P (B p)) : q≤p :=
  le_of_not_gt fun h => b (r.located.before p o h)

theorem Pinned.cost (r : Pinned s q) (u : U s) (b : ¬s.P x) (g : Land x k p) :
    3^42*q ≤ 2^k*x+5 := by
  have := r.minimum g.pos (fun z => b ((g.labels u.frame.inv).mp z))
  unfold Land at g
  omega

#print axioms Common.labels
#print axioms Common.stable
#print axioms common_of_labels
#print axioms U.frame
#print axioms U.bad
#print axioms U.missing
#print axioms Reverse.arrives
#print axioms U.locate
#print axioms U.pin
#print axioms U.affordable_iff
#print axioms U.pinned_iff
#print axioms U.from_bad
#print axioms Pinned.minimum
#print axioms Pinned.cost
end CollatzConjecture.PowerPairedGaps
