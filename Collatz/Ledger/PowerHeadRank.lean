import Collatz.Ledger.PowerFirstCover

/-!
# A physical Q rank for the first missing unit

Give b price 2b−1 or 6b−1 according to the odd part after replacing
twos by threes. At every cutoff, earlier physical comparisons on just
4 modulo 6 are equivalent to agreement at all earlier units.
-/
namespace CollatzConjecture.PowerHeadRank
open PowerPairTransfer (Inv)
open PowerSixOrbit (head middle)
open PowerSixAddress (gate)
open Row314UnitCore (First minimum)
open ThreeLowPairRank (Q)
open PowerFirstRay (Split)
open PowerFirstCover (one at_one)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 85000
set_option maxHeartbeats 122000000

variable {P : ℕ → Prop} {a b c k m x : ℕ}

def cost (b : ℕ) := if head b%4=1 then 2*b-1 else 6*b-1

theorem low (inv : Inv P) (p : 0 < b) (l : head b%4=1) :
    P (2*b-1) ↔ P (9*b-1) := by
  have a:=PowerSixOrbit.reduce inv p (show 0<2 by decide)
  have d:=PowerSixOrbit.reduce inv p (show 0<9 by decide)
  have e:=PowerSixTriple.lift inv (x:=head b) (by omega)
  have h:=PowerSixTriple.hit inv (x:=3*head b) (by omega)
  rw [show 3*(3*head b)=9*head b by omega] at h
  exact a.trans (e.trans (h.trans d.symm))

theorem target (inv : Inv P) (p : 0 < b) : P (cost b) ↔ P (9*b-1) := by
  unfold cost
  split
  · exact low inv p ‹_›
  exact PowerSixShort.turn inv (by omega) (by omega)

theorem call (inv : Inv P) (p : 0 < b) : Q P b ↔ (P b ↔ P (cost b)) :=
  iff_congr Iff.rfl (target inv p).symm

theorem size (p : 0 < b) : b≤cost b ∧ cost b≤6*b-1 := by
  unfold cost
  split <;> omega

theorem unit (r : b%3=1) : cost b%3≠0 := by
  unfold cost
  split <;> omega

theorem injective (r : b%3=1) (s : c%3=1) (e : cost b=cost c) : b=c := by
  unfold cost at e
  split_ifs at e <;> omega

theorem location (inv : Inv P) (f : First P m) :
    ∃! b, b%6=4 ∧ cost b=m := by
  obtain ⟨x,o,_,h⟩:=PowerSixAddress.index inv f
  have a : gate x%6=4 := by unfold gate;omega
  have r : head (middle x)=3*head (gate x) := by
    rw [show middle x=2*gate x by unfold gate middle;omega,
      head,dite_eq_left (by omega),show 2*gate x/2=gate x by omega]
  have odd:=PowerSixOrbit.odd (a:=gate x) (by omega)
  have t : cost (gate x)=m := by
    unfold cost
    rcases h with h|h <;> split <;> omega
  exact ⟨_,⟨a,t⟩,fun _ q => injective (by have:=q.1;omega) (by omega) (q.2.trans t.symm)⟩

theorem missing (inv : Inv P) (f : First P (cost b)) (r : b%3=1) :
    b%6=4 ∧ (P b ↔ P 1) ∧ ¬Q P b := by
  obtain ⟨c,⟨s,e⟩,_⟩:=location inv f
  have a:=injective (by omega : c%3=1) r e
  have l:=f.prior b (by omega) (by omega) (by unfold cost;split <;> omega)
  exact ⟨by omega,l,fun q => f.differs (((call inv (by omega)).mp q).symm.trans l)⟩

theorem home (inv : Inv P) (f : First P m) :
    ∃! b, b%6=4 ∧ cost b=m ∧ ¬Q P b := by
  obtain ⟨b,⟨r,e⟩,k⟩:=location inv f
  subst m
  exact ⟨b,⟨r,rfl,(missing inv f (by omega)).2.2⟩,fun _ q => k _ ⟨q.1,q.2.1⟩⟩

def Earlier (P : ℕ → Prop) (k : ℕ) :=
  ∀ b, b%6=4 → cost b < k → Q P b

def Units (P : ℕ → Prop) (k : ℕ) :=
  ∀ x, 0 < x → x%3≠0 → x < k → (P x ↔ P 1)

theorem paid (inv : Inv P) (l : Units P k) (r : b%3=1) (h : cost b < k) : Q P b :=
  (call inv (by omega)).mpr
    ((l _ (by omega) (by omega) ((size (by omega : 0<b)).1.trans_lt h)).trans
      (l _ (by have:=(size (by omega : 0<b)).1;omega) (unit r) h).symm)

theorem earlier_iff (inv : Inv P) (k : ℕ) : Earlier P k ↔ Units P k := by
  refine ⟨?_,fun l _ r h => paid inv l (by omega) h⟩
  intro l x p r h
  by_contra z
  obtain ⟨m,t,f⟩:=minimum p r z
  obtain ⟨b,⟨a,e,g⟩,_⟩:=home inv f
  exact g (l b a (by omega))

theorem exact_failure (inv : Inv P) (r : b%3=1) :
    Earlier P (cost b) ∧ ¬Q P b ↔ First P (cost b) := by
  rw [earlier_iff inv]
  refine ⟨?_,fun f => ⟨f.prior,(missing inv f r).2.2⟩⟩
  rintro ⟨l,g⟩
  have h : ¬(P b ↔ P (cost b)) := fun z => g ((call inv (by omega)).mpr z)
  have d : b≠cost b := fun e => h (iff_of_eq (congrArg P e))
  have t:=lt_of_le_of_ne (size (by omega : 0 < b)).1 d
  exact ⟨by omega,unit r,fun q => h ((l _ (by omega) (by omega) t).trans q.symm),l⟩

theorem global_units (f : First ReachesOne m) (inv : Inv P) : Units P m :=
  fun _ p r t => at_one inv ((f.prior _ p r t).mpr one)

theorem floor (f : First ReachesOne m) (r : b%3=1) (s : Split b) :
    m ≤ cost b := by
  obtain ⟨P,i,g⟩:=s
  exact le_of_not_gt (fun h => g (paid i (global_units f i) r h))

theorem original (f : First ReachesOne (cost b)) (r : b%9=1) :
    PowerFirstRay.First cost b := by
  refine ⟨⟨by omega,r⟩,⟨ReachesOne,invariant,(missing invariant f (by omega)).2.2⟩,?_⟩
  intro P inv c _ v h
  exact paid inv (global_units f inv) (by omega) h

theorem natural (f : First ReachesOne (cost b)) (r : b%9=1) (q : cost b=6*b-1) :
    PowerFirstRay.First id b := by
  have h:=original f r
  refine ⟨h.valid,h.split,?_⟩
  intro P inv c p v t
  change c < b at t
  exact paid inv (global_units f inv) (by omega) ((size p).2.trans_lt (by omega))

theorem ten (r : b%72=10) : cost b=6*b-1 := by
  have g : head b%4=3 := by
    rw [head,dite_eq_left (by omega),head,dite_eq_right (by omega)]
    omega
  rw [cost,ite_eq_right (by omega)]

theorem forty_six (r : b%72=46) : cost b=2*b-1 := by
  have g : head b%4=1 := by
    rw [head,dite_eq_left (by omega),head,dite_eq_right (by omega)]
    omega
  rw [cost,ite_eq_left g]

theorem classes (f : First ReachesOne (cost b)) (r : b%9=1) :
    (cost b=2*b-1 ∧ (b%72=28 ∨ b%72=46 ∨ b%72=64)) ∨
    (cost b=6*b-1 ∧ (b%72=10 ∨ b%72=28 ∨ b%72=64) ∧ PowerFirstRay.First id b) := by
  have a:=(missing invariant f (by omega)).1
  by_cases q : cost b=2*b-1
  · have w : b%72≠10 := fun e => by have:=ten e;omega
    exact .inl ⟨q,by omega⟩
  have h : cost b=6*b-1 := by unfold cost at q ⊢;split_ifs at * <;> omega
  have w : b%72≠46 := fun e => q (forty_six e)
  exact .inr ⟨h,by omega,natural f r h⟩

def Due (b : ℕ) :=
  b%6=4 ∧ ∀ P, PowerPairTransfer.Inv P → Earlier P (cost b)

theorem due (f : First ReachesOne (cost b)) (r : b%3=1) : Due b :=
  ⟨(missing invariant f r).1,fun _ i => (earlier_iff i _).mpr (global_units f i)⟩

theorem forced (p : 0 < x) (n : ¬ReachesOne x) :
    ∃ b, Due b ∧ ¬Q ReachesOne b ∧ 2*cost b ≤ 3*x+1 := by
  obtain ⟨y,k,t,l,w⟩:=Row314UnitCore.lift_to_unit invariant p
  have z : ¬(ReachesOne y ↔ ReachesOne 1) := fun e => n (w.mpr (e.mpr one))
  obtain ⟨m,a,f⟩:=minimum k t z
  obtain ⟨b,⟨r,e,s⟩,_⟩:=home invariant f
  subst m
  exact ⟨b,due f (by omega),s,by omega⟩

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ b, Due b → Q ReachesOne b := by
  constructor
  · intro a b h
    have r:=h.1
    have c:=collatz_of_open_steps a.1 a.2
    exact iff_of_true (c _ (by omega)) (c _ (by omega))
  intro h
  apply open_steps_of_collatz
  intro x p
  by_contra z
  obtain ⟨b,g,t,_⟩:=forced p z
  exact t (h b g)

#print axioms due
#print axioms forced
#print axioms open_steps_iff
#print axioms low
#print axioms target
#print axioms call
#print axioms size
#print axioms unit
#print axioms injective
#print axioms location
#print axioms missing
#print axioms home
#print axioms paid
#print axioms earlier_iff
#print axioms exact_failure
#print axioms global_units
#print axioms floor
#print axioms original
#print axioms natural
#print axioms ten
#print axioms forty_six
#print axioms classes
end CollatzConjecture.PowerHeadRank
