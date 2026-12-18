import Collatz.Ledger.PowerHeadRank

/-!
# The exact first positive price of an original comparison

High prices use 4b−1. The low price usually stays at 2b−1.
On 16 modulo 54 a three-step antecedent is a smaller multiple
of three. That antecedent matters at the positive minimum even
though it cannot be used at the unit minimum.
-/
namespace CollatzConjecture.PowerNaturalRank
open PowerPairTransfer (Inv)
open PowerSixBand (First first)
open PowerSixOrbit (head)
open PowerSixShort (turn)
open PowerHeadRank (cost)
open PowerFirstCover (one at_one)
open PowerFirstRay (Split)
open PowerSixTriple (lift hit)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 86000
set_option maxHeartbeats 127000000

variable {P : ℕ → Prop} {a b c k m x : ℕ}

def price (b : ℕ) :=
  if head b%4=1 then
    if b%54=16 then (16*b-13)/9 else 2*b-1
  else 4*b-1

theorem sizes (p : 0<b) : b ≤ price b ∧ price b ≤ cost b ∧
    2*cost b ≤ 3*price b+1 ∧ price b ≤ 4*b-1 := by
  unfold price cost
  split_ifs <;> omega

theorem prior (r : b%6=4) : b < price b := by
  unfold price
  split_ifs <;> omega

theorem injective (r : b%6=4) (s : c%6=4) (e : price b=price c) : b=c := by
  unfold price at e
  split_ifs at e <;> omega

theorem four (inv : Inv P) (p : 0<b) : P (4*b-1) ↔ P (9*b-1) := by
  have w:=lift inv (show 0 < 2*b by omega)
  rw [show 2*(2*b)=4*b by omega,show 3*(2*b)=2*(3*b) by omega] at w
  have t:=lift inv (show 0 < 3*b by omega)
  rw [show 3*(3*b)=9*b by omega] at t
  exact w.trans t

theorem special (inv : Inv P) (r : b%54=16) : P ((16*b-13)/9) ↔ P (2*b-1) := by
  have w:=PowerSixReturn.return_three inv (y:=(b-1)/3) (by omega)
  rwa [show PowerSixReturn.back ((b-1)/3)=(16*b-13)/9 by
        unfold PowerSixReturn.back;omega,
    show 6*((b-1)/3)+1=2*b-1 by omega] at w

theorem short (inv : Inv P) (p : 0<b) (r : head b%4≠1) :
    P (2*b-1) ↔ P (b-1) := by
  have h:=PowerSixOrbit.odd p
  have a:=PowerSixOrbit.reduce inv p (show 0<2 by decide)
  have d:=PowerSixOrbit.reduce inv p (show 0<1 by decide)
  rw [one_mul,one_mul] at d
  exact a.trans ((lift inv (by omega)).trans
    ((hit inv (x:=head b) (by omega)).symm.trans d.symm))

theorem target (inv : Inv P) (p : 0<b) : P (price b) ↔ P (9*b-1) := by
  unfold price
  split
  · rename_i h
    have l:=PowerHeadRank.low inv p h
    split
    · exact (special inv ‹_›).trans l
    exact l
  exact four inv p

theorem call (inv : Inv P) (p : 0<b) : Q P b ↔ (P b ↔ P (price b)) :=
  iff_congr Iff.rfl (target inv p).symm

theorem direct (inv : Inv P) (f : First P (2*b-1)) (r : b%6=4) :
    head b%4=1 ∧ b%54≠16 ∧ price b=2*b-1 := by
  have a : head b%4=1 := by
    by_contra h
    exact f.missing ((short inv (by omega) h).mpr
      (f.earlier _ (by omega) (by omega)))
  have s : b%54≠16 := by
    intro w
    exact f.missing ((special inv w).mp (f.earlier _ (by omega) (by omega)))
  exact ⟨a,s,by rw [price,ite_eq_left a,ite_eq_right s]⟩

theorem upper (inv : Inv P) (f : First P (4*b-1)) (r : b%3=1) :
    head b%4=3 ∧ price b=4*b-1 := by
  have o:=PowerSixOrbit.odd (a:=b) (by omega)
  have a : head b%4≠1 := by
    intro h
    exact f.missing ((four inv (by omega)).mpr
      ((PowerHeadRank.low inv (by omega) h).mp (f.earlier _ (by omega) (by omega))))
  exact ⟨by omega,by rw [price,ite_eq_right a]⟩

theorem odd_home (inv : Inv P) (f : First P (4*b-1)) (r : b%3=1) (o : b%2=1) :
    b%24=7 ∧ ∃ c, c%54=16 ∧ 4*c=9*b+1 ∧ head c%4=1 ∧ price c=4*b-1 := by
  have a:=(upper inv f r).1
  have y : b%4=3 := by rw [head,dite_eq_right (by omega)] at a;exact a
  let c:=(9*b+1)/4
  have z : 4*c=9*b+1 := by unfold c;omega
  have p : 0 < c := by omega
  have w:=four inv (b:=b) (by omega)
  rw [show 9*b-1=2*(2*c-1) by omega] at w
  have g:=w.trans (PowerBoundaryQuartet.halves inv _)
  have h : c%2=0 := by
    by_contra bad
    exact f.missing (g.mpr ((PowerSixFunds.quarter inv (by omega)).mpr
      (f.earlier _ (by omega) (by omega))))
  have l : head c%4=1 := by
    by_contra t
    exact f.missing (g.mpr ((short inv p t).mpr (f.earlier _ (by omega) (by omega))))
  have d : c%54=16 := by omega
  exact ⟨by omega,c,d,z,l,by rw [price,ite_eq_left l,ite_eq_left d];omega⟩

theorem location (inv : Inv P) (f : First P m) :
    ∃! b, b%6=4 ∧ price b=m := by
  suffices h : ∃ b, b%6=4 ∧ price b=m by
    obtain ⟨b,r,t⟩:=h
    exact ⟨b,⟨r,t⟩,fun _ q => injective q.1 r (q.2.trans t.symm)⟩
  rcases PowerSixShort.shape inv f with h|h
  · obtain ⟨b,rfl⟩ : ∃ b, m=4*b-1 := ⟨(m+1)/4,by omega⟩
    by_cases o : b%2=1
    · obtain ⟨_,c,r,_,_,e⟩:=odd_home inv f (by omega) o
      exact ⟨c,by omega,e⟩
    exact ⟨b,by omega,(upper inv f (by omega)).2⟩
  obtain ⟨b,rfl⟩ : ∃ b, m=2*b-1 := ⟨(m+1)/2,by omega⟩
  exact ⟨b,by omega,(direct inv f (by omega)).2.2⟩

theorem missing (inv : Inv P) (f : First P (price b)) (r : b%6=4) :
    P b ∧ ¬Q P b := by
  have y:=f.earlier b (by omega) (prior r)
  exact ⟨y,fun q => f.missing (((call inv (by omega)).mp q).mp y)⟩

theorem home (inv : Inv P) (f : First P m) :
    ∃! b, b%6=4 ∧ price b=m ∧ ¬Q P b := by
  obtain ⟨b,⟨r,e⟩,u⟩:=location inv f
  subst m
  exact ⟨b,⟨r,rfl,(missing inv f r).2⟩,fun _ q => u _ ⟨q.1,q.2.1⟩⟩

def Earlier (P : ℕ → Prop) (k : ℕ) :=
  ∀ b, b%6=4 → price b < k → Q P b

def Interval (P : ℕ → Prop) (k : ℕ) :=
  ∀ x, 0<x → x<k → (P x ↔ P 1)

theorem paid (inv : Inv P) (l : Interval P k) (p : 0<b) (h : price b < k) :
    Q P b := by
  have w:=(sizes p).1
  exact (call inv p).mpr ((l _ p (by omega)).trans (l _ (by omega) h).symm)

theorem earlier_iff (inv : Inv P) (k : ℕ) : Earlier P k ↔ Interval P k := by
  refine ⟨?_,fun l _ r h => paid inv l (by omega) h⟩
  intro l x p h
  by_contra z
  let A:=fun y => (P y ↔ P 1)
  have i : PowerPairTransfer.Inv A := fun y => iff_congr (inv y) Iff.rfl
  obtain ⟨m,t,f⟩:=first (P:=A) Iff.rfl p z
  obtain ⟨b,⟨r,e⟩,_⟩:=location i f
  subst m
  have a : P b ↔ P 1 := f.earlier _ (by omega) (prior r)
  have g:=(call inv (b:=b) (by omega)).mp (l b r (by omega))
  exact f.missing (g.symm.trans a)

theorem exact_failure (inv : Inv P) (at1 : P 1) (r : b%6=4) :
    Earlier P (price b) ∧ ¬Q P b ↔ First P (price b) := by
  rw [earlier_iff inv]
  refine ⟨?_,fun f => ⟨fun _ p t => iff_of_true (f.earlier _ p t) at1,(missing inv f r).2⟩⟩
  rintro ⟨l,g⟩
  have h:=prior r
  exact ⟨by omega,fun x => g ((call inv (by omega)).mpr
    ((l _ (by omega) h).trans (iff_of_true x at1).symm)),fun _ p t => (l _ p t).mpr at1⟩

theorem globally (f : First ReachesOne m) (inv : Inv P) : Interval P m :=
  fun _ p t => at_one inv (f.earlier _ p t)

theorem floor (f : First ReachesOne m) (p : 0<b) (s : Split b) :
    m ≤ price b := by
  obtain ⟨P,i,g⟩:=s
  exact le_of_not_gt (fun h => g (paid i (globally f i) p h))

theorem original (f : First ReachesOne (price b)) (r : b%6=4) (q : b%9=1) :
    PowerFirstRay.First price b := by
  refine ⟨⟨by omega,q⟩,⟨ReachesOne,invariant,(missing invariant f r).2⟩,?_⟩
  intro P inv c p _ t
  exact paid inv (globally f inv) p t

theorem natural (f : First ReachesOne (price b)) (r : b%6=4) (q : b%9=1)
    (e : price b=4*b-1) : PowerFirstRay.First id b := by
  have k:=original f r q
  refine ⟨k.valid,k.split,?_⟩
  intro P inv c p _ t
  change c<b at t
  have u:=(sizes p).2.2.2
  exact paid inv (globally f inv) p (by omega)

def Due (b : ℕ) :=
  b%6=4 ∧ ∀ P, PowerPairTransfer.Inv P → Earlier P (price b)

theorem due (f : First ReachesOne (price b)) (r : b%6=4) : Due b :=
  ⟨r,fun _ i => (earlier_iff i _).mpr (globally f i)⟩

theorem forced (p : 0<x) (z : ¬ReachesOne x) :
    ∃ b, Due b ∧ ¬Q ReachesOne b ∧ price b≤x := by
  obtain ⟨m,t,f⟩:=first one p z
  obtain ⟨b,⟨r,e,g⟩,_⟩:=home invariant f
  subst m
  exact ⟨b,due f r,g,t⟩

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

#print axioms sizes
#print axioms prior
#print axioms injective
#print axioms four
#print axioms special
#print axioms short
#print axioms target
#print axioms call
#print axioms direct
#print axioms upper
#print axioms odd_home
#print axioms location
#print axioms missing
#print axioms home
#print axioms paid
#print axioms earlier_iff
#print axioms exact_failure
#print axioms globally
#print axioms floor
#print axioms original
#print axioms natural
#print axioms due
#print axioms forced
#print axioms open_steps_iff
end CollatzConjecture.PowerNaturalRank
