import Collatz.Ledger.PowerTwoFiftySixthFirst

/-!
# A smaller budget on the quarter of the equal-slope gap

For every split, irrespective of its price in the outer rank,
the two possible source labels put a cap on the first failures.
In the final band only an odd 5 mod 18 index survives.
-/
namespace CollatzConjecture.PowerQuarterGap
open PowerFirstCover (one gap Gap)
open PowerFirstRay (Split)
open PowerSixOrder (Below)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
open PowerOddExit (Same Edge row jump)
open PowerSixOrbit (head)
open PowerGapThree (High)
open PowerSixTariff (price)
open PowerPairTransfer (Inv)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 120000
set_option maxHeartbeats 1500000

variable {P : ℕ → Prop} {H : ℕ → ℕ} {z x y v u a b r i k n c s d t j p q : ℕ}

def origin (k : ℕ) := 25+972*k
def target (z : ℕ) := (81*z-5)/8

theorem low (a : z%8=1) : ¬High z := by
  unfold High
  rw [head,dite_eq_left (by omega),head,dite_eq_right (by omega)]
  omega

theorem upper (inv : Inv P) (h : z%8=5) :
    P (81*z-4) ↔ P (6*target z+1) := by
  exact (turn inv (x:=81*z-4) (y:=2*(6*target z+1))
    (by omega) (by unfold target;omega)).trans (halves inv _)

theorem forward (inv : Inv P) (a : y%16=7) :
    P (6*y+1) ↔ P ((81*y+25)/16) := by
  have h:=turn inv (x:=6*y+1) (y:=9*y+2) (by omega) (by omega)
  have g:=turn inv (x:=9*y+2) (y:=2*((27*y+7)/4)) (by omega) (by omega)
  have w:=turn inv (x:=(27*y+7)/4) (y:=2*((81*y+25)/16)) (by omega) (by omega)
  exact h.trans (g.trans ((halves inv _).trans (w.trans (halves inv _))))

theorem least (l : Below ReachesOne v) (no : ¬ReachesOne (6*y+1))
    (s : Same y x) : v≤x := by
  by_contra! e
  exact no ((s _ invariant).mpr (PowerSixFunds.ones invariant one l (by omega) (by omega)))

theorem shifted (l : Below ReachesOne v) (no : ¬ReachesOne (6*y+1))
    (h : 8*y+5=81*z) (g : 9*z≤v) (q : k≤3) (a : ℕ) : y≠row k a := by
  intro t
  have l':=least l no (x:=jump^[k+1] a) (by rw [t];exact PowerOddExit.path k a)
  interval_cases k <;> norm_num [row,jump,Function.iterate_succ_apply] at t l' <;> omega

def Thin (y : ℕ) :=
  y%18=5 ∧ y%8≠3 ∧ y%16≠7 ∧ y%16≠9 ∧ y%32≠13 ∧
    y%128≠79 ∧ y%1024≠639 ∧ y%8192≠5119

theorem thin (l : Below ReachesOne v) (no : ¬ReachesOne (6*y+1))
    (h : 8*y+5=81*z) (g : 9*z≤v) : Thin y := by
  have e : y%2=1 := by
    by_contra bad
    have a:=turn invariant (x:=6*y+1) (y:=2*((18*y+4)/4)) (by omega) (by omega)
    exact no (a.mpr ((halves invariant _).mpr
      (PowerSixFunds.ones invariant one l (by omega) (by omega))))
  have clr : ∀ {k : ℕ}, k≤3 → ∀ a : ℕ, y≠row k a := fun {_} q a => shifted l no h g q a
  refine ⟨by omega,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a
    have w:=PowerOddExit.three (y/8)
    rw [show 8*(y/8)+3=y by omega] at w
    have b:=least l no w.2.2
    omega
  · intro a
    exact no ((forward invariant a).mpr
      (PowerSixFunds.ones invariant one l (by omega) (by omega)))
  · intro a
    exact clr (k:=0) (by decide) (y/16) (by unfold row;norm_num;omega)
  · intro a
    have b:=least l no (PowerOddExit.short a).2.2
    unfold PowerSixExit.out at b
    omega
  · intro a
    exact clr (k:=1) (by decide) (y/128) (by unfold row;norm_num;omega)
  · intro a
    exact clr (k:=2) (by decide) (y/1024) (by unfold row;norm_num;omega)
  intro a
  exact clr (k:=3) (by decide) (y/8192) (by unfold row;norm_num;omega)

def Right (v u r z : ℕ) :=
    z%8=5 ∧ ReachesOne (16*z-1) ∧ ¬ReachesOne (6*target z+1) ∧
    v≤target z ∧ price u≤6*target z+1 ∧ PowerNaturalRank.price r≤54*z-3

def Cases (v u r z : ℕ) :=
    (3*v≤16*z-1 ∧ price u≤24*z-1 ∧ PowerNaturalRank.price r≤16*z-1) ∨
    (z%8=1 ∧ 6*v+1≤27*z-2 ∧ price u≤27*z-2 ∧ PowerNaturalRank.price r≤27*z-2) ∨
    Right v u r z

def Cap (v u r k : ℕ) :=
  let z:=origin k
  Cases v u r z ∧ 8*v+5≤81*z ∧ 4*price u+11≤243*z ∧ PowerNaturalRank.price r≤54*z-3 ∧
    ¬PowerGapPrice.Late v z ∧
    (9*z≤v → k%4=3 ∧ Right v u r z ∧ Thin (target z))

theorem charge (h : PowerNaturalJoint.Required H n c s d b v t u a i j p q r)
    (no : ¬ReachesOne x) (g : 0<x) : PowerNaturalRank.price r≤x := by
  by_contra! bad
  exact no (h.firsts.2.1.earlier _ g bad)

theorem unit (h : PowerNaturalJoint.Required H n c s d b v t u a i j p q r)
    (no : ¬ReachesOne x) (g : 0<x) (o : x%3≠0) : price u≤x := by
  rw [←h.previous.previous.previous.equal]
  by_contra! bad
  exact no ((h.firsts.1.prior _ g o bad).mpr one)

theorem choices (h : PowerNaturalJoint.Required H n c s d b v t u a i j p q r)
    (sp : Split (gap (4*k))) : Cases v u r (origin k) := by
  have home:=h.previous.previous.previous
  have l:=home.earlier _ invariant
  have z : 0<origin k := by unfold origin;omega
  have source:=PowerGapThree.source invariant z
  have y:=(home.gaps (4*k) sp).1
  have e : 25+243*(4*k)=origin k := by unfold origin;omega
  rw [e] at y
  by_cases a : ReachesOne (16*origin k-1)
  · right
    have fail:=PowerFirstCover.failure sp (x:=81*origin k-1) (y:=81*origin k-4)
      (fun _ i => by rw [←e];exact PowerGapThree.buyer i (4*k))
    have m : ¬ReachesOne (81*origin k-4) := fun x => fail ⟨source.mp a,x⟩
    by_cases b : origin k%8=1
    · left
      have r : ¬ReachesOne (27*origin k-2) :=
        fun x => m ((PowerGapThree.low invariant z (low b)).mpr x)
      refine ⟨b,?_,unit h r (by omega) (by omega),charge h r (by omega)⟩
      by_contra! bad
      exact r (PowerSixFunds.ones invariant one l (by omega) bad)
    right
    have s : origin k%8=5 := by unfold origin at b ⊢;omega
    have n : ¬ReachesOne (6*target (origin k)+1) := fun a => m ((upper invariant s).mpr a)
    have o : ¬ReachesOne (54*origin k-3) := by
      rw [show 54*origin k-3=3*(18*origin k-1) by omega]
      exact fun x => m ((PowerGapThree.target invariant z).mp x)
    refine ⟨s,a,n,?_,unit h n (by omega) (by omega),charge h o (by omega)⟩
    by_contra! bad
    exact n (PowerSixFunds.ones invariant one l (by omega) (by omega))
  exact .inl ⟨(y.2.2.1 a).1,(y.2.2.1 a).2,charge h a (by omega)⟩

theorem amount (a : 0 < z) (g : Cases v u r z) :
    8*v+5≤81*z ∧ 4*price u+11≤243*z ∧ PowerNaturalRank.price r≤54*z-3 := by
  rcases g with p|p|p
  · omega
  · omega
  have j:=p.2.2.2
  unfold target at j
  omega

theorem last (a : 0 < z) (g : Cases v u r z) (b : 9*z≤v) : Right v u r z := by
  rcases g with p|p|p
  · omega
  · omega
  exact p

theorem index (c : 8*y+5=81*(25+972*k)) (j : y%18=5) : k%4=3 := by
  have b : 2*y+k=1+4*(126+4921*k) := by omega
  clear c
  generalize 126+4921*k=w at b
  omega

theorem collect (l : Below ReachesOne v) (g : Cases v u r (origin k)) :
    Cap v u r k := by
  have a : 0 < origin k := by unfold origin;omega
  have m:=amount a g
  refine ⟨g,m.1,m.2.1,m.2.2,?_,?_⟩
  · have x := m.1
    unfold PowerGapPrice.Late
    omega
  intro y
  have j:=last a g y
  have c : 8*target (origin k)+5=81*origin k := by
    have:=j.1
    unfold target
    omega
  have w:=thin l j.2.2.1 c y
  exact ⟨index c w.1,j,w⟩

theorem cap (h : PowerNaturalJoint.Required H n c s d b v t u a i j p q r)
    (sp : Split (gap (4*k))) : Cap v u r k :=
  collect (h.previous.previous.previous.earlier _ invariant) (choices h sp)

#print axioms amount
#print axioms last
#print axioms index
#print axioms collect
#print axioms low
#print axioms upper
#print axioms forward
#print axioms least
#print axioms shifted
#print axioms thin
#print axioms charge
#print axioms unit
#print axioms choices
#print axioms cap
end CollatzConjecture.PowerQuarterGap
