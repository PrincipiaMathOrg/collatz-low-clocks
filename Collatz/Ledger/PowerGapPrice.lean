import Collatz.Ledger.PowerHeadJoint

/-!
# The last part of the ordinary interval at a gap of three

At a split with 32v+26 > 486z the first ordinary index is too late
for either short exit. The least-unit price has to use its upper
branch. A nontrivial redirect requires a home of residue 4 modulo 9.
-/
namespace CollatzConjecture.PowerGapPrice
open PowerHeadJoint (Bundle)
open PowerFirstRay (Split)
open PowerFirstCover (Gap gap one)
open PowerGapThree (High)
open PowerSixTariff (price index issued decode)
open PowerSixOrbit (Primitive middle head early core)
open PowerSixExit (out)
open PowerSixRedirect (route)
open PowerHeadRank (cost)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 94000
set_option maxHeartbeats 135000000

variable {H : ℕ → ℕ} {n c s d b v t u j x z : ℕ}

def Late (v z : ℕ) := 486*z < 32*v+26

theorem short (l : PowerSixOrder.Below ReachesOne v) (r : Late v z)
    (q : x%32=13) (a : x ≤ 18*z-1) : ReachesOne (early x) := by
  apply (PowerSixExit.steps invariant q).mpr
  apply PowerSixFunds.ones invariant one l (by omega)
  unfold out
  unfold Late at r
  omega

theorem orient (l : PowerSixOrder.Below ReachesOne v)
    (g : Gap j v u) (s : Split (gap j)) (r : Late v (25+243*j)) :
    j%8=6 ∧ High (25+243*j) ∧ ReachesOne (399+3888*j) ∧
      ¬ReachesOne (6*(399+3888*j)+1) := by
  let z:=25+243*j
  have a : 0<z := by unfold z;omega
  have k : ReachesOne (16*z-1) := by
    by_contra bad
    have h:=(g.1.2.2.1 bad).1
    unfold Late at r
    omega
  have w:=PowerFirstCover.failure s (x:=81*z-1) (y:=81*z-4)
    (fun _ i => PowerGapThree.buyer i j)
  have f : ¬ReachesOne (81*z-4) :=
    fun h => w ⟨(PowerGapThree.source invariant a).mp k,h⟩
  have h : High z ∧ (z%8=3 ∨ z%16=15) :=
    g.1.2.2.2.2 (by unfold Late at r;omega)
  have e : z%8=3 := by
    rcases h.2 with q|q
    · exact q
    have t:=short l r (x:=18*z-1) (by omega) le_rfl
    rw [show early (18*z-1)=81*z-4 by unfold early;omega] at t
    exact False.elim (f t)
  have y:=fun i => f ((PowerGapThree.high invariant a h.1).mpr i)
  rw [show 16*z-1=399+3888*j by unfold z;omega] at k y
  exact ⟨by unfold z at e;omega,h.1,k,y⟩

theorem exact_price (r : j%8=6) (q : High (25+243*j)) :
    price (399+3888*j)=81*(25+243*j)-4 := by
  have a : Primitive (399+3888*j) := by unfold Primitive;omega
  have w:=PowerSixQuote.shift (24+243*j)
  rw [show 16*(24+243*j)+15=399+3888*j by omega,PowerSixOrbit.unchanged a] at w
  have h : head (middle (18*(24+243*j)+17))%4=1 := by
    rw [show middle (18*(24+243*j)+17)=27*(25+243*j)-1 by unfold middle;omega]
    exact q
  rw [PowerSixQuote.strict (by omega) h w (by unfold early;omega)]
  unfold early
  omega

theorem no_redirect (l : PowerSixOrder.Below ReachesOne v) (r : Late v z)
    (o : Primitive u) (e : route.dest u=t) (p : ¬ReachesOne (6*t+1))
    (a : (u%16=5 ∧ u%4374≠3143) ∨ (u%128=47 ∧ u≤16*z-1)) : t=u := by
  have w:=route.same invariant o.1
  rw [e] at w
  have h : u%4374≠3143 := by
    intro y
    have b : u ≤ 16*z-1 := by omega
    apply p
    apply w.mpr
    apply (PowerSixReturn.push_two invariant y).mpr
    apply PowerSixFunds.ones invariant one l (by omega)
    unfold Late at r
    omega
  refine e.symm.trans ((PowerSixRedirect.fixed_iff o.1).mpr ?_)
  unfold PowerSixRedirect.Clear
  unfold Primitive at o
  omega

def Position (b u z : ℕ) :=
  (u%16=5 ∧ 3*u+1=4*b ∧ u<18*z-1) ∨
    (u%128=47 ∧ b%108=40 ∧ 27*(u+1)=16*(2*b+1) ∧ u≤16*z-1)

theorem positions (o : Primitive u) (a : x%16=5) (g : core x=u) (e : early x=6*b-1)
    (k : x ≤ 18*z-1) (r : Late v z) (l : v≤u) (q : z%8=3) :
    Position b u z := by
  unfold Late at r
  have p:=PowerSixQuote.positions g (by omega) (by omega)
  unfold early at e
  unfold Primitive at o
  unfold Position
  rcases p with w|w|w
  · left;omega
  · right;omega
  omega

def Pinned (b v t u j : ℕ) :=
  let z:=25+243*j
  j%8=6 ∧ High z ∧ ReachesOne (399+3888*j) ∧ ¬ReachesOne (6*(399+3888*j)+1) ∧
  cost b=6*b-1 ∧ b%12=4 ∧ Position b u z ∧
  (t=u ∨ (u%34992=25013 ∧ b%26244=18760 ∧ b%9=4)) ∧
  (b%9=1 → (b%72=28 ∨ b%72=64) ∧ u%16=5 ∧ t=u) ∧
  (v=399+3888*j → (v=u ∧ u=t ∧ 2*b+1=27*z ∧ b%108=40) ∨
    (v<u ∧ u%16=5 ∧ 3*u+1=4*b ∧ 8*(u+1)<9*(v+1) ∧ price u < price v))

theorem pin (a : Bundle H n c s d b v t u) (n' : ¬ReachesOne (6*t+1))
    (s' : Split (gap j)) (r : Late v (25+243*j)) : Pinned b v t u j := by
  have g:=a.gaps j s'
  have o:=a.previous.previous.pair
  have l:=o.ordinary
  obtain ⟨i,h,w,y⟩:=orient l g s' r
  have f:=g.1.2.1
  have ord:=o.order
  have ct:=a.equal
  have bc:=a.due.1
  have cheap : price u < 6*u+1 := by unfold Late at r;omega
  obtain ⟨d',head',eq⟩:=(issued u).resolve_left cheap.ne
  obtain ⟨res,pr⟩:=decode d'
  have hi : cost b=6*b-1 := by rcases a.mode with q|q <;> have:=q.1 <;> omega
  have size : index (price u) ≤ 18*(25+243*j)-1 := by unfold early at pr;omega
  have h5 : index (price u)%16=5 := by
    by_contra z
    have h13:=PowerSixExit.orient (by omega) head'
    have e:=short l r h13 size
    rw [←pr] at e
    have k:=route.same invariant o.primitive.1
    rw [a.previous.index] at k
    exact n' (k.mpr ((PowerSixTariff.label invariant u).mp e))
  have p:=positions o.primitive h5 eq (pr.symm.trans (ct.symm.trans hi)) size r ord (by omega)
  have v12 : b%12=4 := by unfold early at pr;omega
  have q : t=u ∨ (u%34992=25013 ∧ b%26244=18760 ∧ b%9=4) := by
    by_cases t' : u%16=5 ∧ u%4374=3143
    · right
      rcases p with e|e <;> omega
    left
    apply no_redirect l r o.primitive a.previous.index n'
    rcases p with e|e <;> omega
  refine ⟨i,h,w,y,hi,v12,p,q,?_,?_⟩
  · intro on
    rcases p with e|e <;> omega
  intro z
  have goal:=exact_price i h
  rw [←z] at goal
  rcases o.change with e|e
  · left
    have lo:=a.previous.order
    rw [e] at goal
    have ab : 2*b+1=27*(25+243*j) := by omega
    exact ⟨e,by omega,ab,by omega⟩
  right
  have pay:=e.1
  rcases p with p|p <;> omega

#print axioms pin
#print axioms short
#print axioms orient
#print axioms exact_price
#print axioms no_redirect
#print axioms positions
end CollatzConjecture.PowerGapPrice
