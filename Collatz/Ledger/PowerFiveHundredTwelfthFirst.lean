import Collatz.Ledger.PowerFiveHundredTwelfthRank
import Collatz.Ledger.PowerQuarterGap
import Collatz.Ledger.PowerRayEscape

/-!
# The original first buyers on the quarter progression

Keep the previous global minimum and the actual ReachesOne minimum
at every level, including the Sparse minima and the unit price.
Every eligible common depth gives an obstruction at that price.
-/
namespace CollatzConjecture.PowerFiveHundredTwelfthFirst
open PowerFirstTrack (Site Step)
open PowerFirstRay (First Split Moved)
open PowerFirstCover (Gap gap one)
open PowerSixCallers (Bar barred)
open PowerOneTwentyEighthFirst (Early funds)
open PowerTwoFiftySixthFirst (small)
open PowerFiveHundredTwelfthRank (rank push Demand)
open Row314CriticalTransfer (Active)
open PowerSixGraph (Funds)
open ThreeLowPairRank (Q)
open PowerQuarterGap (Cap cap origin)
open PowerRayUniversal (Period)
open PowerRayEscape (Barrier)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 136000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 10000

variable {H : ℕ → ℕ} {n c s d b v t u a i j p q r w e f l m x y : ℕ}

abbrev old := PowerTwoFiftySixthFirst.line

def line (k : ℕ) := gap (4*k)

theorem address (k : ℕ) : line k=7570+294912*k := by unfold line gap;omega

theorem move (o : First PowerTwoFiftySixthRank.rank (old l)) (g : First rank (line x)) :
    (l=2*x ∨ (l%2=1 ∧ Moved push.plan (old l) (line x))) ∧
    line x < 2^81*old l := by
  rcases PowerFirstRay.successor (R:=push.plan) o g with eq|z
  · rw [address,show ∀ l, old l=7570+147456*l from PowerTwoFiftySixthFirst.address] at eq
    exact ⟨.inl (by omega),by rw [address,show ∀ l, old l=7570+147456*l from PowerTwoFiftySixthFirst.address];omega⟩
  have h : old l%294912=155026 := z.call.1
  rw [show ∀ l, old l=7570+147456*l from PowerTwoFiftySixthFirst.address] at h
  exact ⟨.inr ⟨by omega,z⟩,z.check.2.1⟩

theorem top : PowerHeightFloor.Back rank PowerOwnerRelease.price 722 := by
  have a : PowerHeightFloor.Back rank PowerTwoFiftySixthRank.rank 81 :=
    PowerActualFloor.ray push.plan _ rfl
  exact PowerHeightFloor.join a PowerTwoFiftySixthFirst.top

theorem positive {P : ℕ → Prop} (inv : PowerPairTransfer.Inv P) (k : ℕ) :
    Q P (line k) ↔
      (P (1+(505+19683*k)) ↔ P (1+3*(505+19683*k))) := by
  rw [address,PowerFiveHundredTwelfthRank.normalize inv]
  unfold PowerFiveHundredTwelfthRank.Test
  rw [show 1+(505+19683*k)=506+19683*k by omega,
    show 1+3*(505+19683*k)=1516+59049*k by omega]

structure Required (H : ℕ → ℕ) (n c s d b v t u a i j p q r w e f l m x y : ℕ) : Prop where
  previous : PowerTwoFiftySixthFirst.Required H n c s d b v t u a i j p q r w e f l m
  current : Site rank (line x) (line y)
  need : Demand (line x) ∧ Demand (line y)
  move : l=2*x ∨ (l%2=1 ∧ Moved push.plan (old l) (line x))
  size : line x < 2^81*old l
  together : l=m → Step push.plan (old l) (line x) (line y)
  bound : Gap (4*x) v u ∧ Gap (4*y) v u
  small : x≠y → Early v u (4*x)
  quarter : Cap v u r x ∧ Cap v u r y
  caps : Funds ReachesOne (line x) (2^2853) ∧ Funds ReachesOne (line y) (2^2853)
  blocked : Bar n c s d (line y)
  apart : s≠line y ∧ d≠line y
  escape : ∀ k, Period ReachesOne k → Barrier k (PowerHeadRank.cost b)

theorem gather
    (h : PowerTwoFiftySixthFirst.Required H n c s d b v t u a i j p q r w e f l m)
    (z : ¬Q ReachesOne (old m)) :
    ∃ x y, Required H n c s d b v t u a i j p q r w e f l m x y ∧ ¬Q ReachesOne (line y) := by
  have base:=h.current
  have nat:=h.previous.previous.previous
  have home:=nat.previous.previous.previous
  obtain ⟨x',y',o,k⟩:=PowerFirstTrack.next_site push.plan base.valid z
  have g : Active rank y' := ⟨o.valid,ReachesOne,invariant,o.low,k⟩
  have xx:=PowerFiveHundredTwelfthRank.residue o.first.active
  have yy:=PowerFiveHundredTwelfthRank.residue g
  obtain ⟨x,rfl⟩ : ∃ x, x'=line x := ⟨x'/294912,by rw [address];omega⟩
  obtain ⟨y,rfl⟩ : ∃ y, y'=line y := ⟨y'/294912,by rw [address];omega⟩
  have path:=move base.first o.first
  have aa:=home.gaps (4*x) o.first.split
  have bb:=home.gaps (4*y) o.split
  have sm : x≠y → Early v u (4*x) := fun ne => small o aa (by omega)
  have step : l=m → Step push.plan (old l) (line x) (line y) := by
    intro eq
    subst l
    exact PowerFirstTrack.advance (R:=push.plan) base.first o z k
  have ctx:=home.previous.previous.context
  refine ⟨x,y,⟨h,o,⟨PowerFiveHundredTwelfthRank.exact_demand.mp o.first.active,
    PowerFiveHundredTwelfthRank.exact_demand.mp g⟩,path.1,path.2,step,⟨aa,bb⟩,sm,
    ⟨cap nat o.first.split,cap nat o.split⟩,funds top o k,barred ctx o.valid k,?_,
    fun _ pt=>PowerRayEscape.barrier invariant pt nat.firsts.1⟩,k⟩
  have ps:=PowerSixCallers.paper_profile ctx.paper
  have pd:=Row314MixedRank.profile ctx.mixed
  rw [address]
  omega

theorem forced (z : ℕ) (pos : 0 < z) (no : ¬ReachesOne z) (H : ℕ → ℕ) :
    ∃ n c s d b v t u a i j p q r w e f l m x y,
      Required H n c s d b v t u a i j p q r w e f l m x y ∧
      ¬Q ReachesOne (line y) ∧ ¬ReachesOne (6*v+1) ∧ ¬ReachesOne (6*f+1) := by
  obtain ⟨n,c,s,d,b,v,t,u,a,i,j,p,q,r,w,e,f,l,m,h,k,o,g⟩:=
    PowerTwoFiftySixthFirst.forced z pos no H
  obtain ⟨x,y,r',t'⟩:=gather h k
  exact ⟨n,c,s,d,b,v,t,u,a,i,j,p,q,r,w,e,f,l,m,x,y,r',t',o,g⟩

def Solve (H : ℕ → ℕ) := ∀ n c s d b v t u a i j p q r w e f l m x y,
    Required H n c s d b v t u a i j p q r w e f l m x y →
    Q ReachesOne (line y) ∨ ReachesOne (6*v+1) ∨ ReachesOne (6*f+1)

theorem open_steps_iff (H : ℕ → ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Solve H := by
  constructor
  · intro g n c s d b v t u a i j p q r w e f l m x y h
    exact .inr (.inl (collatz_of_open_steps g.1 g.2 _ (by omega)))
  intro h
  apply open_steps_of_collatz
  intro z pos
  by_contra no
  obtain ⟨n,c,s,d,b,v,t,u,a,i,j,p,q,r,w,e,f,l,m,x,y,h',o,g,k⟩:=forced z pos no H
  rcases h n c s d b v t u a i j p q r w e f l m x y h' with d|d|d
  · exact o d
  · exact g d
  exact k d

#print axioms address
#print axioms move
#print axioms top
#print axioms positive
#print axioms gather
#print axioms forced
#print axioms open_steps_iff
end CollatzConjecture.PowerFiveHundredTwelfthFirst
