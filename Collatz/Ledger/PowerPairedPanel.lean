import Collatz.Ledger.PowerPairedRays

/-!
# Simultaneous crossings on two separated affine lists

Retain the original seed a and home y (S46, D110). For one strict
predicate separating these endpoints choose all the witnesses at once.
This permits mixing the two trees and all three earlier-call rules.
-/
namespace CollatzConjecture.PowerPairedLists
open PowerAdjacentRules (Slot)
open PowerAdjacentRoom (Anchor Balance Input Output Walk Strict certify)
open PowerPairedHeight (Derive Early Win)
open PowerPairedHigh (Band Both)
open PowerShortWitness (Missing)
open PowerSixBand (First)
open PowerPhaseBoundary (Demand)
open PowerTwinPrice (Site Buy)
open PowerSquareFirst (Limit)
open PowerInterior (Residual)
open PowerJointCut (Sep)
set_option maxHeartbeats 6200000
set_option maxRecDepth 65000

structure Prices (m x : ℕ) (t : Slot → ℕ) (w u c e f : ℕ) : Prop extends Both m x t w u where
  rays : Range m u c e f

def Chosen (w u c e f r : ℕ) := r=w ∨ r=u ∨ r=c ∨ r=e ∨ r=f

def Earlier (m w u c r : ℕ) := r<w ∨ (m ≤ r ∧ (r<u ∨ (Off u r ∧ r<c)))

inductive Prove (d b a x z m : ℕ) (t : Slot → ℕ) (w u c e f : ℕ) : ℕ → Prop where
  | base : Prove d b a x z m t w u c e f a
  | input {n} : Input x z m t n → Prove d b a x z m t w u c e f n
  | start {r} : Chosen w u c e f r → Prove d b a x z m t w u c e f r
  | last {r} : Chosen w u c e f r → Prove d b a x z m t w u c e f (3*r)
  | walk {n l} : Prove d b a x z m t w u c e f n → Walk d b x z t n l →
      Prove d b a x z m t w u c e f l
  | join {r} : r%2=1 → Earlier m w u c r →
      Prove d b a x z m t w u c e f r → Prove d b a x z m t w u c e f (3*r) →
      Prove d b a x z m t w u c e f (6*r+1)

def Goal (x z m y : ℕ) (t : Slot → ℕ) (w u c e f n : ℕ) :=
  Output x z m t n ∨ n=y ∨ ∃ r, Chosen w u c e f r ∧ n=6*r+1

def Cross (d b a y x z m : ℕ) (t : Slot → ℕ) (w u c e f : ℕ) :=
  ∃ n, Goal x z m y t w u c e f n ∧ Prove d b a x z m t w u c e f n

structure Cut (P : ℕ → Prop) (d b a y x z m : ℕ) (t : Slot → ℕ) : Prop where
  strict : Strict d b x z t P
  seed : P a
  home : ¬P y
  input : ∀ n, Input x z m t n → P n
  output : ∀ n, Output x z m t n → ¬P n
  first : First P m

structure Signs (P : ℕ → Prop) (m w u c e f : ℕ) : Prop where
  gaps : ∀ r, Chosen w u c e f r → Missing P r
  prior : ∀ r, r%2=1 → Earlier m w u c r → P r → P (3*r) → P (6*r+1)

variable {d b a y x z m h v k l j w u c e f n r : ℕ} {t : Slot → ℕ} {P : ℕ → Prop}

theorem cut (s : Site d b a y x z h v k l j) (g : Anchor d b a y x z t m)
    (p : Strict d b x z t P) (i : P a) (o : ¬P y) : Cut P d b a y x z m t := by
  have ip (n) (q : Input x z m t n) := g.input s.legs q P p i
  have op (n) (q : Output x z m t n) : ¬P n := fun w => o (g.output s.legs q P p w)
  have hi:=g.price.high
  exact ⟨p,i,o,ip,op,by omega,op _ (.inr (.inr (.inl rfl))),fun _ a b => ip _ (.inl ⟨a,b⟩)⟩

theorem Cut.early (i : Cut P d b a y x z m t) (s : Missing P w) (p : Early P w) :
    ¬Win d b x z m t w := by
  have valid (n) (q : Derive d b x z m t w n) : P n := by
    induction q with
    | input z => exact i.input _ z
    | single => exact s.start
    | triple => exact s.last
    | walk _ l ih => exact l.sound P i.strict ih
    | join o l _ _ v b => exact p _ o l v b
  rintro ⟨n,q,h⟩
  rcases q with q|rfl
  · exact i.output _ q (valid _ h)
  exact s.middle (valid _ h)

theorem Cut.select (i : Cut P d b a y x z m t) (g : Anchor d b a y x z t m)
    (bal : Balance d b a x z m t) :
    ∃ w u c e f, Prices m x t w u c e f ∧ Signs P m w u c e f := by
  have hi:=i.first.high
  have inv:=i.strict.1.inv
  obtain ⟨w,paid,s,p⟩:=PowerPairedHeight.select inv i.first
  obtain ⟨u,bid,h,l⟩:=PowerPairedHigh.select inv i.first
  obtain ⟨c,e,f,range,ms,mt,mc,win⟩:=boundary inv i.first l
  have no:=i.early s p
  have a₀:=PowerPairedStrict.retain hi bal.min_up paid no
  have b₀:=PowerPairedUnit.cases_of_failure hi (g.price.valid _) a₀ no
  refine ⟨w,u,c,e,f,⟨⟨a₀,?_,bid,PowerPairedHigh.order s p h l⟩,range⟩,?_,?_⟩
  · rcases b₀ with q|q
    · left
      have j:=PowerPairedUnit.fixed hi (g.price.valid _) paid no
      have t₀:=q.2.2
      unfold PowerPairedUnit.tip at j
      exact ⟨q,by omega⟩
    exact .inr q
  · rintro r (rfl|rfl|rfl|rfl|rfl)
    · exact s
    · exact h
    · exact mc
    · exact ms
    exact mt
  rintro r o (q|⟨low,q|⟨off,q⟩⟩)
  · exact p r o q
  · exact l r o low q
  exact win r o low off q

theorem Prove.sound (h : Prove d b a x z m t w u c e f n) (i : Cut P d b a y x z m t)
    (s : Signs P m w u c e f) : P n := by
  induction h with
  | base => exact i.seed
  | input n => exact i.input _ n
  | start r => exact (s.gaps _ r).start
  | last r => exact (s.gaps _ r).last
  | walk _ p ih => exact p.sound _ i.strict ih
  | join o p _ _ v b => exact s.prior _ o p v b

theorem Cut.blocked (i : Cut P d b a y x z m t) (s : Signs P m w u c e f) :
    ¬Cross d b a y x z m t w u c e f := by
  rintro ⟨n,q,h⟩
  have label:=h.sound i s
  rcases q with o|rfl|⟨r,rh,rfl⟩
  · exact i.output _ o label
  · exact i.home label
  exact (s.gaps _ rh).middle label

open PowerAdjacentRoom (joint_six anchor balance)
open PowerDirectedPrice (oriented)
open PowerTwinPrice (corner start site)
open Row314CriticalTransfer (Active)
open PowerTradedRank (rank)

/-- Keep the original separation produced by the six cuts. -/
theorem at_active (g : Active rank d) :
    ∃ b a y x z h v k l j t m, Site d b a y x z h v k l j ∧
      Limit d b a x z h v k l ∧ Anchor d b a y x z t m ∧ Balance d b a x z m t ∧
      ¬Buy d b a x z v k j ∧ Sep (Strict d b x z t) a y := by
  obtain ⟨b,s,_⟩:=PowerTradedStage.source g
  obtain ⟨a,y,e,p⟩:=oriented s
  have w:=e.positive g.1.1
  obtain ⟨x,z,c⟩:=corner w (start p)
  obtain ⟨h,v,k,l,j,r,no⟩:=site s e c
  obtain ⟨t,q,f⟩:=joint_six c w
  obtain ⟨m,u,n⟩:=anchor f q w
  have out : ¬Walk d b x z t a y := fun j => j.sound.blocked q
  have base : Walk d b x z t a a := .base .seed
  have b₀:=balance r.legs (PowerTradedRank.member g) u.legs (certify _ _ _ _ _ _)
    base out n (e.fail base out)
  exact ⟨b,a,y,x,z,h,v,k,l,j,t,m,r,PowerSquareFirst.limit c r no,u,b₀,no,q⟩

theorem joint_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d b a y x z h v k l j t m w u c e f, Demand d → Site d b a y x z h v k l j →
      Limit d b a x z h v k l → Anchor d b a y x z t m → Balance d b a x z m t →
      Residual x z m t → x≤203*m → z≤769*m → Prices m x t w u c e f →
      Buy d b a x z v k j ∨ Cross d b a y x z m t w u c e f := by
  constructor
  · intro ok d b a y x z h v k l j t m w u c e f g s lim _ _ _ _ _ _
    exact .inl (PowerSquareFirst.joint_iff.mp ok d b a y x z h v k l j g s lim)
  intro solve
  apply PowerPhaseBoundary.open_steps_iff.mpr
  intro d g _
  obtain ⟨b,a,y,x,z,h,v,k,l,j,t,m,s,lim,fm,bal,no,P,st,seed,home⟩:=
    at_active (PowerPhaseBoundary.exact_demand.mpr g)
  have i:=cut s fm st seed home
  have hi:=i.first.high
  have p : x≤203*m := le_of_not_gt fun q =>
    i.first.missing (PowerInterior.cheap st (by omega) (.inl q))
  have q : z≤769*m := le_of_not_gt fun r =>
    i.first.missing (PowerInterior.cheap st (by omega) (.inr (.inl r)))
  have res : Residual x z m t := by
    intro n C out price pat
    obtain ⟨r,u,inp,bad,path⟩:=PowerInterior.bridge hi out price pat.drop
    exact i.output _ bad (path.sound P st (i.input _ inp))
  obtain ⟨w,u,c,e,f,prices,signs⟩:=i.select fm bal
  have r:=solve d b a y x z h v k l j t m w u c e f g s lim fm bal res p q prices
  exact (r.elim no (i.blocked signs)).elim

#print axioms cut
#print axioms Cut.early
#print axioms Cut.select
#print axioms Prove.sound
#print axioms Cut.blocked
#print axioms at_active
#print axioms joint_iff
end CollatzConjecture.PowerPairedLists
