import Collatz.Community.Ledger.OriginalSharpTowerFirstExit
import Collatz.Community.Ledger.OriginalSharpTowerPlacedChoice
import Collatz.Community.Ledger.OriginalSharedTowerFourthMeeting
import Collatz.Community.Ledger.OriginalSharpTowerThirdRequest

/-! # Three successive ordinary reductions and the first affordable exit

The fourth sparse gate has size between B/731 and B/730. Its source,
which costs at most B/561042, reaches the original upper arm exactly
two steps after its odd run, with a constant excess of 76 steps.
-/
namespace CollatzConjecture.OriginalSharpTowerThirdDescent

open Function
open OriginalSharedTowerRequestCrossing (Crossing child ray)
open OriginalSharpTowerThirdRequest (Owned)
open OriginalSharpTowerCofactorChoice (Normalized)
open OriginalSharpTowerPairDescent (laps)
open OriginalSharpTowerFirstExit (exitClock)
open OriginalSharpTowerTwoPairDescent (Aligned)
open OriginalSharpTowerObservationBlock (Placed)
open OriginalOddTowerObservationBlock (precision)
open OriginalSinglePairReduction (upper Q Invariant FromOne Coupled)
open OriginalTwoDonorInterval (Affordable)
open OriginalParentReturnWords (Meet)
open TriplingMersenneSupport (S paperRequests)
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (source SourceRule RayBounds)
open WidePaidDiophantine (CZRational23)
open private fork_phase from Collatz.Community.Ledger.OriginalSharpTowerTwoPairDescent
open private node_hard from Collatz.Community.Ledger.OriginalSharpTowerObservation
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 240000

def Contact (B F lag s : ℕ) : Prop := ∃ y>0,∃ j, F*y≤B ∧ j ≤ s+lag ∧ T^[j] y=T^[s] (upper B)

structure Exit (m B Z : ℕ) : Prop where
  positive : 0<Z
  fee : 561042*Z≤B
  visit : T^[exitClock m+76] Z=T^[exitClock m] (upper B)
  before : ∀ {y j s : ℕ},0<y → 155670*y≤B → s<exitClock m →
    T^[j] y=T^[s] (upper B) → s+10*m≤j+1

theorem Exit.least {m B Z F lag : ℕ} (h : Exit m B Z) (low : 155670≤F) (high : F≤561042)
    (fits : 76≤lag) (room : lag+2≤10*m) : IsLeast {s | Contact B F lag s} (exitClock m) := by
  refine ⟨⟨Z,h.positive,exitClock m+76,(Nat.mul_le_mul_right Z high).trans h.fee,
    Nat.add_le_add_left fits _,h.visit⟩,?_⟩
  intro s member
  by_contra! early
  obtain ⟨y,yp,j,paid,clock,hit⟩:=member
  have slow:=h.before yp ((Nat.mul_le_mul_right y low).trans paid) early hit
  omega

theorem Exit.upper {m B Z : ℕ} (h : Exit m B Z) : Affordable B (upper B) :=
  ⟨Z,h.positive,(Nat.mul_le_mul_right Z (by decide : 196609≤561042)).trans h.fee,_,_,h.visit⟩

theorem Exit.step {m B Z : ℕ} (h : Exit m B Z) (sparse : S B) (lower : Affordable B B)
    {P : ℕ→Prop} (inv : Invariant P) (below : TriplingAgreementBelowWith V P B) : Q P B :=
  (lower.label sparse inv below).trans (h.upper.label sparse inv below).symm

/-- The affordable exit needs just the two-bit phase of w. -/
theorem on_phase {m B u t w : ℕ} (p : Placed m B) (mass : 8192*B+25=3^50*u)
    (call : source ray t=OriginalFourthSharedTowerReduction.upperStart 50 u)
    (cross : Crossing B (child t)) (address : Normalized m B w) (phase : w%4=3) :
    ∃ i, Owned B (OriginalSharedTowerSecondRequest.second t) ((4^(laps m)*w)/2^23) i ∧
      Exit m B (source OriginalSharpTowerThirdRequest.ray i) := by
  have dLine:=OriginalSharedTowerSecondRequest.line t
  rw [call] at dLine
  have sp:=OriginalSharedTowerSecondRequest.ownership cross.sparse mass call
    (OriginalSharedTowerDonorSurvival.physical p.physical (by decide) mass)
  have bound:=p.scale
  obtain ⟨i,own⟩:=OriginalSharpTowerThirdRequest.physical p.physical mass dLine sp.sparse address
    (show 12≤laps m by dsimp only [laps];omega) phase cross.contact p.pulse
    (show 65≤precision m by dsimp only [precision];omega)
  have fork:=OriginalSharedTowerSecondRequest.negative p.physical.binary mass dLine address phase cross.contact
  have price:=OriginalSharpTowerFirstExit.arrival cross.contact fork own.source_hit
  have pos : 0<source OriginalSharpTowerThirdRequest.ray i := Nat.add_pos_left (by decide : 0<623259) _
  exact ⟨i,own,pos,own.source_fee,price,fun h f e visit=>OriginalSharpTowerFirstExit.before p address phase h f e visit⟩

structure Descent (m B C D E : ℕ) : Prop where
  first : Aligned B C D (laps m)
  lower : T^[2*laps m+176] (upper D)=T^[2*laps m+188] E
  upper_hit : T^[2*laps m+176] D=T^[2*laps m+188] (upper E)
  order : E<D ∧ D<C ∧ C<B
  ranks : V E<V D ∧ V D<V C ∧ V C<V B
  sparse : S C ∧ S D ∧ S E
  scale : 730*E<B ∧ B<731*E

theorem Descent.ends {m B C D E : ℕ} (g : Descent m B C D E) :
    Coupled B C ∧ Coupled C D ∧ Coupled D E ∧ (Meet B (upper B) ↔ Meet E (upper E)) ∧ FromOne B E := by
  obtain ⟨first,mid⟩:=g.first.couplings
  have last : Coupled D E := .inr ⟨⟨_,_,g.upper_hit⟩,⟨_,_,g.lower⟩⟩
  have all:=(first.trans mid).trans last
  exact ⟨first,mid,last,all.meeting,fun _ inv step=>(all.agreement inv).mpr step⟩

/-- All three original-rank decreases and the exact upper exit occur
on the same arbitrarily large historical residual parents. -/
theorem cofinal {K : ℕ} (cz : CZRational23) (raw : SourceRule paperRequests) (rows : RayBounds paperRequests K)
    (L : ℕ) : ∃ m>L,∃ B>L,∃ C D E Z, Descent m B C D E ∧ Exit m B Z ∧ Affordable B B ∧
      (∀ F≥155670,OriginalSharpTowerObservation.Hard F B) ∧
      (∀ i ≤ B.log2+1,∀ j ≤ B.log2+1,T^[i] B<T^[j] (upper B)) := by
  obtain ⟨m,size,B,above,u,t,w,p,node,call,cross,addr,congr⟩:=
    OriginalSharpTowerPlacedChoice.cofinal cz L 66 OriginalSharedTowerFourthMeeting.scaledResidue (by decide +kernel)
  let k:=laps m
  let q:=3^(k-6)*w
  have tall : 12≤k := by dsimp only [k,laps];omega
  have product : 3^k*w=3^6*q := by
    dsimp only [q]
    rw [←Nat.mul_assoc,←pow_add,show 6+(k-6)=k by omega]
  obtain ⟨phase,old⟩:=OriginalSharedTowerFourthMeeting.phases product congr
  have lowerPhase:=fork_phase (m:=m) old
  have mass:=node.fifty.site.power
  obtain ⟨auth,three⟩:=OriginalSharpTowerTwoPairDescent.align p.physical mass call cross addr old
  obtain ⟨i,own,exit⟩:=on_phase p mass call cross addr lowerPhase
  have cLine:=OriginalSharedTowerRequestCrossing.child_line t
  rw [call] at cLine
  have cent:=(OriginalSharedTowerCycleCrossing.centers mass cLine addr).2
  have div : 2^23∣4^k*w := by
    rw [show (4:ℕ)^k=2^(2*k) from (pow_mul 2 2 k).symm]
    have room : 23≤2*k := by clear * - tall;omega
    exact (pow_dvd_pow 2 room).mul_right w
  have eHead : 2^23*T^[145] (OriginalSharpTowerThirdRequest.child i)=2^23+3^5*(4^k*w) := by
    rw [own.positive,Nat.mul_add,Nat.mul_one,show 2^23*(243*((4^k*w)/2^23))=3^5*(2^23*((4^k*w)/2^23)) by ring,
      Nat.mul_div_cancel' div]
  obtain ⟨a,b⟩:=OriginalSharedTowerFourthMeeting.fourth tall product phase three cent eHead own.upper_hit
  have width:=cross.scale.1
  refine ⟨m,size,B,above,_,_,_,_,⟨three,a,b,⟨own.smaller,auth.smaller,by clear * - width;omega⟩,
    ⟨own.earlier.2.2,auth.earlier.2.2,cross.earlier.2.2⟩,⟨cross.sparse,auth.sparse,own.sparse⟩,own.scale⟩,
    exit,cross.lower,fun _ f=>node_hard node f raw rows,fun _ i _ j=>p.physical.separated i j⟩

#print axioms Exit.least
#print axioms on_phase
#print axioms cofinal
end CollatzConjecture.OriginalSharpTowerThirdDescent
