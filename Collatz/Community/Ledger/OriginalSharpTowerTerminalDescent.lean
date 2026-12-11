import Collatz.Community.Ledger.OriginalSharpTowerTerminalWallet
import Collatz.Community.Ledger.OriginalSharpTowerJointPhase

/-! # A three-step descent whose last comparison has two cheaper starts

The joint phase is imposed on genuine sparse parents in the fourth
residual. A literal meeting of the original arms is equivalent to the
meeting of two specified affine functions of the same parameter.
-/
namespace CollatzConjecture.OriginalSharpTowerTerminalDescent

open Function
open OriginalSharedTowerRequestCrossing (Crossing child ray)
open OriginalSharpTowerCofactorChoice (Normalized)
open OriginalSharpTowerPairDescent (laps)
open OriginalSharpTowerObservationBlock (Placed)
open OriginalSharpTowerObservation (Node)
open OriginalSharpTowerThirdDescent (Descent on_phase)
open OriginalSharpTowerTerminalWallet (Wallet)
open OriginalSinglePairReduction (upper)
open OriginalParentReturnWords (Meet)
open TriplingFullHorizonResidual (Residual4)
open TriplingMersenneSupport (S)
open TriplingOneFamilySparseRequests (source)
open WidePaidDiophantine (CZRational23)
open private fork_phase from Collatz.Community.Ledger.OriginalSharpTowerTwoPairDescent
open private sym trans from Collatz.Community.Ledger.OriginalSinglePairReduction
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 260000

theorem between {m B C D E v : ℕ} (g : Descent m B C D E) (a : Wallet (laps m) E v) :
    Meet B (upper B) ↔ Meet (1+243*v) (2^22*v-1) := by
  obtain ⟨l,r⟩:=a.original g
  have left : Meet B (1+243*v) := ⟨_,_,l⟩
  have right : Meet (upper B) (2^22*v-1) := ⟨_,_,r⟩
  exact ⟨fun hit=>trans (sym left) (trans hit right),fun hit=>trans left (trans hit (sym right))⟩

structure Heads (k E w : ℕ) : Prop where
  upper_head : T^[94] (upper E)+1=9*2^28*(4^k*w)
  lower_head : T^[145] E=1+243*((4^k*w)/2^23)

theorem on_site {m B u t w : ℕ} (p : Placed m B) (node : Node m B u)
    (call : source ray t=OriginalFourthSharedTowerReduction.upperStart 50 u)
    (cross : Crossing B (child t)) (addr : Normalized m B w)
    (congr : (3^(laps m)*w)%2^66=OriginalSharedTowerFourthMeeting.scaledResidue) :
    ∃ E, Descent m B (child t) (OriginalSharedTowerSecondRequest.second t) E ∧
      Heads (laps m) E w := by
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
  obtain ⟨i,own,_⟩:=on_phase p mass call cross addr lowerPhase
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
  refine ⟨_,⟨three,a,b,⟨own.smaller,auth.smaller,by clear * - width;omega⟩,
    ⟨own.earlier.2.2,auth.earlier.2.2,cross.earlier.2.2⟩,⟨cross.sparse,auth.sparse,own.sparse⟩,own.scale⟩,?_⟩
  have dLine:=OriginalSharedTowerSecondRequest.line t
  rw [call] at dLine
  have top:=(OriginalSharedTowerSecondRequest.centers mass dLine addr).1
  rw [←own.upper_hit] at top
  exact ⟨top,own.positive⟩

/-- The physical constraints, both scale conditions, and the two terminal
representatives occur simultaneously for arbitrarily large actual parents. -/
theorem cofinal (cz : CZRational23) (L : ℕ) : ∃ m>L,∃ B>L,∃ C D E v,
    S B ∧ Residual4 B ∧ Descent m B C D E ∧ Wallet (laps m) E v ∧
    (∀ i ≤ B.log2+1,∀ j ≤ B.log2+1,T^[i] B<T^[j] (upper B)) := by
  obtain ⟨m,size,B,above,u,t,w,p,node,call,cross,addr,congr,post⟩:=OriginalSharpTowerJointPhase.cofinal cz L
  obtain ⟨E,g,heads⟩:=on_site p node call cross addr congr
  have wp : 0<w := by
    unfold Normalized at addr
    by_contra! h
    rw [show w=0 by omega,Nat.mul_zero,Nat.mul_zero] at addr
    clear * - addr
    omega
  have wallet:=OriginalSharpTowerTerminalWallet.of_chart (by dsimp only [laps];omega : 12≤laps m)
    post wp addr g.scale.2 heads.upper_head heads.lower_head
  exact ⟨m,size,B,above,_,_,E,_,node.fifty.site.sparse,node.fifty.site.residual,g,wallet,
    fun _ i _ j=>p.physical.separated i j⟩

#print axioms between
#print axioms on_site
#print axioms cofinal
end CollatzConjecture.OriginalSharpTowerTerminalDescent
