import Collatz.Community.Ledger.OriginalSharpTowerGapPlacement
import Collatz.Community.Ledger.OriginalTernarySlopeMeeting

/-! # Arbitrarily small representatives of both ordinary trajectories

A finite crest word is selected for the desired price, then retained at
arbitrarily large block scales. Both original trajectories meet their
cheaper representatives with an arbitrarily large advantage in clocks.
The same three original pair reductions hold throughout.
-/
namespace CollatzConjecture.OriginalSharpTowerArbitraryDescent

open Function
open OriginalSinglePairReduction (upper)
open OriginalParentReturnWords (Meet)
open OriginalSharpTowerThirdDescent (Descent)
open OriginalSharpTowerTerminalDescent (Heads)
open OriginalSharpTowerVariableWallet (Paid)
open OriginalSharpTowerPairDescent (laps)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open WidePaidDiophantine (CZRational23)
open private sym trans from Collatz.Community.Ledger.OriginalSinglePairReduction
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 230000

def Faster (H parent rep : ℕ) : Prop :=
  ∃ i j, j+H ≤ i ∧ T^[i] parent=T^[j] rep

theorem Faster.meets {H a b : ℕ} (h : Faster H a b) : Meet a b := by
  obtain ⟨i,j,_,hit⟩:=h
  exact ⟨i,j,hit⟩

private theorem advance {a b i j : ℕ} (d : ℕ) (hit : T^[i] a=T^[j] b) :
    T^[d+i] a=T^[d+j] b := (iterate_add_apply T d i a).trans
      ((congrArg (T^[d]) hit).trans (iterate_add_apply T d j b).symm)

/-- Compose two meetings through a common arm while keeping their exact
clock difference. -/
private theorem transport {a b c i j k l H : ℕ} (one : T^[i] a=T^[j] b)
    (two : T^[k] b=T^[l] c) (time : j+l+H≤k+i) : Faster H a c := by
  refine ⟨k+i,j+l,time,?_⟩
  have h:=advance k one
  rw [Nat.add_comm k j] at h
  exact h.trans (advance j two)

private theorem align {m B C D E : ℕ} (g : Descent m B C D E) :
    T^[2*laps m+104] B=T^[2*laps m+188] E ∧
    T^[2*laps m+104] (upper B)=T^[2*laps m+188] (upper E) := by
  have lo:=advance 24 (g.first.lower_first.trans g.first.lower_second)
  have hi:=advance 24 (g.first.upper_first.trans g.first.upper_second)
  rw [show 24+(2*laps m+80)=2*laps m+104 by ring,
    show 24+(2*laps m+152)=2*laps m+176 by ring] at lo hi
  exact ⟨lo.trans g.lower,hi.trans g.upper_hit⟩

structure Payment (F H B E x y : ℕ) : Prop where
  positive : 0<x ∧ 0<y
  price : F*x≤E ∧ F*y≤E
  lower : Faster H B x
  upper_hit : Faster H (upper B) y
  terminal : Meet x E ∧ Meet y (upper E)

theorem Payment.meeting {F H B E x y : ℕ} (p : Payment F H B E x y) :
    Meet B (upper B) ↔ Meet x y :=
  ⟨fun h=>trans (sym p.lower.meets) (trans h p.upper_hit.meets),
   fun h=>trans p.lower.meets (trans h (sym p.upper_hit.meets))⟩

theorem cofinal (cz : CZRational23) (F H L : ℕ) :
    ∃ m>L,∃ B>L,∃ C D E x y, S B ∧ Residual4 B ∧ Descent m B C D E ∧ Payment F H B E x y ∧
      (∀ i ≤ B.log2+1,∀ j ≤ B.log2+1,T^[i] B<T^[j] (upper B)) := by
  let G:=F+H+1
  let s:=G+20
  obtain ⟨a⟩:=OriginalSharpTowerGapPlacement.rule_of_sync s
    (fun low u high v=>OriginalTernarySlopeMeeting.all_rays low high u v)
  obtain ⟨m,large,B,above,u,t,w,p,node,call,cross,addr,wp,phase,join⟩:=
    OriginalSharpTowerGapPlacement.place a cz (L+3*G+s+12)
  obtain ⟨E,g,heads⟩:=OriginalSharpTowerTerminalDescent.on_site p node call cross addr phase
  let k:=laps m
  have km : m≤k := by dsimp only [k,laps];omega
  have tall : 12+3*G≤k := by clear * - km large;omega
  have room : s≤2*k+29 := by clear * - km large;omega
  have fee : (729*731)*G≤2^(s+8) := by
    have ew : s+8=28+G := by dsimp only [s];omega
    rw [ew,pow_add]
    exact Nat.mul_le_mul (by decide : 729*731≤2^28) Nat.lt_two_pow_self.le
  obtain ⟨x,xp,y,yp,xfee,yfee,xhit,yhit⟩:=
    OriginalSharpTowerVariableWallet.from_crest wp tall room fee addr g.scale.2 heads join
  obtain ⟨low,high⟩:=align g
  have clockL : 2*k+188+0+H≤2*(3*G)+145+(2*k+104) := by dsimp only [G];omega
  have clockU : 2*k+188+(a.clock+(2*k+30-s))+H≤a.clock+(2*k+122)+(2*k+104) := by
    dsimp only [s,G] at room ⊢
    clear * - room
    omega
  have l : Faster H B x := transport low (show T^[2*(3*G)+145] E=T^[0] x from xhit) clockL
  have r : Faster H (upper B) y := transport high yhit clockU
  have fg : F≤G := by dsimp only [G];omega
  refine ⟨m,by clear * - large;omega,B,by clear * - above;omega,_,_,E,x,y,
    node.fifty.site.sparse,node.fifty.site.residual,g,?_,fun _ i _ j=>p.physical.separated i j⟩
  exact ⟨⟨xp,yp⟩,⟨(Nat.mul_le_mul_right x fg).trans xfee,(Nat.mul_le_mul_right y fg).trans yfee⟩,l,r,
    ⟨⟨0,_,xhit.symm⟩,⟨_,_,yhit.symm⟩⟩⟩

#print axioms cofinal
end CollatzConjecture.OriginalSharpTowerArbitraryDescent
