import Collatz.Community.Ledger.SparseReturnClockBarrier
import Collatz.Community.Ledger.OriginalSinglePairReduction
import Mathlib.Tactic.Primality.Lucas

/-! # A single smaller original comparison on the signed-wall family

Each chart transports both ordinary components to one admitted child, in
the opposite orientation. The first chart gives the larger decrease. The
second child also occupies the required original sparse residue modulo 144.
No survival claim about either child enters the two orbit identities. -/

namespace CollatzConjecture.OriginalSignedWallSingleChild

open Function OriginalSinglePairReduction
open TriplingMersenneSupport (S)
open OriginalReturnClockBarrier (Barrier)
local notation "T" => shortcutStep

inductive Chart | decrease | profileTen deriving DecidableEq

structure Data where
  degree : ℕ
  shift : ℕ
  upperClock : ℕ
  intercept : ℕ
  childBase : ℕ
  anchor : ℕ
  indexBase : ℕ
  period : ℕ
  residue : ℕ

def Chart.data : Chart → Data
  | .decrease => ⟨21,33,8,90553449386,14712236137810,69983428333,87379643,129140163,82⟩
  | .profileTen => ⟨24,38,52,3009986450758,2050358187476345269981806586,
    467778482101,381507527,3486784401,10⟩

def index (v : Chart) (k : ℕ) := v.data.indexBase+v.data.period*k
def depth (v : Chart) (k : ℕ) := 244+486*index v k

private def modn (v : Chart) := 3^(v.data.degree+2)
private def base (v : Chart) := 2^v.data.upperClock*v.data.anchor-6
private def move (v : Chart) := 2^v.data.upperClock*modn v
private def shift (v : Chart) := 9*2^(v.data.upperClock+v.data.shift)
private def parent (v : Chart) (t : ℕ) := base v+move v*t
private def child (v : Chart) (t : ℕ) := v.data.childBase+shift v*t

private theorem line {d x step : ℕ} (dv : 2^d∣step) (t : ℕ) :
    T^[d] (x+step*t)=T^[d] x+(shortcutSlope d x*(step/2^d))*t := by
  have scale:=Nat.mul_div_cancel' dv
  rw [show x+step*t=x+2^d*((step/2^d)*t) by rw [←Nat.mul_assoc,scale],shortcutIterate_add_pow]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem finite_paths (v : Chart) :
    let c:=v.data.childBase;let b:=base v;let h:=v.data.upperClock;let j:=v.data.shift
    (2^4∣move v ∧ 2^(4+j)∣9*shift v ∧ 2^h∣9*move v ∧ 2^(h+j)∣shift v) ∧
    (T^[4] b=T^[4+j] (9*c-1) ∧ T^[h] (9*b-1)=T^[h+j] c) ∧
    (shortcutSlope 4 b*(move v/2^4)=shortcutSlope (4+j) (9*c-1)*(9*shift v/2^(4+j)) ∧
    shortcutSlope h (9*b-1)*(9*move v/2^h)=shortcutSlope (h+j) c*(shift v/2^(h+j))) := by
  cases v <;> decide +kernel

private theorem positive_upper {x : ℕ} (pos : 0<x) (s t : ℕ) :
    9*(x+s*t)-1=9*x-1+(9*s)*t := by
  rw [Nat.mul_add,←Nat.mul_assoc];omega

private theorem paths (v : Chart) (t : ℕ) :
    T^[4] (parent v t)=T^[4+v.data.shift] (9*child v t-1) ∧
    T^[v.data.upperClock] (9*parent v t-1)=T^[v.data.upperClock+v.data.shift] (child v t) := by
  obtain ⟨⟨d0,d1,d2,d3⟩,⟨p0,p1⟩,s0,s1⟩:=finite_paths v
  have cp : 0<v.data.childBase := by cases v <;> decide
  have bp : 0<base v := by cases v <;> decide
  dsimp only [parent,child]
  rw [positive_upper cp,positive_upper bp,line d0,line d1,line d2,line d3,p0,p1,s0,s1]
  exact ⟨rfl,rfl⟩

/-- The explicit crossed clocks prove that this one child carries both
ordinary components, independently of its own sparse membership. -/
structure SingleChild (v : Chart) (B C : ℕ) : Prop where
  positive : 0<C
  admitted : C%9=1
  profile : C%144=v.data.residue
  smaller : C<B
  decrease : v=.decrease → 6*C<5*B
  equation : 3^v.data.degree*C+v.data.intercept=2^v.data.shift*(B+6)
  lower : T^[4] B=T^[4+v.data.shift] (9*C-1)
  upper : T^[v.data.upperClock] (9*B-1)=T^[v.data.upperClock+v.data.shift] C

theorem SingleChild.coupled {v : Chart} {B C : ℕ} (p : SingleChild v B C) : Coupled B C :=
  Or.inr ⟨⟨4,4+v.data.shift,p.lower⟩,⟨v.data.upperClock,v.data.upperClock+v.data.shift,p.upper⟩⟩

private theorem on_line (v : Chart) (t : ℕ) : SingleChild v (parent v t) (child v t) := by
  obtain ⟨l,r⟩:=paths v t
  refine ⟨?_,?_,?_,?_,?_,?_,l,r⟩ <;> cases v <;>
    dsimp only [parent,child,Chart.data,base,move,shift,modn] <;> first | omega | (intro e;cases e)

private def initial (v : Chart) := 244-v.data.upperClock+486*v.data.indexBase
private def jump (v : Chart) := 486*v.data.period

set_option maxHeartbeats 2000000 in
private theorem modular (v : Chart) :
    2^(initial v) ≡ v.data.anchor [MOD modn v] ∧ 2^(jump v) ≡ 1 [MOD modn v] := by
  simp only [Nat.ModEq,←Mathlib.Tactic.Primality.powMod_def]
  cases v <;> decide +kernel

private theorem on_progression (v : Chart) (k : ℕ) :
    ∃ t, parent v t+6=2^(depth v k) := by
  obtain ⟨a,b⟩:=modular v
  have res : 2^(initial v+jump v*k) ≡ v.data.anchor [MOD modn v] := by
    simpa only [one_pow,Nat.mul_one,←pow_mul,←pow_add] using a.mul (b.pow k)
  have init : 40≤ initial v := by cases v <;> decide
  have ax : v.data.anchor≤2^40 := by cases v <;> decide
  have enough:=ax.trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (init.trans (Nat.le_add_right (initial v) (jump v*k))))
  obtain ⟨t,e⟩:=(Nat.modEq_iff_exists_eq_add enough).mp res.symm
  have time : depth v k=v.data.upperClock+(initial v+jump v*k) := by
    cases v <;> dsimp only [depth,index,initial,jump,Chart.data] <;> omega
  refine ⟨t,?_⟩
  rw [time,pow_add,e]
  cases v <;> dsimp only [parent,base,move,modn,Chart.data] <;> omega

/-- Each index in either explicit cofinal ternary progression gives a genuine
original sparse parent satisfying the forward barrier and a single smaller
child with both independent ordinary links. -/
theorem progression (v : Chart) (k : ℕ) :
    let B:=2^(depth v k)-6
    S B ∧ Barrier B (depth v k) ∧ ∃ C, SingleChild v B C := by
  obtain ⟨t,row⟩:=on_progression v k
  obtain ⟨u,_,p,s,clock,bar⟩:=SparseReturnClockBarrier.progression (index v k)
  change TriplingOneFamilySparseRequests.parent SparseReturnClockBarrier.row u+6=2^(depth v k) at p
  change _=depth v k at clock
  rw [clock] at bar
  have parentEq : 2^(depth v k)-6=parent v t := by omega
  have originalEq : (2^(depth v k)-6)=TriplingOneFamilySparseRequests.parent SparseReturnClockBarrier.row u := by omega
  exact ⟨originalEq ▸ s,originalEq ▸ bar,child v t,parentEq ▸ on_line v t⟩

#print axioms SingleChild.coupled
#print axioms progression
end CollatzConjecture.OriginalSignedWallSingleChild
