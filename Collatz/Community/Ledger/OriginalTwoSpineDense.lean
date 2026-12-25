import Collatz.Community.Ledger.OriginalExponentialLadder
import Collatz.Community.Ledger.OriginalH1SpineStrict
import Collatz.Community.Ledger.OriginalSpineMaskStrict
namespace CollatzConjecture.OriginalTwoSpineDense
open ThreeHeightSixGateCertificates (value)
open OriginalEveryH1Clock (buyer)
open OriginalSparseEvenCriterion (gate Keep clock)
open OriginalSparseEvenDonors (covered)
open OriginalDenseLadder (arm)
open OriginalOddExponentialLift (term)
open private uncovered from Collatz.Community.Ledger.OriginalSpineMaskStrict
open Function
set_option maxHeartbeats 5000000

def base (t : ℕ):=52+162*t
def V (t : ℕ):=3^(base t)
def evenIndex (t : ℕ):=(2^(55+162*t)-2)/27
def oneIndex (t : ℕ):=(2^(96+162*t)-37)/243
def evenClock (t : ℕ):=60+162*t
def oneClock (t : ℕ):=102+162*t

theorem shape (t : ℕ) : 2+27*evenIndex t=2^(55+162*t) ∧ evenIndex t%9=6 ∧
    37+243*oneIndex t=2^(96+162*t) :=by
  have residues (n : ℕ) : 2^(55+162*n)%243=164 ∧ 2^(96+162*n)%243=37 :=by
    induction n with
    | zero=>decide +kernel
    | succ n ih=>
      have l : 55+162*(n+1)=(55+162*n)+162 :=by omega
      have r : 96+162*(n+1)=(96+162*n)+162 :=by omega
      rw [l,r,pow_add,pow_add 2 (96+162*n) 162,Nat.mul_mod,Nat.mul_mod (2^(96+162*n)),ih.1,ih.2,
        show (2:ℕ)^162%243=1 by decide +kernel]
      decide
  obtain ⟨l,r⟩:=residues t
  have v:=Nat.mod_add_div (2^(55+162*t)) 243
  have w:=Nat.mod_add_div (2^(96+162*t)) 243
  rw [l] at v;rw [r] at w
  unfold evenIndex oneIndex;omega

theorem kept (t : ℕ) : Keep (evenIndex t) ∧ covered (evenIndex t)=false ∧ OriginalFixedWalletCensus.Keep (oneIndex t) :=by
  obtain ⟨l,addr,r⟩:=shape t
  have qp : 0<evenIndex t :=by omega
  have hp : 0<oneIndex t :=by
    have lb:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 96≤96+162*t by omega)
    omega
  refine ⟨Or.inl ?_,uncovered addr,OriginalH1SpineStrict.hold (s:=90+162*t) (by convert r using 2 <;> omega) hp⟩
  have pick:=OriginalSpineMaskStrict.overpriced qp l (j:=clock (evenIndex t)) le_rfl
  omega

theorem states (t : ℕ) :
    shortcutStep^[evenClock t] (gate (evenIndex t))=arm 3 (V t) ∧
    shortcutStep^[evenClock t] (9*gate (evenIndex t)-1)=arm 0 (V t) ∧
    shortcutStep^[oneClock t] (value buyer (oneIndex t))=arm 43 (V t) ∧
    shortcutStep^[oneClock t] (9*value buyer (oneIndex t)-1)=arm 41 (V t) :=by
  obtain ⟨l,_,r⟩:=shape t
  have le : 2+27*evenIndex t=2^((47+162*t)+8)*1 :=by rw [Nat.mul_one];convert l using 2 <;> omega
  have re : 37+243*oneIndex t=2^((90+162*t)+6)*1 :=by rw [Nat.mul_one];convert r using 2 <;> omega
  obtain ⟨el,eu⟩:=OriginalWholeSpineExit.exits le
  obtain ⟨hl,hu⟩:=OriginalH1PostExit.exits re
  have first : 47+162*t+5=base t :=by unfold base;omega
  have second : 90+162*t+3=41+base t :=by unfold base;omega
  rw [first,Nat.mul_one] at el eu
  rw [second,pow_add,Nat.mul_one] at hl hu
  rw [show 47+162*t+13=evenClock t by unfold evenClock;omega] at el eu
  rw [show 90+162*t+12=oneClock t by unfold oneClock;omega] at hl hu
  exact ⟨el,by simpa [OriginalWholeSpinePrice.gate,OriginalSparseEvenCriterion.gate,arm,V] using eu,by simpa only [arm,V,←Nat.mul_assoc,show 9*3^41=(3:ℕ)^43 by decide +kernel] using hl,hu⟩

/-- Both physical buyers and both ninefold companions lie in one ordinary component on a whole
exponent progression inside any prescribed dyadic class. The extra clock is fixed throughout. -/
theorem dense (d r : ℕ) : ∃ e t0 H,∀ z,let t:=t0+2^e*z
    t≡r [MOD 2^d] ∧ ∃ y,shortcutStep^[H+evenClock t] (gate (evenIndex t))=y ∧
    shortcutStep^[H+evenClock t] (9*gate (evenIndex t)-1)=y ∧
    shortcutStep^[H+oneClock t] (value buyer (oneIndex t))=y ∧
    shortcutStep^[H+oneClock t] (9*value buyer (oneIndex t)-1)=y :=by
  obtain ⟨e,t0,H,all⟩:=OriginalExponentialLadder.dense (B:=3^162) (u:=(3^162-9)/16) (c:=3^52)
    (by decide +kernel) (by decide +kernel) 43 d r
  refine ⟨e,t0,H,fun z=>?_⟩
  let t:=t0+2^e*z
  obtain ⟨addr,joined⟩:=all z
  have v : term (3^52) (3^162) t=V t :=by unfold term V base;rw [←pow_mul,←pow_add]
  change ∀ i,i≤43 → shortcutStep^[H] (arm i (term (3^52) (3^162) t))=
    shortcutStep^[H] (arm 0 (term (3^52) (3^162) t)) at joined
  rw [v] at joined
  obtain ⟨el,eu,hl,hu⟩:=states t
  have go {x j i : ℕ} (start : shortcutStep^[j] x=arm i (V t)) (bound : i≤43) :
      shortcutStep^[H+j] x=shortcutStep^[H] (arm 0 (V t)) :=by
    rw [iterate_add_apply,start];exact joined i bound
  exact ⟨addr,_,go el (by decide),go eu (by decide),go hl (by decide),go hu (by decide)⟩
#print axioms kept
#print axioms states
#print axioms dense
end CollatzConjecture.OriginalTwoSpineDense
