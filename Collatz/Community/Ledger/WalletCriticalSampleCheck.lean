import Collatz.Community.Ledger.WalletGateSynthesis
import Collatz.Community.Ledger.WalletTwoEndpoints
namespace CollatzConjecture.WalletCriticalSampleCheck
open WalletLadderWords (C up)
open WalletGateSheet (equal_on_ray)
local notation "T" => shortcutStep
set_option maxRecDepth 30000
set_option exponentiation.threshold 2048
inductive Row | r29 | r40 | k24 deriving DecidableEq, Repr
def A : Row→ℕ
  | .r29=>5004055690642
  | .r40=>27023769890578
  | .k24=>178487402196754+190210142896128*2048
def S : Row→ℕ
  | .r29=>2972033482752
  | .r40=>21134460321792
  | .k24=>190210142896128*4096
def axis (z:Row) (v:ℕ):ℕ:=A z+S z*v
structure Sheet where
  r : ℕ
  d : ℕ
  n : ℕ
  k : ℕ
  j : ℕ
  s : ℕ
  h : ℕ
  first : Bool
  deriving Repr
def B (z:Row) (e:Sheet):ℕ:=axis z e.r
def ds (e:Sheet):ℕ:=2^(e.j-20)*3^e.s
def Cstep (e:Sheet):ℕ:=61917364224*ds e
def Bstep (z:Row) (e:Sheet):ℕ:=S z*2^e.d
def certified (z:Row) (e:Sheet):Bool:=decide (
  0<B z e ∧ 2^e.k∣Bstep z e ∧ 2^e.j∣Cstep e ∧
  C e.n<2^30*B z e ∧ Cstep e≤2^30*Bstep z e ∧
  WalletDifferentPermanent.run e.k (B z e)=WalletDifferentPermanent.run e.j (C e.n) ∧
  WalletDifferentPermanent.run e.k (B z e+Bstep z e)=WalletDifferentPermanent.run e.j (C e.n+Cstep e) ∧
  WalletDifferentPermanent.run e.k (up (B z e))=WalletDifferentPermanent.run e.j (up (C e.n)) ∧
  WalletDifferentPermanent.run e.k (up (B z e+Bstep z e))=WalletDifferentPermanent.run e.j (up (C e.n+Cstep e)) ∧
  WalletDifferentPermanent.run e.h (B z e)=(if e.first then 1 else 2) ∧
  WalletDifferentPermanent.run e.h (up (B z e))=(if e.first then 2 else 1))
theorem accepted {z e} (test:certified z e=true) (u:ℕ) :
    let v:=e.r+2^e.d*u
    let n:=e.n+ds e*u
    C n<2^30*axis z v ∧ T^[e.k] (axis z v)=T^[e.j] (C n) ∧
      T^[e.k] (up (axis z v))=T^[e.j] (up (C n)):=by
  unfold certified at test
  obtain ⟨pos,sa,sb,price,coef,p,q,h,i,_,_⟩:=of_decide_eq_true test
  simp only [WalletDifferentPermanent.eqT] at p q h i
  have cp:0<C e.n:=by unfold C;omega
  have src:axis z (e.r+2^e.d*u)=B z e+Bstep z e*u:=by unfold axis B Bstep;unfold axis;ring
  have recv:C (e.n+ds e*u)=C e.n+Cstep e*u:=by unfold C Cstep;ring
  dsimp only
  rw [src,recv]
  have high₁:up (B z e+Bstep z e)=up (B z e)+9*Bstep z e:=WalletDifferentSeeds.up_add _ _ pos
  have high₂:up (C e.n+Cstep e)=up (C e.n)+9*Cstep e:=WalletDifferentSeeds.up_add _ _ cp
  rw [high₁,high₂] at i
  refine ⟨?_,equal_on_ray sa sb p q u,?_⟩
  · rw [Nat.mul_add,←Nat.mul_assoc];exact Nat.add_lt_add_of_lt_of_le price (Nat.mul_le_mul_right _ coef)
  · rw [WalletDifferentSeeds.up_add _ _ pos,WalletDifferentSeeds.up_add _ _ cp,←Nat.mul_assoc,←Nat.mul_assoc]
    exact equal_on_ray (dvd_mul_of_dvd_right sa 9) (dvd_mul_of_dvd_right sb 9) h i u
theorem permanent {z e} (test:certified z e=true) (j:ℕ):T^[j] (B z e)≠T^[j] (up (B z e)):=by
  unfold certified at test
  obtain ⟨_,_,_,_,_,_,_,_,_,p,q⟩:=of_decide_eq_true test
  simp only [WalletDifferentPermanent.eqT] at p q
  intro eq
  have fut:=congrArg (T^[e.h]) eq
  simp only [←Function.iterate_add_apply] at fut
  rw [Nat.add_comm] at fut
  simp only [Function.iterate_add_apply,p,q] at fut
  cases v:e.first <;> simp [v] at fut
  · exact WalletDifferentPermanent.cycle j fut.symm
  · exact WalletDifferentPermanent.cycle j fut
#print axioms accepted
#print axioms permanent
end CollatzConjecture.WalletCriticalSampleCheck
