import Collatz.Community.Ledger.OriginalOddForwardTransfer

/-! # Two directed calls relay the two arms of the center -22

The upper trajectory of the first smaller pair meets the lower
trajectory of the second. Only the outer two trajectories have to
connect back to the input pair.
-/
namespace CollatzConjecture.OriginalTwoGateCenteredDescent

open Function
open OriginalSinglePairReduction (Invariant)
open OriginalOddForwardTransfer (At)
open private of_meet from Collatz.Community.Ledger.OriginalSinglePairReduction
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

def parent (w : ℕ) := 2^47*w-22
def first (w : ℕ) := 2^43*w-2
def second (w : ℕ) := (3^10*2^31)*w-13

private theorem affine {r a b f w : ℕ} (wp : 0<w) (ab : b≤a) (stride : a=2^r*f) :
    T^[r] (a*w-b)=T^[r] (a-b)+(shortcutSlope r (a-b)*f)*(w-1) := by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le wp
  have form : a*(1+t)-b=(a-b)+2^r*(f*t) := by
    rw [←Nat.mul_assoc,←stride,Nat.mul_add,Nat.mul_one];omega
  rw [form,shortcutIterate_add_pow,Nat.mul_assoc,show 1+t-1=t by omega]

private theorem pair {p q a b c d f g w : ℕ} (wp : 0<w)
    (ab : b≤a) (cd : d≤c) (l : a=2^p*f) (r : c=2^q*g)
    (constant : T^[p] (a-b)=T^[q] (c-d))
    (slope : shortcutSlope p (a-b)*f=shortcutSlope q (c-d)*g) :
    T^[p] (a*w-b)=T^[q] (c*w-d) := by
  rw [affine wp ab l,affine wp cd r,constant,slope]

theorem contacts {w : ℕ} (wp : 0<w) :
    T^[21] (4*parent w-1)=T^[17] (4*first w-1) ∧
    T^[28] (64*first w-1)=T^[12] (4*second w-1) ∧
    T^[37] (64*second w-1)=T^[53] (64*parent w-1) := by
  have left:=pair (p:=21) (q:=17) (a:=4*2^47) (b:=89) (c:=4*2^43) (d:=9)
    (f:=2^28) (g:=2^28) wp (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have mid:=pair (p:=28) (q:=12) (a:=64*2^43) (b:=129) (c:=4*3^10*2^31) (d:=53)
    (f:=2^21) (g:=3^10*2^21) wp (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have right:=pair (p:=37) (q:=53) (a:=64*3^10*2^31) (b:=833) (c:=64*2^47) (d:=1409)
    (f:=3^10) (g:=1) wp (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have a : 4*parent w-1=(4*2^47)*w-89 := by dsimp [parent];omega
  have b : 4*first w-1=(4*2^43)*w-9 := by dsimp [first];omega
  have c : 64*first w-1=(64*2^43)*w-129 := by dsimp [first];omega
  have d : 4*second w-1=(4*3^10*2^31)*w-53 := by dsimp [second];omega
  have e : 64*second w-1=(64*3^10*2^31)*w-833 := by dsimp [second];omega
  have f : 64*parent w-1=(64*2^47)*w-1409 := by dsimp [parent];omega
  rw [a,b,c,d,e,f]
  exact ⟨left,mid,right⟩

theorem ordered {w : ℕ} (wp : 0<w) : 0<first w ∧ first w < second w ∧ second w < parent w := by
  dsimp [parent,first,second];omega

theorem forward {w : ℕ} (wp : 0<w) {P : ℕ→Prop} (inv : Invariant P)
    (one : At P (first w)) (two : At P (second w)) : At P (parent w) := by
  obtain ⟨left,mid,right⟩:=contacts wp
  intro p
  have x:=one ((of_meet inv ⟨_,_,left⟩).mp p)
  have y:=two ((of_meet inv ⟨_,_,mid⟩).mp x)
  exact (of_meet inv ⟨_,_,right⟩).mp y

#print axioms contacts
#print axioms forward
end CollatzConjecture.OriginalTwoGateCenteredDescent
