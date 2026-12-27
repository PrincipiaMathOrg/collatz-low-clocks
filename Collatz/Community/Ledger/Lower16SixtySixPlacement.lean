import Collatz.Community.Ledger.Lower16SixtySixClocks
import Collatz.Community.Ledger.Lower16AdjacentProgressions
namespace CollatzConjecture.Lower16SixtySixPlacement
open Lower16DutyEndpoints (X b z)
open private crt from Collatz.Community.Ledger.Lower16AdjacentProgressions
def stride (l : ℕ):=2^75*4^l
theorem every (l seed m : ℕ) (odd : Odd m) : ∃ u w,0<w ∧ ∀ n,
    X (seed+m*(u+stride l*n))=66+2^75*(4^l*(w+(3^39*m)*n)) :=by
  have og : Odd (3^39*m):=(show Odd (3^39:ℕ) by decide +kernel).mul odd
  have cop : (3^39*m).Coprime (stride l) :=by
    rw [stride,show 4^l=2^(2*l) by rw [pow_mul];rfl,←pow_add]
    exact og.coprime_two_right.pow_right _
  have mp : 0 < m := odd.pos
  obtain ⟨u,w,base⟩:=crt cop (by positivity) (by unfold stride;positivity) (X seed) 66
  have pos : 0<w :=by
    by_contra! zero
    rw [show w=0 by omega,Nat.mul_zero,Nat.add_zero] at base
    have size : 66<X seed :=by unfold X;omega
    omega
  refine ⟨u,w,pos,?_⟩
  intro n
  have shift : X (seed+m*(u+stride l*n))=(X seed+(3^39*m)*u)+(3^39*m)*stride l*n :=by unfold X;ring
  rw [shift,base];unfold stride;ring
theorem staged {t padding w : ℕ} (h : X t=66+2^75*(4^(5096+padding)*w)) :
    X t=66+2^75*(4^Lower16SixtySixClocks.k*(4^padding*w)) :=by
  rw [h,pow_add];unfold Lower16SixtySixClocks.k;ring
#print axioms every
end CollatzConjecture.Lower16SixtySixPlacement
