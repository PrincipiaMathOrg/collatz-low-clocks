import Collatz.Community.Ledger.Lower16DoubleCost
import Collatz.Community.Ledger.Lower16AdjacentProgressions
namespace CollatzConjecture.Lower16DoublePlacement
open Lower16DutyEndpoints (X b)
open Lower16DoublePurchase (Hit r k)
open private crt from Collatz.Community.Ledger.Lower16AdjacentProgressions
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 10000
set_option maxRecDepth 20000
def base:=2^88*4^r
def stride (h : ℕ):=base*2^(k+h)
def Digit (t h : ℕ):=∃ w u,0<w ∧ 0<u ∧ Hit t (4^r*w) ∧ 1+3^33*(3^r*w)=2^(k+h)*u
private theorem stride_shape (h : ℕ) : stride h=2^(3815+h) :=by
  unfold stride base
  rw [show 4^r=2^(2*r) by rw [pow_mul];rfl,←pow_add,←pow_add]
  congr 1;unfold r k;omega

theorem every (h seed m : ℕ) (odd : Odd m) : ∃ off,∀ n,Digit (seed+m*(off+stride h*n)) h :=by
  let C:=3^33*3^r
  have oc : Odd C :=by dsimp [C];decide +kernel
  have op:=oc.coprime_two_right.pow_right (k+h)
  have basepos : 0<base :=by unfold base;positivity
  obtain ⟨a,u₀,eq0⟩:=crt op oc.pos (by positivity) 1 0
  rw [Nat.zero_add] at eq0
  let g:=3^50*m
  have og : Odd g :=(show Odd (3^50:ℕ) by decide +kernel).mul odd
  have cp : g.Coprime (stride h) :=by rw [stride_shape];exact og.coprime_two_right.pow_right _
  obtain ⟨off,v,eq⟩:=crt cp og.pos (by rw [stride_shape];positivity) (177147*X seed) (143731+base*a)
  refine ⟨off,?_⟩
  intro n
  let z:=v+g*n
  let w:=a+2^(k+h)*z
  let u:=u₀+C*z
  let t:=seed+m*(off+stride h*n)
  have xval : 177147*X t=143731+base*w :=by
    calc
      _ = (177147*X seed+g*off)+g*stride h*n :=by unfold X t g;ring
      _ = _ :=by rw [eq];unfold stride w z;ring
  have div : 1+3^33*(3^r*w)=2^(k+h)*u :=by
    calc
      _ = (1+C*a)+C*(2^(k+h)*z) :=by unfold C w;ring
      _ = _ :=by rw [eq0];unfold u;ring
  have wx : 0<w :=by
    by_contra! bad
    rw [show w=0 by omega,Nat.mul_zero,Nat.add_zero] at xval
    have high : 143731<177147*X t :=by unfold X;omega
    omega
  have ux : 0<u :=by by_contra! bad;rw [show u=0 by omega,Nat.mul_zero] at div;omega
  refine ⟨w,u,wx,ux,?_,div⟩
  change 177147*X t=143731+2^88*(4^r*w)
  rw [xval];unfold base;ring
#print axioms every
end CollatzConjecture.Lower16DoublePlacement
