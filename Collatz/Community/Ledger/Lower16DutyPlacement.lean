import Collatz.Community.Ledger.Lower16DutyContraction
namespace CollatzConjecture.Lower16DutyPlacement
open Lower16DutyEndpoints (X b z)
open Lower16DutyContraction (laps)
set_option maxHeartbeats 6000000
def stride (k : ℕ):=2^20*4^k
private theorem affine {g p : ℕ} (cop : g.Coprime p) (gpos : 0<g) (ppos : 0<p) (f : ℕ) :
    ∃ u w, 0<w ∧ f+g*u=1+p*w :=by
  let c:=Nat.chineseRemainder cop f 1
  let n:=(c:ℕ)+g*p*(f+3)
  have gp : 0<g*p :=Nat.mul_pos gpos ppos
  have large : f+3≤n :=by
    have bound:=Nat.le_mul_of_pos_left (f+3) gp
    dsimp [n];omega
  have first : n≡f [MOD g] :=by
    change ((c:ℕ)+g*p*(f+3))%g=f%g
    rw [Nat.mul_assoc,Nat.add_mul_mod_self_left];exact c.property.1
  have second : n≡1 [MOD p] :=by
    change ((c:ℕ)+g*p*(f+3))%p=1%p
    rw [Nat.mul_comm g p,Nat.mul_assoc,Nat.add_mul_mod_self_left];exact c.property.2
  obtain ⟨u,hu⟩:=first.symm.dvd'
  obtain ⟨w,hw⟩:=second.symm.dvd'
  refine ⟨u,w,?_,by omega⟩
  by_contra! eq
  rw [show w=0 by omega,Nat.mul_zero] at hw
  omega

theorem placed (k seed m : ℕ) (odd : Odd m) :
    ∃ u w, 0<w ∧ ∀ n,
      X (seed+m*(u+stride k*n))=1+2^20*(4^k*(w+(3^39*m)*n)) :=by
  have g : Odd (3^39*m) :=(show Odd (3^39:ℕ) by decide +kernel).mul odd
  have cop : (3^39*m).Coprime (stride k) :=by
    rw [stride,show 4^k=(2:ℕ)^(2*k) by rw [pow_mul];rfl,←pow_add]
    exact g.coprime_two_right.pow_right _
  have pos : 0 < m := by obtain ⟨a,eq⟩:=odd;omega
  obtain ⟨u,w,wp,eq⟩:=affine cop (by positivity) (by unfold stride;positivity) (X seed)
  refine ⟨u,w,wp,?_⟩
  intro n
  have shift : X (seed+m*(u+stride k*n))=(X seed+(3^39*m)*u)+(3^39*m)*stride k*n :=by unfold X;ring
  rw [shift,eq];unfold stride;ring
theorem scarce (j : ℕ) : z (6021004+129140163*j)%129140163=76024744 :=by unfold z;omega
#print axioms placed
#print axioms scarce
end CollatzConjecture.Lower16DutyPlacement
