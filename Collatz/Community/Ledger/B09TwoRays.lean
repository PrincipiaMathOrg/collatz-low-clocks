import Collatz.Community.Ledger.B09ARay
import Collatz.Community.Ledger.B09DirectRank

/-! Two uniform ways of moving a ternary factor out of an offset by one.
The three reductions all spend the same oneTrit budget on the lower arm. -/
namespace CollatzConjecture.B09TwoRays
open AdjacentSmoothTransport B09BottomDescent B09DirectRank
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4000

def Cut (H m : ℕ) : Prop :=
  (∃ s q : ℕ, m=3^s*q ∧ 2 ≤ s ∧ (4^s*q)%27=1 ∧ 2*(4^s*q)+1<3*H) ∨
  (∃ s q : ℕ, m=3*(3^s*q) ∧ (4^s*q)%162=46 ∧ 16*(4^s*q)+2<9*H)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem nineRay {H s q : ℕ} (paid : Paid P H) (res : (4^s*q)%162=46)
    (fee : 16*(4^s*q)+2<9*H) :
    P (3^s*q+1) ↔ P (9*(3^s*q)+1) := by
  obtain ⟨t,ht⟩ : ∃ t, 4^s*q=46+162*t := ⟨(4^s*q)/162, by omega⟩
  have low := shortcutLabel_add_mul_of_eq (k:=4) (r:=82) (y:=47) (c:=2)
    (β:=288) (γ:=162) (u:=18) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) t
  have hi := shortcutLabel_add_mul_of_eq (k:=4) (r:=737) (y:=415) (c:=2)
    (β:=2592) (γ:=1458) (u:=162) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) t
  have e := paid (82+288*t) (by omega) (by unfold Bottom;omega) (by omega)
  rw [low,show 9*(82+288*t)-1=737+2592*t by omega,hi,
      show 47+162*t=4^s*q+1 by omega,show 415+1458*t=9*(4^s*q)+1 by omega,
      B09ARay.turnPow inv, mul_left_comm 9, B09ARay.turnPow inv, ←mul_left_comm 9] at e
  exact e

theorem lower {H m : ℕ} (paid : Paid P H) (hit : Cut H m) :
    ∃ z, 0 < z ∧ z ≤ m+1 ∧ (P (3*m+1) ↔ P z) ∧ (z%3=1 ∨ 3*z ≤ m+3) := by
  rcases hit with ⟨s,q,rfl,hs,tr,fee⟩|⟨s,q,rfl,tr,fee⟩
  · refine ⟨3^s*q+1,by omega,le_rfl,(B09ARay.ray inv paid hs tr fee).symm,Or.inl ?_⟩
    cases s with
    | zero => omega
    | succ s => rw [pow_succ',mul_assoc];omega
  · rw [show 3*(3*(3^s*q))=9*(3^s*q) by ring]
    exact ⟨3^s*q+1,by omega,by omega,(nineRay inv paid tr fee).symm,Or.inr (by omega)⟩

theorem useCut {H m r : ℕ} (paid : Paid P H) (base : 2048*1100<H)
    (prior : Tests P (r-1)) (hit : Cut H m)
    (le : 98*(m+12)<3*r) : P (3*m+1) ↔ P 1 := by
  obtain ⟨z,p,b,e,t⟩ := lower inv paid hit
  refine e.trans ?_
  rcases t with h|h
  · have div : 3 ∣ 98*(z+11) := by omega
    exact oneTrit inv paid base prior p h (by omega)
  exact cover inv paid base prior p (by omega)

theorem viaU {x m : ℕ} (bit : x%4=2) (eq : 8*(3*x-11)=9*m+2) :
    P (3*x-11) ↔ P (3*m+1) := by
  have turn := B09ARay.turn inv (3*x-11)
  rw [show 3*(3*x-11)+1=2*((3*(3*x-11)+1)/2) by omega,double_label inv] at turn
  refine (odd_label inv (y:=(3*(3*x-11)+1)/2) (by omega) (by omega)).trans (turn.symm.trans ?_)
  exact (odd_label inv (by omega) (by omega)).symm

#print axioms nineRay
#print axioms lower
#print axioms useCut
#print axioms viaU
end CollatzConjecture.B09TwoRays
