import Collatz.Community.Ledger.B09LoopKernel

namespace CollatzConjecture.B09FiveReturn
open B09RunRank AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000


variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv
private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)
private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t

theorem first (t : ℕ) :
    Q P (9437184*(t+1)-44) ↔ (P (65536*(t+1)-1) ↔ P (524288*(t+1)-5)) := by
  unfold Q
  rw [show 9*(9437184*(t+1)-44)-1=84934259+2^20*81*t by omega,
      show 9437184*(t+1)-44=9437140+2^20*9*t by omega,
      show 65536*(t+1)-1=65535+2^16*1*t by omega,
      show 524288*(t+1)-5=524283+2^19*1*t by omega,
      nf inv 20 9437140 9 43046720 43046721 t (by decide +kernel),
      nf inv 20 84934259 81 1594316 1594323 t (by decide +kernel),
      nf inv 16 65535 1 43046720 43046721 t (by decide +kernel),
      nf inv 19 524283 1 1594316 1594323 t (by decide +kernel)]

theorem second (t : ℕ) :
    Q P (1572864*(t+1)-14) ↔ (P (524288*(t+1)-5) ↔ P (2048*(t+1)-1)) := by
  unfold Q
  rw [show 9*(1572864*(t+1)-14)-1=14155649+2^19*27*t by omega,
      show 1572864*(t+1)-14=1572850+2^19*3*t by omega,
      show 524288*(t+1)-5=524283+2^19*1*t by omega,
      show 2048*(t+1)-1=2047+2^11*1*t by omega,
      nf inv 19 1572850 3 1594316 1594323 t (by decide +kernel),
      nf inv 19 14155649 27 177146 177147 t (by decide +kernel),
      nf inv 19 524283 1 1594316 1594323 t (by decide +kernel),
      nf inv 11 2047 1 177146 177147 t (by decide +kernel)]

theorem edge (v : ℕ) : Q P v ↔ (P v ↔ P (4*v-1)) := by
  rw [Q,show 4*v=2^2*v by omega,shortcutLabel_two_pow_mul_sub_one inv];rfl

theorem cut {H x : ℕ} (paid : Paid P H) (res : x%3=1) (hi : 16384 ∣ x)
    (price : 576*x < H+44) : Q P x ↔ Q P (x/32) := by
  obtain ⟨t,e⟩ : ∃ t,x=16384*(t+1) := ⟨x/16384-1,by omega⟩
  have a := (first inv t).mp (paid _ (by omega) (by unfold Bottom;omega) (by omega))
  have b := (second inv t).mp (paid _ (by omega) (by unfold Bottom;omega) (by omega))
  have same := shortcutLabel_two_pow_mul inv 5 (x/32)
  rw [show 2^5*(x/32)=x by omega] at same
  rw [edge inv,edge inv,show 4*x=65536*(t+1) by omega,a,b,same,
      show 4*(x/32)=2048*(t+1) by omega]

theorem doubleFork {x : ℕ} (pos : 0<x) (bit : x%2=0) :
    (Q P x ↔ Q P (x/2)) ∨ (Q P x ↔ Q P (2*x)) := by
  rcases fork inv (by omega : (4*x-1)%2=1) with h|⟨_,h⟩
  · left
    rw [edge inv,edge inv,h,show (4*x-1)/2=4*(x/2)-1 by omega]
    exact iff_congr (by simpa only [shortcutStep_of_mod_two_eq_zero bit] using inv x) Iff.rfl
  right
  rw [edge inv,edge inv,h,double_label inv,
    odd_label inv (x:=4*(2*x)-1) (y:=3*(4*x-1+1)-1) (by omega) (by omega)]

theorem reduce {H x : ℕ} (paid : Paid P H) (tr : x%3≠0) (hi : 16384 ∣ x)
    (price : 1152*x < H+44) :
    (Q P x ↔ Q P (x/32)) ∨ (Q P x ↔ Q P (x/16)) ∨ (Q P x ↔ Q P (x/2)) := by
  by_cases a : x%3=1
  · exact Or.inl (cut inv paid a hi (by omega))
  rcases doubleFork inv (by omega : 0<x) (by omega) with h|h
  · exact Or.inr (Or.inr h)
  have b := cut inv paid (by omega : (2*x)%3=1) (by omega) (by omega)
  rw [show 2*x/32=x/16 by omega] at b
  exact Or.inr (Or.inl (h.trans b))
#print axioms reduce
end CollatzConjecture.B09FiveReturn

/-! Pay the smaller target directly, eliminating the new Q premise. -/
namespace CollatzConjecture.B09FiveAnchor
open AdjacentSmoothTransport B09BottomDescent B09FiveReturn
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem unit {H x : ℕ} (paid : Paid P H) (res : x%3=1) (hi : 16384 ∣ x)
    (price : 576*x < H+44) : Q P x := by
  rw [cut inv paid res hi price,edge inv]
  exact (interval inv paid (by omega) (by omega)).trans (interval inv paid (by omega) (by omega)).symm

theorem other {H x : ℕ} (paid : Paid P H) (res : x%3=2) (hi : 32768 ∣ x)
    (price : 1152*x < H+44) : Q P x := by
  rcases doubleFork inv (by omega : 0<x) (by omega) with h|h
  · exact h.mpr (unit inv paid (by omega) (by omega) (by omega))
  exact h.mpr (unit inv paid (by omega) (by omega) (by omega))

theorem anchor {H x : ℕ} (paid : Paid P H) (pos : 0<x) (hi : 32768 ∣ x)
    (price : 1152*x < H+44) : P (4*x-1) ↔ P 1 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases m : x%3=0
    · let y := 2*(x/3)
      have pe := odd_label inv (x:=4*y-1) (y:=4*x-1)
        (by unfold y;omega) (by unfold y;omega)
      exact pe.symm.trans (ih y (by unfold y;omega) (by unfold y;omega)
        (by unfold y;omega) (by unfold y;omega))
    have good : Q P x := by
      by_cases one : x%3=1
      · exact unit inv paid one (by omega) (by omega)
      exact other inv paid (by omega) hi price
    rw [←(edge inv x).mp good,show x=2*(x/2) by omega,double_label inv]
    exact interval inv paid (by omega) (by omega)

theorem all {H x : ℕ} (paid : Paid P H) (pos : 0<x) (hi : 32768 ∣ x)
    (price : 1152*x < H+44) : Q P x := by
  rw [edge inv,anchor inv paid pos hi price,show x=2*(x/2) by omega,double_label inv]
  exact interval inv paid (by omega) (by omega)

#print axioms all
end CollatzConjecture.B09FiveAnchor

namespace CollatzConjecture.B09MinusFive
open B09RunRank AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000


variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv
private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)
private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t


theorem arm {H x : ℕ} (paid : Paid P H) (res : x%24=7) (fee : 12*x < H+2) :
    P (4*x-1) ↔ P (108*x-19) := by
  have h := paid (12*x-2) (by omega) (by unfold Bottom;omega) (by omega)
  rw [show 9*(12*x-2)-1=108*x-19 by omega] at h
  exact (odd_label inv (x:=4*x-1) (y:=6*x-1) (by omega) (by omega)).trans
    ((double_label inv _).symm.trans (by rw [show 2*(6*x-1)=12*x-2 by omega];exact h))

theorem returnStep {H x : ℕ} (paid : Paid P H) (res : x%3=1)
    (hi : 65536 ∣ x+1) (fee : 12*x < H+2) :
    P (4*x-1) ↔ P ((x+1)/64-1) := by
  obtain ⟨t,e⟩ : ∃ t,x+1=65536*(t+1) := ⟨(x+1)/65536-1,by omega⟩
  rw [arm inv paid (by omega) fee,
    show 108*x-19=7077761+2^18*27*t by omega,
    nf inv 18 7077761 27 59048 59049 t (by decide +kernel),
    show (x+1)/64=2^10*(t+1) by omega,shortcutLabel_two_pow_mul_sub_one inv]
  rw [show 3^10*(t+1)-1=59048+59049*t by clear * - t;norm_num;omega]

theorem anchor {H x : ℕ} (paid : Paid P H) (res : x%3=1)
    (hi : 65536 ∣ x+1) (fee : 32*x≤H) : P (4*x-1) ↔ P 1 := by
  rw [returnStep inv paid res hi (by omega)]
  exact interval inv paid (by omega) (by omega)

theorem drop {H x : ℕ} (paid : Paid P H) (res : x%3=1)
    (hi : 16384 ∣ x+1) (fee : 12*x < H+2) :
    ∃ n, 0<n ∧ 1000*n < 902*(4*x-1) ∧ (P (4*x-1) ↔ P n) := by
  obtain ⟨t,e⟩ : ∃ t,x+1=16384*(t+1) := ⟨(x+1)/16384-1,by omega⟩
  refine ⟨59045+59049*t,by omega,by clear * - e;omega,?_⟩
  rw [arm inv paid (by omega) fee,
    show 108*x-19=1769345+2^16*27*t by omega,
    nf inv 16 1769345 27 59045 59049 t (by decide +kernel)]

#print axioms anchor
#print axioms drop
end CollatzConjecture.B09MinusFive
