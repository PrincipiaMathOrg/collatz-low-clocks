import Collatz.Community.Ledger.TriplingPhysicalSlowInputCount
import Collatz.Community.Ledger.TriplingPhysicalAllClockParameters

/-! Integer power-law discrepancy for the actual dyadic set of original
parameters where an unrestricted paid orbit is missed by the binary
horizon. The exponent 49/50 is expressed without real arithmetic. -/
namespace CollatzConjecture.TriplingPhysicalAllClockPower
open TriplingPhysicalSlowInputCount TriplingPhysicalAllClockParameters
open TriplingPhysicalUnboundedExcursion

private theorem absorb_length (t : ℕ) : (t+1)*128^t ≤ 128*129^t := by
  have strong (n : ℕ) : (n+128)*128^n ≤ 128*129^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      calc
        _ = ((n+1+128)*128)*128^n := by rw [pow_succ];ring
        _ ≤ ((n+128)*129)*128^n := Nat.mul_le_mul_right _ (by omega)
        _ = ((n+128)*128^n)*129 := by ring
        _ ≤ (128*129^n)*129 := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [pow_succ];ring
  exact (Nat.mul_le_mul_right _ (show t+1 ≤ t+128 by omega)).trans (strong t)

def constant : ℕ := 768000^50 * 2^938

theorem growth_power {t L : ℕ} (bound : 2^(needed t)*L ≤ 6000*(t+1)*3^t) :
    L^50 ≤ constant*(2^t)^49 := by
  let d:=needed t
  let C : ℕ := 768000
  have core : L*(2^d*128^t) ≤ C*387^t := calc
    _ = (2^d*L)*128^t := by ring
    _ ≤ (6000*(t+1)*3^t)*128^t := Nat.mul_le_mul_right _ bound
    _ = (6000*3^t)*((t+1)*128^t) := by ring
    _ ≤ (6000*3^t)*(128*129^t) := Nat.mul_le_mul_left _ (absorb_length t)
    _ = _ := by rw [show (387:ℕ)=3*129 by decide,mul_pow];unfold C;ring
  have leftEq : (L*(2^d*128^t))^400 = L^400*2^(400*d+2800*t) := by
    rw [show (128:ℕ)=2^7 by decide]
    simp only [mul_pow,←pow_mul,←pow_add]
    congr 2
    ring
  have rightEq : (C*387^t)^400 = C^400*(387^400)^t := by
    rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm t 400]
  have scaled := Nat.pow_le_pow_left core 400
  rw [leftEq,rightEq] at scaled
  have rate : ((387:ℕ)^400)^t ≤ 2^(3442*t) := by
    rw [pow_mul 2]
    exact Nat.pow_le_pow_left (by decide +kernel : (387:ℕ)^400 ≤ 2^3442) t
  have major : L^400*2^(400*d+2800*t) ≤ C^400*2^(3442*t) :=
    scaled.trans (Nat.mul_le_mul_left _ rate)
  have floor : 5*t ≤ 8*d+150 := by unfold d needed;omega
  have expLe : 3050*t ≤ 400*d+2800*t+7500 := by omega
  have shifted : L^400*2^(3050*t) ≤ (C^400*2^(392*t+7500))*2^(3050*t) := calc
    _ ≤ L^400*2^(400*d+2800*t+7500) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) expLe)
    _ = (L^400*2^(400*d+2800*t))*2^7500 := by rw [pow_add];ring
    _ ≤ (C^400*2^(3442*t))*2^7500 := Nat.mul_le_mul_right _ major
    _ = _ := by simp only [Nat.mul_assoc,←pow_add];congr 2;omega
  have small := Nat.le_of_mul_le_mul_right shifted (by positivity)
  have finalPow : (L^50)^8 ≤ (constant*(2^t)^49)^8 := calc
    _ = L^400 := by rw [←pow_mul]
    _ ≤ C^400*2^(392*t+7500) := small
    _ ≤ C^400*2^(392*t+7504) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := by
      unfold constant C
      simp only [mul_pow,←pow_mul,Nat.mul_assoc,←pow_add]
      congr 2
      omega
  exact (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).mp finalPow

/-- The actual strict or weak all-clock surplus on each original dyadic
parameter block is O(X^(49/50)), with an explicit absolute constant. -/
theorem original_power (strict : Bool) (a X : ℕ) (aa : a=6 ∨ a=9) (large : K ≤ X) :
    (exceptional strict a X).card^50 ≤ constant*X^49 := by
  classical
  let t:=X.log2
  have xp : 0 < X := by unfold K at large;omega
  have lo : 2^t≤X := Nat.log2_self_le xp.ne'
  have slow := slow_count xp lo Nat.lt_log2_self (slowInputs X) (fun _ hx => (Finset.mem_filter.mp hx).2)
  have card := original_unbounded_card strict a X aa large
  have comb : 2^(needed t)*(exceptional strict a X).card ≤ 6000*(t+1)*3^t := calc
    _ ≤ 2^(needed t)*((t+1)*(slowInputs X).card) := Nat.mul_le_mul_left _ card
    _ = (t+1)*(2^(needed t)*(slowInputs X).card) := by ring
    _ ≤ (t+1)*(6000*3^t) := Nat.mul_le_mul_left _ slow
    _ = _ := by ring
  exact (growth_power comb).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo 49))

#print axioms growth_power
#print axioms original_power
end CollatzConjecture.TriplingPhysicalAllClockPower
