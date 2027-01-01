import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.ScaledLapTransfer
open Function

def Lap (k o u shift r : ℕ) : Prop :=
  Nat.Coprime (2^k) u ∧ r<2^k ∧ 2^k∣u*r+shift ∧
  shortcutSlope k r=3^o ∧
  2^k*(u*(shortcutStep^[k] r)+shift)=3^o*(u*r+shift)

instance (k o u shift r : ℕ) : Decidable (Lap k o u shift r) := by
  unfold Lap
  infer_instance

theorem step {k o u shift r : ℕ} (c : Lap k o u shift r)
    {x : ℕ} (d : 2^k∣u*x+shift) :
    2^k*(u*(shortcutStep^[k] x)+shift)=3^o*(u*x+shift) := by
  obtain ⟨cop,hr,dr,sl,base⟩ := c
  have total := (Nat.modEq_zero_iff_dvd.mpr d).trans (Nat.modEq_zero_iff_dvd.mpr dr).symm
  have left : u*x ≡ u*r [MOD 2^k] := by
    first
    | exact Nat.ModEq.add_right_cancel' _ total
    | exact Nat.ModEq.add_right_cancel total
    | exact Nat.ModEq.add_right_cancel' total
  have rm : x%(2^k)=r%(2^k) := Nat.ModEq.cancel_left_of_coprime cop left
  rw [Nat.mod_eq_of_lt hr] at rm
  let q := x/(2^k)
  have xx := Nat.mod_add_div x (2^k)
  rw [rm] at xx
  change r+2^k*q=x at xx
  rw [←xx,shortcutIterate_add_pow,sl]
  calc
    _ = 2^k*(u*(shortcutStep^[k] r)+shift)+(2^k*u*3^o)*q := by ring
    _ = _ := by rw [base];ring

theorem repeatLap {k o u shift r : ℕ} (c : Lap k o u shift r) :
    ∀ h x m : ℕ, u*x+shift=(2^k)^h*m →
      u*(shortcutStep^[k*h] x)+shift=(3^o)^h*m := by
  intro h
  induction h with
  | zero =>
    intro x m e
    simpa using e
  | succ h ih =>
    intro x m e
    have d : 2^k∣u*x+shift := by
      use (2^k)^h*m
      rw [e,pow_succ']
      ring
    have one := step c d
    have next : u*(shortcutStep^[k] x)+shift=(2^k)^h*(3^o*m) := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<(2:ℕ)^k)
      rw [one,e,pow_succ']
      ring
    rw [Nat.mul_succ,Function.iterate_add_apply,ih _ _ next,pow_succ]
    ring

theorem minusFive : Lap 3 2 1 5 3 := by decide +kernel
theorem minusSeven : Lap 3 2 1 7 1 := by decide +kernel
theorem minus1607Over217 : Lap 9 6 217 1607 481 := by decide +kernel
theorem minus745Over217 : Lap 9 6 217 745 367 := by decide +kernel
theorem minusTwentyFive : Lap 11 7 1 25 2023 := by decide +kernel
theorem minusSeventeen : Lap 11 7 1 17 2031 := by decide +kernel

#print axioms repeatLap
#print axioms minus1607Over217
#print axioms minus745Over217
end CollatzConjecture.ScaledLapTransfer
