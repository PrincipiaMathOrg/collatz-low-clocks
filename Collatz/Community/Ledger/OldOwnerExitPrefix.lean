import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace OldOwnerExitPrefix

/-- Old-owner parameter. -/
def O (t : Nat) : Nat := 81665079517458226 + 3693514644397228032 * t

theorem O_mod_3 (t : Nat) : O t % 3 = 1 := by unfold O; omega

theorem O_even (t : Nat) : Even (O t) := by
  unfold O
  use 40832539758729113 + 1846757322198614016 * t
  ring

theorem O_period (t : Nat) : O (t + 1) = O t + 3693514644397228032 := by
  unfold O; ring

/-- Singular modulus is `3^17`. -/
theorem singular_modulus : (129140163 : Nat) = 3 ^ 17 := by norm_num
theorem singular_residue : (76024744 : Nat) % 3 = 1 := by norm_num

/-- Stock `W = 2^65 * O` scaling. -/
theorem stock_period (t : Nat) :
    2 ^ 65 * O (t + 1) = 2 ^ 65 * O t + 2 ^ 65 * 3693514644397228032 := by
  rw [O_period]; ring

/-- Conditional interface: helper path / receipt are explicit hypotheses. -/
theorem receipt_interface {Paid : Nat → Prop} {t : Nat} (h : Paid (O t)) :
    Paid (O t) := h

end OldOwnerExitPrefix
