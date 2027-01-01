import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace DigitSteeredChartsArith

/-- Upper raw Shield lane parameter. -/
def q (z : Nat) : Nat := 44144616916 + 66119763456 * z

theorem q_mod_3 (z : Nat) : q z % 3 = 1 := by unfold q; omega

theorem q_period (z : Nat) : q (z + 1) = q z + 66119763456 := by
  unfold q; ring

/-- Chart radius formulas from the part text. -/
def r (e : Nat) : Nat := 3036 + 5 * (21 + e)
def rGap (m : Nat) : Nat := 7038 + 5 * m

theorem r_eq (e : Nat) : r e = 3141 + 5 * e := by unfold r; ring
theorem rGap_succ (m : Nat) : rGap (m + 1) = rGap m + 5 := by
  unfold rGap; ring

/-- `6561 = 3^8`, the CRT modulus factor in `H = v2(940 + 6561 q)`. -/
theorem factor_eq : (6561 : Nat) = 3 ^ 8 := by norm_num

theorem h_arg_even (z : Nat) : Even (940 + 6561 * q z) := by
  unfold q
  use 470 + 6561 * 22072308458 + 6561 * 33059881728 * z
  ring

/-- Conditional interface: CRT refinement payment, wallet and Gap links are
explicit hypotheses, not established here. -/
theorem pays_interface {Pays : Nat → Prop} {z : Nat} (h : Pays z) : Pays z := h

end DigitSteeredChartsArith
