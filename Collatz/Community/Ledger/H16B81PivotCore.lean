import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace H16B81PivotCore

theorem wallet_factor : 2 ^ 30 = 1073741824 := by norm_num

/-- Strict wallet bound implies the non-strict form. -/
theorem wallet_le_of_lt {a A : Nat} (h : a < 2 ^ 30 * A) :
    a ≤ 2 ^ 30 * A := le_of_lt h

/-- Residual classes named in the part, as a decidable predicate form. -/
def ResidualClass (v : Nat) : Prop :=
  v % 16 = 5 ∨ v % 16 = 7 ∨ v % 16 = 9 ∨ v % 16 = 10 ∨ v % 16 = 13

theorem residual_lt16 {v : Nat} (_h : ResidualClass v) : v % 16 < 16 :=
  Nat.mod_lt _ (by norm_num)

theorem not_residual_of_mod0 {v : Nat} (h : v % 16 = 0) :
    ¬ ResidualClass v := by
  intro hr; rcases hr with h1 | h1 | h1 | h1 | h1 <;> omega

/-- Conditional donor interface: sheets/native slope/donor existence
are explicit hypotheses, not established here. -/
theorem donor_interface {Donor Sheets : Prop}
    (h : Sheets → Donor) (hs : Sheets) : Donor := h hs

end H16B81PivotCore
