import Collatz.Community.Ledger.BankShellScan
import Collatz.Community.Ledger.BankRayDigitObstructionCore

namespace CollatzConjecture.BankDigitScan
open BankRayIntervals BankExitWords BankShellScan BankRayDigitObstructionCore
set_option maxHeartbeats 32000000
set_option maxRecDepth 80000

def checkDigit (n a : ℕ) : Bool :=
  let x := BankShellScan.code n a % 27
  decide (23 ≤ e n a ∧ x ≠ 4 ∧ x ≠ 10 ∧ x ≠ 13)

theorem scan15 : words15.all (checkDigit 15) = true := by decide +kernel
theorem scan14 : words14.all (checkDigit 14) = true := by decide +kernel

theorem digits {n a : ℕ} (h : Accepted n a) :
    23 ≤ e n a ∧ CodeResidue (BankShellScan.code n a) := by
  have H : checkDigit n a = true := by
    rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact List.all_eq_true.mp scan15 _ h
    · exact List.all_eq_true.mp scan14 _ h
  change decide (23 ≤ e n a ∧ BankShellScan.code n a % 27 ≠ 4 ∧ BankShellScan.code n a % 27 ≠ 10 ∧ BankShellScan.code n a % 27 ≠ 13) = true at H
  obtain ⟨he,h4,h10,h13⟩ := of_decide_eq_true H
  refine ⟨he,?_⟩
  have nonzero : BankShellScan.code n a % 3 ≠ 0 := by
    intro hz
    exact (cert h).2.1 (((show Nat.Coprime 3 2 by decide).pow_right (j n a+1)).dvd_of_dvd_mul_left
      (Nat.dvd_of_mod_eq_zero hz))
  rcases unit_classification nonzero with ok | h | h | h
  · exact ok
  · exact (h4 h).elim
  · exact (h10 h).elim
  · exact (h13 h).elim

/-- All six unit classes already occur on actual accepted entries. -/
theorem full9 (x : ℕ) (lt : x < 9) (unit : ¬ 3 ∣ x) :
    ∃ n a, Accepted n a ∧ BankShellScan.code n a % 9 = x := by
  have hx : x=1 ∨ x=2 ∨ x=4 ∨ x=5 ∨ x=7 ∨ x=8 := by omega
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨14,9354361,Or.inr ⟨rfl,by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨15,14884459,Or.inl ⟨rfl,by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨14,5075833,Or.inr ⟨rfl,by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨15,16328587,Or.inl ⟨rfl,by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨14,4992889,Or.inr ⟨rfl,by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨15,14365291,Or.inl ⟨rfl,by decide +kernel⟩,by decide +kernel⟩

#print axioms digits
#print axioms full9
end CollatzConjecture.BankDigitScan
