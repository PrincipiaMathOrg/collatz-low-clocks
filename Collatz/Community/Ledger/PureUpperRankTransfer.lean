import Collatz.Community.Ledger.PureSuccessorUpper4224
import Collatz.Community.Ledger.PureSuccessorLower5120

namespace CollatzConjecture.PureUpperRankTransfer
open Function MixedLateSquare
open private lastQuarter from Collatz.Community.Ledger.SuccessorExactEvenGate
open private positive from Collatz.Community.Ledger.HeightThreeCurrentWallet

private theorem full_rate : PureOriginalClassLift.fee ≤ SuccessorExactEvenGate.rate := by
  decide +kernel

private theorem physical_rate : (196609 : ℕ) ≤ SuccessorExactEvenGate.rate := by
  decide +kernel

private theorem exit_rate : PureExitCertificates.rate * 196609 ≤ SuccessorExactEvenGate.rate := by
  decide +kernel

private theorem exit_pos (t : ℕ) : 0 < PureExitSandwich.U (grade t) := by
  have exit := (MixedLateMargins.exit (grade t)).2
  change shortcutStep^[exponent t] (9 * source t - 1) = PureExitSandwich.U (grade t) at exit
  have bp : 0 < source t := by rw [PureCurrentIndices.shape t]; omega
  rw [← exit]
  exact positive _ _ (by omega)

theorem endpoint {t x F : ℕ} (pos : 0 < x) (rateBound : F ≤ SuccessorExactEvenGate.rate)
    (paid : SuccessorExactEvenGate.rate * ExactEvenGatePrice.last x <
      ThreeHeightSixRank.W (source t)) :
    F * x < 81000 * source t := by
  have price : ThreeHeightSixRank.W (source t) = 4617 * source t := by
    rw [PureCurrentIndices.shape t, SuccessorExactEvenGate.callerPrice]
  rw [price] at paid
  calc
    F * x ≤ SuccessorExactEvenGate.rate * x := Nat.mul_le_mul_right _ rateBound
    _ ≤ SuccessorExactEvenGate.rate * ExactEvenGatePrice.last x :=
      Nat.mul_le_mul_left _ (lastQuarter x pos)
    _ < 4617 * source t := paid
    _ ≤ 81000 * source t := Nat.mul_le_mul_right _ (by decide)

/-- A single successor receipt is early enough and pays both original tests. -/
theorem original {t : ℕ} (receipt : PureSuccessorUpper4096.Paid t) :
    PureConsecutiveUpper.Certified t := by
  obtain ⟨i, clock, cash⟩ := receipt
  have deadline : i * 18 ≤ exponent t :=
    (Nat.le_div_iff_mul_le (by decide : 0 < (18 : ℕ))).mp clock
  let x := PureExitSandwich.U (grade t)
  have exit := (MixedLateMargins.exit (grade t)).2
  change shortcutStep^[exponent t] (9 * source t - 1) = x at exit
  have pos := positive i x (exit_pos t)
  refine ⟨i, i, by omega, by omega, ?_, ?_⟩
  · rw [iterate_add_apply, exit]
    exact endpoint (t := t) pos physical_rate cash
  · rw [iterate_add_apply, exit]
    exact endpoint (t := t) pos full_rate cash

/-- Successor payments on both arms also supply the original exit certificate. -/
theorem originalBoth {t : ℕ} (upper : PureSuccessorUpper4096.Paid t)
    (lower : PureSuccessorLower5120.LowerPaid t) : PureExitCertificates.Certified t := by
  obtain ⟨j, upperClock, upperCash⟩ := upper
  obtain ⟨i, lowerClock, lowerPos, lowerCash⟩ := lower
  have uj : j * 18 ≤ exponent t :=
    (Nat.le_div_iff_mul_le (by decide : 0 < (18 : ℕ))).mp upperClock
  have li : i * 10 ≤ 29 * exponent t :=
    (Nat.le_div_iff_mul_le (by decide : 0 < (10 : ℕ))).mp lowerClock
  have upperPos := positive j (PureExitSandwich.U (grade t)) (exit_pos t)
  apply PureExitCertificates.make t j i j _ _ _ rfl rfl rfl
  exact ⟨by omega, by omega, by omega, upperPos,
    endpoint (t := t) upperPos physical_rate upperCash, lowerPos,
    endpoint (t := t) lowerPos exit_rate lowerCash, upperPos,
    endpoint (t := t) upperPos exit_rate upperCash⟩

theorem both5120 : PureExitCertificates.Certified 5120 :=
  originalBoth (PureSuccessorUpper4736.certificates 5120 (by decide) (by decide))
    PureSuccessorLower5120.grade5120

theorem interval (t : ℕ) (lo : 4096 ≤ t) (hi : t < 5248) :
    PureConsecutiveUpper.Certified t := by
  apply original
  by_cases early : t < 4224
  · exact PureSuccessorUpper4096.certificates t lo early
  by_cases mid : t < 4736
  · exact PureSuccessorUpper4224.certificates t (by omega) mid
  exact PureSuccessorUpper4736.certificates t (by omega) hi

#print axioms endpoint
#print axioms original
#print axioms originalBoth
#print axioms both5120
#print axioms interval
end CollatzConjecture.PureUpperRankTransfer
