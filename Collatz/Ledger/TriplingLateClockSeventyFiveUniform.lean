import Collatz.Ledger.TriplingAffineCofactorCharts

namespace CollatzConjecture

set_option maxRecDepth 8000

private def clock75UniformFamily : TriplingAffineCofactorFamily :=
  ⟨2187, 1803, 2 ^ 31, 2, 2, 4374, 307⟩

private def clock75UniformChart : TriplingAffineCofactorChart :=
  ⟨0, 0, [
    ⟨307719, 9, 0, 4, false, 1, 9, true⟩,
    ⟨615448, 10, 0, 0, false, 7, 8, true⟩,
    ⟨2336779, 4, 5, 0, false, 6, 0, true⟩], (3, 0)⟩

private theorem clock75UniformChart_checked : clock75UniformChart.checked clock75UniformFamily = true := by
  decide

/-- Three strictly cheaper affine comparisons cover the whole forced
ternary residue at clock 75 without a binary-depth split. -/
theorem triplingLateClock75_uniform {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hres : w % 2187 = 1803) (hprice : 2 ^ 31 * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * w + 2) ↔ P (4374 * w + 307) := by
  exact triplingAgreement_of_affineCofactorChart hp hW clock75UniformChart_checked hres
    (by exact (Nat.mod_one _).symm) hprice hbelow

#print axioms triplingLateClock75_uniform

end CollatzConjecture
