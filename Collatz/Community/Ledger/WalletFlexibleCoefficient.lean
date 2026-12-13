import Collatz.Community.Ledger.WalletSingleDonorRow
namespace CollatzConjecture.WalletFlexibleCoefficient
theorem coefficient (m : ℕ) {s L : ℕ} {fee : ℕ→ℕ} (cap : m≤Row314TariffBottom.ceiling s)
    (pos : 0<L) (h1 : ∀ b, b%576=82 → m≤fee b) (c : ℕ) :
    m*c ≤ Row314TariffBottom.weight s fee L c ∨ c%576=370 :=by
  classical
  by_cases second:c%576=370
  · exact .inr second
  left
  by_cases row:c%288=82
  · by_cases live:ThreeRow224Price.Live c
    · rw [Row314TariffBottom.weight,ThreeRow314Price.at_open314 live row]
      exact Nat.mul_le_mul_right c (h1 c (by omega))
    · unfold Row314TariffBottom.weight ThreeRow314Price.weight ThreeRow224Price.W
      rw [if_neg live]
      have lower : m≤Row314TariffBottom.ceiling s*L^4 :=
        cap.trans (Nat.le_mul_of_pos_right _ (by positivity))
      exact Nat.mul_le_mul lower (WalletUniversalStockFloor.old c)
  · unfold Row314TariffBottom.weight ThreeRow314Price.weight ThreeRow224Price.W ThreeRow314Price.coefficient
    rw [if_neg row]
    split_ifs with live
    · have lower : m≤Row314TariffBottom.ceiling s*L^(Row224FourHeights.grade c) :=
        cap.trans (Nat.le_mul_of_pos_right _ (by positivity))
      exact Nat.mul_le_mul_right c lower
    · have lower : m≤Row314TariffBottom.ceiling s*L^4 :=
        cap.trans (Nat.le_mul_of_pos_right _ (by positivity))
      exact Nat.mul_le_mul lower (WalletUniversalStockFloor.old c)

#print axioms coefficient
end CollatzConjecture.WalletFlexibleCoefficient
