import Collatz.Community.Ledger.WalletUniversalStockFloor
import Collatz.Community.Ledger.WalletWholeCalledExit
namespace CollatzConjecture.WalletSingleDonorRow
open WalletWholeCalledExit (B O)
theorem coefficient {s L : ℕ} {fee : ℕ→ℕ} (cap : 21≤Row314TariffBottom.ceiling s)
    (pos : 0<L) (h1 : ∀ b, b%576=82 → 21≤fee b) (c : ℕ) :
    21*c ≤ Row314TariffBottom.weight s fee L c ∨ c%576=370 :=by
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
      have lower : 21≤Row314TariffBottom.ceiling s*L^4 :=
        cap.trans (Nat.le_mul_of_pos_right _ (by positivity))
      exact Nat.mul_le_mul lower (WalletUniversalStockFloor.old c)
  · unfold Row314TariffBottom.weight ThreeRow314Price.weight ThreeRow224Price.W ThreeRow314Price.coefficient
    rw [if_neg row]
    split_ifs with live
    · have lower : 21≤Row314TariffBottom.ceiling s*L^(Row224FourHeights.grade c) :=
        cap.trans (Nat.le_mul_of_pos_right _ (by positivity))
      exact Nat.mul_le_mul_right c lower
    · have lower : 21≤Row314TariffBottom.ceiling s*L^4 :=
        cap.trans (Nat.le_mul_of_pos_right _ (by positivity))
      exact Nat.mul_le_mul lower (WalletUniversalStockFloor.old c)

theorem small {v c : ℕ} (fund : 21*c<O v) : c≤2*B v ∧ 9*c-1≤2*B v :=by
  unfold O at fund;unfold B;omega

theorem cheap {W : ℕ→ℕ} (physical : ∀ c,c≤W c) (rates : ∀ c,21*c≤W c ∨ c%576=370)
    {v c : ℕ} (owner : W (O v)=O v) (fund : W c<W (O v)) :
    c<O v ∧ ((c≤2*B v ∧ 9*c-1≤2*B v) ∨ c%576=370) :=by
  rw [owner] at fund
  refine ⟨(physical c).trans_lt fund,?_⟩
  rcases rates c with hi|second
  · exact .inl (small (hi.trans_lt fund))
  · exact .inr second

#print axioms coefficient
#print axioms cheap
end CollatzConjecture.WalletSingleDonorRow
