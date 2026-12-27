import Collatz.Community.Ledger.Row314CriticalOriginal
import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

namespace CollatzConjecture.B15PriceSeparation

open Row314TwoFamilyIndependentFootprints (Shield)
open Row314CostedPointed (K terminal)
open Row314CommonRank (parent)
open private stock Discounted discounted_iff from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- Arithmetic heart of the B15 price separation: for `S > 0`,
`2^30 * (36*S + 10) < 2^65 * S`. -/
theorem stock_arith {S : ℕ} (hS : 0 < S) :
    2 ^ 30 * (36 * S + 10) < 2 ^ 65 * S := by
  have e30 : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
  have e65 : (2 : ℕ) ^ 65 = 36893488147419103232 := by norm_num
  rw [e30, e65]
  omega

/-- B15 price separation on the lines `B = 36*S + 10` (note n-6f2c1d8826):
if every Discounted witness for `B` has owner `S` (issuer uniqueness, kept
as an explicit hypothesis), `stock S = 2^65 * S`, and under `Shield B` the
stock is `2^30 * B`, then `Shield B` excludes `Discounted B` and forces the
original price `W B = K * 2^30 * B` via `Row314CriticalOriginal.at_shield`. -/
theorem price_separation {S B : ℕ} (hS : 0 < S) (hB : B = 36 * S + 10)
    (hmod : B % 576 = 82)
    (huniq : ∀ h : ℕ, terminal h B → parent h = S)
    (hstockS : stock S = 2 ^ 65 * S)
    (hstockB : Shield B → stock B = 2 ^ 30 * B)
    (held : Shield B) :
    ¬ Discounted B ∧ Row314CriticalOriginal.old B = K * 2 ^ 30 * B := by
  have hnd : ¬ Discounted B := by
    intro hdisc
    obtain ⟨_own, h, _guard, _res, _noth, _notc, _row, hterm, hbound⟩ :=
      (discounted_iff B).mp hdisc
    rw [huniq h hterm, hstockS, hstockB held, hB] at hbound
    have e30 : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
    have e65 : (2 : ℕ) ^ 65 = 36893488147419103232 := by norm_num
    rw [e30, e65] at hbound
    omega
  exact ⟨hnd, Row314CriticalOriginal.at_shield hmod held hnd⟩

end CollatzConjecture.B15PriceSeparation
