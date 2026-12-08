import Collatz.Community.Ledger.TriplingInitialInterval64

namespace CollatzConjecture

open Function

/-- Two odd shortcuts from the smaller upper representative transfer both
arms into the ranked initial interval. -/
theorem triplingAgreement_of_chargedInterval64Price {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hb : 0 < b) (hprice : 64 * (4 * b - 1) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  have hle : b ≤ 4 * b - 1 := by omega
  have hpos : 0 < 4 * b - 1 := hb.trans_le hle
  have hsmall : 64 * b < W b := (Nat.mul_le_mul_left 64 hle).trans_lt hprice
  have hL := TriplingInitialInterval64.initial_interval hp hW hbelow hb hsmall
  have hR := TriplingInitialInterval64.initial_interval hp hW hbelow hpos hprice
  have hstep := (hp (4 * b - 1)).trans (hp (shortcutStep (4 * b - 1)))
  change P (4 * b - 1) ↔ P (shortcutStep^[2] (4 * b - 1)) at hstep
  rw [show shortcutStep^[2] (4 * b - 1) = 9 * b - 1 from adaptive_odd_shift 2 b hb] at hstep
  exact hL.trans (hR.symm.trans hstep)

/-- A parent weighted at least 256 times its start has agreement at every
phase and depth. -/
theorem triplingAgreement_of_chargedInterval64 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hb : 0 < b) (hlarge : 256 * b ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  exact triplingAgreement_of_chargedInterval64Price hp hW hb
    ((show 64 * (4 * b - 1) < 256 * b by omega).trans_le hlarge) hbelow

#print axioms TriplingInitialInterval64.initial_interval
#print axioms triplingAgreement_of_chargedInterval64Price
#print axioms triplingAgreement_of_chargedInterval64

end CollatzConjecture
