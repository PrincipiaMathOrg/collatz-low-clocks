import Collatz.Ledger.TriplingClockTwentyNineAffine

namespace CollatzConjecture

/-- The terminal helper fits the raw base even at the full cap, or its
exact protection makes its numerical price sufficient. -/
def TriplingClockTwentyNineAffineTerminalBudget (c b : ℕ) : Prop :=
  1048576 * c < b ∨ (TriplingG10LowGapHelperProtected c ∧ c < b)

theorem triplingClockTwentyNineAffineTerminalBudget_lt {W : ℕ → ℕ}
    (hW : TriplingRaisedWeightCompatible W) {c b : ℕ}
    (hbudget : TriplingClockTwentyNineAffineTerminalBudget c b) : W c < W b := by
  have hb : b ≤ W b := (extendedTriplingWeight_ge b).trans (hW.1 b)
  rcases hbudget with hcap | ⟨⟨he, hf, hg⟩, hraw⟩
  · exact (hW.2.1 c).trans_lt (hcap.trans_le hb)
  · exact (hW.2.2 c he hf hg).trans_lt (hraw.trans_le hb)

/-- Exact clock-29 coverage for all compatible ranks. The alternate exit
records both the terminal shape and a rank-independent strict budget. -/
def TriplingClockTwentyNineAffineCovered (b : ℕ) : Prop :=
  b % 9 = 1 ∧ ∃ d D u v h t : ℕ,
    b = 2 ^ d * u ∧ 13 ≤ d ∧ D ≤ 42 ∧ (D = d + 2 ∨ D = d + 3) ∧
    3 ^ D * u = 1 + 2 ^ 29 * v ∧ Odd v ∧ 3 * v + 1 = 2 ^ (h + 1) * t ∧ Odd t ∧
    ((3 ^ (h + 1) * t) % 4 = 3 ∨ ∃ w c : ℕ,
      3 ^ (h + 1) * t = 4 * w + 1 ∧
      ((w % 8 = 2 ∧ 3 * w + 2 = 8 * c) ∨ (w % 256 = 134 ∧ 9 * w + 10 = 64 * c)) ∧
      c % 9 = 1 ∧ TriplingClockTwentyNineAffineTerminalBudget c b)

theorem triplingAgreement_of_clockTwentyNineAffineCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hcovered : TriplingClockTwentyNineAffineCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨hadm, d, D, u, v, h, t, rfl, hd, hmax, hD, hshape, hv, hdepth, ht, hexit⟩ := hcovered
  rcases hexit with hfree | ⟨w, c, hw, hclock, hc9, hbudget⟩
  · exact triplingAgreement_of_clockTwentyNineAffineFavorable hp hW hd hmax hD hshape hv hadm
      ht.pos hdepth hfree hbelow
  · exact triplingAgreement_of_clockTwentyNineAffineOppositePaid hp hW hd hmax hD hshape hv hadm
      ht.pos hdepth hw hclock hc9 (triplingClockTwentyNineAffineTerminalBudget_lt hW hbudget) hbelow

#print axioms triplingClockTwentyNineAffineTerminalBudget_lt
#print axioms triplingAgreement_of_clockTwentyNineAffineCovered

end CollatzConjecture
