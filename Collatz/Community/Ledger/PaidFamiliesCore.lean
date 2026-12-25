import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- 152 full-physical-clock paid families: arithmetic core.
   Part lean-745fbb2e72a8.  Signed Seed record identification,
   on-chart existence, exact H value and H1 wallet
   identification are explicit hypotheses; this file proves
   the family-count/clock/floor arithmetic. -/

namespace PaidFamiliesCore

/-- Family count split. -/
theorem family_split : 152 = 76 + 76 ∧ 152 % 2 = 0 := by decide

/-- The two stated exact clock values differ by 18. -/
theorem clock_values : 120 - 102 = 18 ∧ 102 < 120 := by decide

/-- Floor transport: a parameter at or above a higher floor
    is at or above any lower floor. -/
theorem floor_transport {t floor floor' : Nat}
    (h : floor ≤ t) (hf : floor' ≤ floor) : floor' ≤ t :=
  Nat.le_trans hf h

/-- Wallet cost transport under enlarging the budget. -/
theorem wallet_transport {cost budget budget' : Nat}
    (h : cost ≤ budget) (hb : budget ≤ budget') : cost ≤ budget' :=
  Nat.le_trans h hb

/-- Assembly with Seed, on-chart, clock and wallet
    identification explicit. -/
theorem package
    (seed onChart clock wallet : Prop)
    (hs : seed) (ho : onChart) (hc : clock) (hw : wallet) :
    seed ∧ onChart ∧ clock ∧ wallet ∧ 120 - 102 = 18 :=
  ⟨hs, ho, hc, hw, by decide⟩

end PaidFamiliesCore
