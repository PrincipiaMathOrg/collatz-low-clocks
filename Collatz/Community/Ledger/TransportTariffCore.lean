import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- Transport H1/H2 tariff: budget arithmetic core.
   Part lean-166e3cd40ccc.  Finding a later replacement,
   refined-wallet identification, strict-callback existence,
   reverse-H2 gate identification and rank separation in the
   project are explicit hypotheses; this file proves the
   tariff/budget transport arithmetic such a replacement
   would use. -/

namespace TransportTariffCore

/-- A purchase fitting the H1 tariff transports to any tariff
    at least as large, in particular the terminal tariff. -/
theorem transport_le {p h1 term : Nat} (hp : p ≤ h1) (ht : h1 ≤ term) :
    p ≤ term :=
  Nat.le_trans hp ht

/-- Strict version: a purchase strictly below the H1 tariff
    stays strictly below any tariff at least as large. -/
theorem transport_lt {p h1 term : Nat} (hp : p < h1) (ht : h1 ≤ term) :
    p < term :=
  Nat.lt_of_lt_of_le hp ht

/-- Refined wallet: fitting the refined (smaller) wallet
    implies fitting the original wallet. -/
theorem refined_wallet {p w' w : Nat} (hp : p ≤ w') (hw : w' ≤ w) :
    p ≤ w :=
  Nat.le_trans hp hw

/-- Strict callback leaves positive slack in the budget. -/
theorem strict_slack {p b : Nat} (h : p < b) : 0 < b - p := by omega

/-- Separate budget ranks: purchases fitting the lower rank
    budget fit the higher rank budget, with strictness kept. -/
theorem rank_separate {p r1 r2 : Nat} (hp : p ≤ r1) (hr : r1 < r2) :
    p < r2 :=
  Nat.lt_of_le_of_lt hp hr

/-- An odd primitive gate is at least 1 and not divisible by 2. -/
theorem odd_gate {g : Nat} (hg : g % 2 = 1) : 1 ≤ g ∧ ¬ 2 ∣ g := by
  constructor
  · omega
  · intro h; omega

/-- Assembly with replacement existence, wallet refinement,
    callback, reverse-H2 gates and rank separation explicit. -/
theorem package
    (replacement refinedWallet callback reverseH2 rankSep : Prop)
    (hr : replacement) (hw : refinedWallet) (hc : callback)
    (hh : reverseH2) (hs : rankSep)
    {p h1 term : Nat} (hp : p < h1) (ht : h1 ≤ term) :
    replacement ∧ refinedWallet ∧ callback ∧ reverseH2 ∧ rankSep ∧ p < term :=
  ⟨hr, hw, hc, hh, hs, transport_lt hp ht⟩

end TransportTariffCore
