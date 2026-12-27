import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- 65536-prefix crossed -1 shadow catalogue: arithmetic core.
   Part lean-e06d0d2208d9.  The witness checker, Mark->Q
   derivation, six-arm window and tariff identification are
   explicit hypotheses; this file proves the prefix/clock
   arithmetic. -/

namespace CrossedShadowCatalogueCore

/-- Exact catalogue parameters. -/
theorem params : 65536 = 2 ^ 16 ∧ 520 - 16 = 504 ∧
    71495008 % 2 = 0 := by decide

/-- Witness form: v = 280 + 81s is 280 mod 81. -/
theorem witness_mod (s : Nat) : (280 + 81 * s) % 81 = 280 % 81 := by
  omega

/-- Divisibility transport: if 65536 ∣ X + v then adding a
    multiple of 65536 to X preserves it (subcylinder lift). -/
theorem lift_div {X v k : Nat} (h : 65536 ∣ X + v) :
    65536 ∣ (X + 65536 * k) + v := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m + k, by omega⟩

/-- Clock bound: K ≤ 520 transports to larger caps. -/
theorem clock_transport {K cap : Nat}
    (h : K ≤ 520) (hc : 520 ≤ cap) : K ≤ cap :=
  Nat.le_trans h hc

/-- Six-arm window: six affordable-interval tests each
    bounded by budget sum to at most six budgets. -/
theorem six_arm {a b c d e f budget : Nat}
    (h1 : a ≤ budget) (h2 : b ≤ budget) (h3 : c ≤ budget)
    (h4 : d ≤ budget) (h5 : e ≤ budget) (h6 : f ≤ budget) :
    a + b + c + d + e + f ≤ 6 * budget := by omega

/-- Assembly with checker, Mark->Q, window and tariff
    identification explicit. -/
theorem package
    (checker markQ window tariff : Prop)
    (hc : checker) (hm : markQ) (hw : window) (ht : tariff) :
    checker ∧ markQ ∧ window ∧ tariff ∧ 65536 = 2 ^ 16 :=
  ⟨hc, hm, hw, ht, by decide⟩

end CrossedShadowCatalogueCore
