import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.SixTritAuditCore

/- Abstract six-trit audit core for
lean-e1744986bad6 (252 mixed interval queries,
v=0 mod 3^30 exclusion, seven identical six-trit
sets {554}; note n-e19ecaa4bb).
Exact-verified: 3^6 = 729, 554 < 729,
3^30 = 205891132094649.
Proved: those identities, singleton set {554}
cardinality, seven identical singletons union to
the singleton, mod-3^30 zero implies mod-3^6 zero.
NOT proved here: the 252 interval queries, the
negative audit itself, WalletSixTritPurchase
identification. Collatz is not proved. -/

theorem three_pow_six : 3 ^ 6 = 729 := by norm_num

theorem three_pow_thirty : 3 ^ 30 = 205891132094649 := by norm_num

theorem mark_lt : 554 < 729 := by norm_num

theorem singleton_card : ({554} : Finset ℕ).card = 1 := by decide

theorem seven_union :
    ({554} : Finset ℕ) ∪ {554} ∪ {554} ∪ {554} ∪
      {554} ∪ {554} ∪ {554} = {554} := by decide

theorem mod_dvd {v : ℕ} (h : 3 ^ 30 ∣ v) : 3 ^ 6 ∣ v :=
  dvd_trans (pow_dvd_pow 3 (by norm_num)) h

end CollatzConjecture.SixTritAuditCore
