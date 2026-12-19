import Collatz.Community.Ledger.CycleFiveDenominator
import Collatz.Community.Ledger.CycleFiveNumerator

/-! Combine the two mod-five formulas with the ledger's integrality criterion. -/

namespace CollatzConjecture.CycleFive

theorem not_integral_of_prefixSum {w : List ℕ} (hd : 0 < cycleDenominator w)
    (hperiod : (w.sum + w.length) % 4 = 0) (hp : prefixSum w ≠ 0) :
    (cycleRoot w).den ≠ 1 := by
  intro h
  have hdvd := (five_dvd_denominator_iff w).mpr hperiod
  rw [← cycleDenominatorNat_cast w hd] at hdvd
  have hnat : 5 ∣ cycleDenominatorNat w := by exact_mod_cast hdvd
  have hnum := dvd_trans hnat ((cycleRoot_den_eq_one_iff_dvd w hd).mp h)
  have hz : (wordNumerator w : ZMod 5) = 0 := by
    obtain ⟨r, hr⟩ := hnum
    rw [hr, Nat.cast_mul, show ((5 : ℕ) : ZMod 5) = 0 by decide, zero_mul]
  apply hp
  rw [← numerator_collapse, hz, mul_zero]

#print axioms not_integral_of_prefixSum

end CollatzConjecture.CycleFive
