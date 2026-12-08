import Collatz.Community.Ledger.PrimePowerArcWitness

namespace CollatzConjecture.Routes.PrimePowerArcWitness

/-- An actual reduced-denominator prime yields proper local arc witnesses
at its exact numerator valuation whenever the finite threshold is crossed. -/
theorem exists_prime_power_arc_witness (w : List ℕ) (p r : ℕ)
    (hd : 0 < cycleDenominator w) (hp : Nat.Prime p)
    (hpd : p ∣ (cycleRoot w).den)
    (hr : p ^ r ∣ wordNumerator w)
    (hnext : ¬ p ^ (r + 1) ∣ wordNumerator w)
    (hlarge : p ^ r * (p - 1) < w.length) :
    ∃ a u v : List ℕ, w = a ++ u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧
      ¬ (p ^ (r + 1) ∣ wordNumerator u ↔
        p ^ (r + 1) ∣ wordNumerator (v ++ a)) := by
  exact CollatzConjecture.PrimePowerArcWitness.exists_prime_power_arc_witness
    w p r hd hp hpd hr hnext hlarge

end CollatzConjecture.Routes.PrimePowerArcWitness
