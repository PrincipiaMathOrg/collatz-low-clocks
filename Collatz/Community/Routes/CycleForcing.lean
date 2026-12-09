import Collatz.Community.Ledger.CycleForcing

namespace CollatzConjecture.Routes.CycleForcing

/-- Exact G05 and the canonical forcing-subgroup classification, for actual words. -/
theorem complete_forcing_classification (w : List ℕ) (hd : 0 < cycleDenominator w) :
    (∀ f : Fin w.length → ℤ,
      (∃ x : Fin w.length → ℤ, CycleForcing.recurrence w x = f) ↔
        cycleDenominator w ∣ CycleForcing.cofactor w f) ∧
    Nonempty (CycleForcing.Cokernel w ≃+ ZMod (cycleDenominatorNat w)) ∧
    addOrderOf (CycleForcing.canonicalClass w) = (cycleRoot w).den ∧
    (∀ f : Fin w.length → ℤ,
      (∃ (c : ℤ) (x : Fin w.length → ℤ),
        CycleForcing.recurrence w x + c • (1 : Fin w.length → ℤ) = f) ↔
      (Nat.gcd (cycleDenominatorNat w) (wordNumerator w) : ℤ) ∣
        CycleForcing.cofactor w f) := by
  exact CollatzConjecture.CycleForcing.complete_forcing_classification w hd

end CollatzConjecture.Routes.CycleForcing
