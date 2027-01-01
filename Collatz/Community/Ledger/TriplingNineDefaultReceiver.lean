import Collatz.Community.Ledger.TriplingJoinReceiver

namespace CollatzConjecture.TriplingNineDefaultReceiver
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval

/-- Every value through 3v is paid by the 36n+19 receiver in the fee-six tile. -/
theorem paid {P : ℕ → Prop} {V : ℕ → ℕ} {B v : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (physical : 27*B=1+512*v) (budget : 6*B ≤ V B)
    (receiver : ∀ n, 0<n → 36*n+19 ≤ V B → (P n ↔ P 1))
    (n : ℕ) (pos : 0<n) (limit : n≤3*v) : P n ↔ P 1 := by
  by_cases small : n<10
  · exact labels hp (TriplingJoinReceiver.small_paths ⟨n,small⟩ pos)
  · apply receiver n pos
    omega

theorem agreement {P : ℕ → Prop} {V : ℕ → ℕ} {B v : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (physical : 27*B=1+512*v) (budget : 6*B ≤ V B)
    (receiver : ∀ n, 0<n → 36*n+19 ≤ V B → (P n ↔ P 1)) :
    P v ↔ P (3*v) := by
  have hv : 0<v := by omega
  exact (paid hp physical budget receiver v hv (by omega)).trans
    (paid hp physical budget receiver (3*v) (by omega) (by omega)).symm

#print axioms agreement
end CollatzConjecture.TriplingNineDefaultReceiver
