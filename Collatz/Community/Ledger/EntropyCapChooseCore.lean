import Collatz.Community.Ledger.EntropyCapRateCore

namespace EntropyCapChoose

/-- Fifth staged slice, entropy-cap beta schema: choose bounds
`C(P,2) <= P^2`, symmetry `C(P,K)=C(P,P-K)`, beta between
14/5 and 29/10. Schema/ball identification, entropy formula,
StepOnS buyer unproved; critic steer disclosed. -/
theorem choose_two_le (P : ℕ) : Nat.choose P 2 ≤ P ^ 2 :=
  Nat.choose_le_pow _ _
theorem choose_symm' {P K : ℕ} (hK : K ≤ P) :
    Nat.choose P K = Nat.choose P (P - K) :=
  (Nat.choose_symm hK).symm
theorem beta_bounds :
    (14 : ℚ) / 5 < 28395137305 / 10000000000 ∧
    (28395137305 : ℚ) / 10000000000 < 29 / 10 := by norm_num
theorem package (P : ℕ) :
    Nat.choose P 1 = P ∧ Nat.choose P 2 ≤ P ^ 2 :=
  ⟨Nat.choose_one_right P, Nat.choose_le_pow _ _⟩

end EntropyCapChoose
