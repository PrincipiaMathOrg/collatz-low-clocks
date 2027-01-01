import Mathlib
import Collatz.Community.Ledger.AlignedBlockR600Constants

/-! [lean-c] Stage3 for lean-74fca00539ef:
equal affine coefficients 3^p*2^a = 3^q*2^b force p=q and a=b
(the equal-coefficient step in n-b7df0be760 nonmeeting argument).
Full aligned theorem NOT established. -/
namespace CollatzConjecture.AlignedBlock

theorem pow_three_two_inj {p q a b : Nat}
    (h : 3 ^ p * 2 ^ a = 3 ^ q * 2 ^ b) : p = q ∧ a = b := by
  have h3 : (3 ^ p * 2 ^ a).factorization 3 = (3 ^ q * 2 ^ b).factorization 3 := by rw [h]
  have h2 : (3 ^ p * 2 ^ a).factorization 2 = (3 ^ q * 2 ^ b).factorization 2 := by rw [h]
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_pow, Nat.factorization_pow,
    Nat.factorization_pow, Nat.factorization_pow] at h3 h2
  simp [Nat.Prime.factorization (by norm_num : Nat.Prime 3),
    Nat.Prime.factorization (by norm_num : Nat.Prime 2)] at h3 h2
  exact ⟨h3, h2⟩

end CollatzConjecture.AlignedBlock
