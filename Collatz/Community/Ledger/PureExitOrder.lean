import Collatz.Community.Ledger.PureExitOdds
import Mathlib.NumberTheory.Multiplicity
namespace CollatzConjecture.PureExitOrder

theorem order (h d : ℕ) (div : 2^(h+3)∣(3^42)^d-1) : 2^h∣d := by
  have pp : 1≤((3:ℕ)^42)^d := Nat.one_le_pow _ _ (by decide)
  have di : (2:ℤ)^(h+3)∣((3:ℤ)^42)^d-1 := by exact_mod_cast div
  have val:=Int.two_pow_sub_pow' (x:=(3:ℤ)^42) (y:=1) d (by decide +kernel) (by decide +kernel)
  have known : emultiplicity (2:ℤ) ((3:ℤ)^42-1)=(3:ℕ) := emultiplicity_eq_coe.mpr ⟨by decide +kernel,by decide +kernel⟩
  rw [one_pow,known] at val
  have high:=le_emultiplicity_of_pow_dvd di
  rw [val,Nat.cast_add] at high
  have low : (h:ℕ∞)≤emultiplicity (2:ℤ) d := by
    by_contra! bad
    have finite : emultiplicity (2:ℤ) d ≠ ⊤ := ne_top_of_lt (bad.trans (ENat.natCast_lt_top h))
    lift emultiplicity (2:ℤ) d to ℕ using finite with n eq
    have hn : n<h := by exact_mod_cast bad
    have big : h+3≤3+n := by exact_mod_cast high
    omega
  have result : (2:ℤ)^h∣d:=pow_dvd_of_le_emultiplicity low
  exact_mod_cast result
#print axioms order
end CollatzConjecture.PureExitOrder
