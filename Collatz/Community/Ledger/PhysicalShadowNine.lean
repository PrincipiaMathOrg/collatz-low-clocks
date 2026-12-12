import Collatz.Community.Ledger.PhysicalShadowHighClocks

/-! Cofactor nine realizes unbounded exact first clocks in all three rows. -/
namespace CollatzConjecture.PhysicalShadowNine

private theorem phase_on_progression (h₀ p e t r n : ℕ)
    (first : Nat.powMod 3 (h₀+e+2) (2^t) = r)
    (period : Nat.powMod 3 p (2^t) = 1)
    (hm : 1 < 2^t) (hr : r < 2^t) :
    3^(h₀+p*n+e)*9 % 2^t = r := by
  exact
    have periodPow (k : ℕ) : 3^(p*k) % 2^t = 1 := by
      induction k with
      | zero => simp [Nat.mod_eq_of_lt hm]
      | succ k ih =>
        rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih, ← Nat.powMod_def, period,
          Nat.one_mul, Nat.mod_eq_of_lt hm]
    have product : 3^(h₀+p*n+e)*9 = 3^(h₀+e+2)*3^(p*n) := by
      rw [show (9 : ℕ) = 3^2 by decide, ← pow_add, ← pow_add]
      congr 1
      omega
    by
      rw [product, Nat.mul_mod, periodPow, ← Nat.powMod_def, first,
        Nat.mul_one, Nat.mod_eq_of_lt hr]

/-- Cofactor `9` realizes this entire progression of exact first clocks. -/
theorem row224 (n : ℕ) :
    let h := 536870874+1073741824*n
    ThreePhysicalFirstMeetings.First (2^(51+h)*9-908) (51+h+32) :=
  PhysicalShadowHighClocks.row224 _ 9 (by omega) (by decide)
    (phase_on_progression 536870874 1073741824 26 32 818748825 n
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Cofactor `9` realizes this entire progression of exact first clocks. -/
theorem row303 (n : ℕ) :
    let h := 32728+65536*n
    ThreePhysicalFirstMeetings.First (2^(58+h)*9-485) (58+h+18) :=
  PhysicalShadowHighClocks.row303 _ 9 (by omega) (by decide)
    (phase_on_progression 32728 65536 31 18 7971 n
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Cofactor `9` realizes this entire progression of exact first clocks. -/
theorem row314 (n : ℕ) :
    let h := 1266637395197889+4503599627370496*n
    ThreePhysicalFirstMeetings.First (2^(82+h)*9-5102) (82+h+54) :=
  PhysicalShadowHighClocks.row314 _ 9 (by omega) (by decide)
    (phase_on_progression 1266637395197889 4503599627370496 44 54 5054203067273963 n
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

#print axioms row224
#print axioms row303
#print axioms row314

end CollatzConjecture.PhysicalShadowNine
