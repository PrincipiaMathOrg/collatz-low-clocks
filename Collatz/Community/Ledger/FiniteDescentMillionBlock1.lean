import Collatz.Community.Ledger.FiniteDescentCertificates

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

namespace CollatzConjecture.FiniteDescentMillionBlock1

open FiniteDescentCertificates

attribute [local irreducible] FiniteDescentCertificates.oddCheck

theorem block_0 : oddCheck 287 0 25000 = true := by decide +kernel

theorem block_1 : oddCheck 287 25000 25000 = true := by decide +kernel

theorem block_2 : oddCheck 287 50000 25000 = true := by decide +kernel

theorem block_3 : oddCheck 287 75000 25000 = true := by decide +kernel

theorem block_4 : oddCheck 287 100000 25000 = true := by decide +kernel

theorem check : oddCheck 287 0 125000 = true := by
  have h3 : oddCheck 287 75000 50000 = true :=
    oddCheck_concat (H := 287) (lo := 75000) (a := 25000) (b := 25000) block_3 block_4
  have h2 : oddCheck 287 50000 75000 = true :=
    oddCheck_concat (H := 287) (lo := 50000) (a := 25000) (b := 50000) block_2 h3
  have h1 : oddCheck 287 25000 100000 = true :=
    oddCheck_concat (H := 287) (lo := 25000) (a := 25000) (b := 75000) block_1 h2
  have h0 : oddCheck 287 0 125000 = true :=
    oddCheck_concat (H := 287) (lo := 0) (a := 25000) (b := 100000) block_0 h1
  exact h0

#print axioms check

end CollatzConjecture.FiniteDescentMillionBlock1
