import Collatz.Community.Ledger.FiniteDescentCertificates

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

namespace CollatzConjecture.FiniteDescentMillionBlock2

open FiniteDescentCertificates

attribute [local irreducible] FiniteDescentCertificates.oddCheck

theorem block_5 : oddCheck 287 125000 25000 = true := by decide +kernel

theorem block_6 : oddCheck 287 150000 25000 = true := by decide +kernel

theorem block_7 : oddCheck 287 175000 25000 = true := by decide +kernel

theorem block_8 : oddCheck 287 200000 25000 = true := by decide +kernel

theorem block_9 : oddCheck 287 225000 25000 = true := by decide +kernel

theorem check : oddCheck 287 125000 125000 = true := by
  have h3 : oddCheck 287 200000 50000 = true :=
    oddCheck_concat (H := 287) (lo := 200000) (a := 25000) (b := 25000) block_8 block_9
  have h2 : oddCheck 287 175000 75000 = true :=
    oddCheck_concat (H := 287) (lo := 175000) (a := 25000) (b := 50000) block_7 h3
  have h1 : oddCheck 287 150000 100000 = true :=
    oddCheck_concat (H := 287) (lo := 150000) (a := 25000) (b := 75000) block_6 h2
  have h0 : oddCheck 287 125000 125000 = true :=
    oddCheck_concat (H := 287) (lo := 125000) (a := 25000) (b := 100000) block_5 h1
  exact h0

#print axioms check

end CollatzConjecture.FiniteDescentMillionBlock2
