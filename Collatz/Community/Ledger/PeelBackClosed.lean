import Mathlib
import Collatz.Community.Ledger.PeelBackRecovery

/-! [lean-c] Peel-back stage2 for lean-29f1170b2236: closed form
b4 + offset(g2,g3,g4) = 2^g4*2^g3*2^g2*2^g1*b0 from the four step
equations. v2=5 leaves / noDivergentOrbit NOT established. -/
namespace CollatzConjecture.PeelBack

theorem peel_back_four_closed
    {b0 b1 b2 b3 b4 g1 g2 g3 g4 : Nat}
    (h1 : b1 + 1 = 2 ^ g1 * b0) (h2 : b2 + 3 = 2 ^ g2 * b1)
    (h3 : b3 + 9 = 2 ^ g3 * b2) (h4 : b4 + 27 = 2 ^ g4 * b3) :
    b4 + (27 + 9 * 2 ^ g4 + 3 * (2 ^ g4 * 2 ^ g3)
      + (2 ^ g4 * 2 ^ g3 * 2 ^ g2))
      = 2 ^ g4 * 2 ^ g3 * 2 ^ g2 * 2 ^ g1 * b0 := by
  linear_combination h4 + 2 ^ g4 * h3 + (2 ^ g4 * 2 ^ g3) * h2
    + (2 ^ g4 * 2 ^ g3 * 2 ^ g2) * h1

end CollatzConjecture.PeelBack
