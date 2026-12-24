import Mathlib
import Collatz.Community.Ledger.PeelBackRecovery

/-! [lean-c] Peel-back stage3 for lean-29f1170b2236: explicit v2
formulas g_i = (b_i + 3^(i-1)).factorization 2 and odd-part recovery
b_(i-1) = (b_i + 3^(i-1)) / 2^g_i, i=1..4, from peel_back_step.
v2=5 leaves / noDivergentOrbit NOT established. -/
namespace CollatzConjecture.PeelBack

theorem peel_back_four_v2
    {b0 b1 b2 b3 b4 g1 g2 g3 g4 : Nat}
    (hb0 : Odd b0) (hb1 : Odd b1) (hb2 : Odd b2) (hb3 : Odd b3)
    (h1 : b1 + 1 = 2 ^ g1 * b0) (h2 : b2 + 3 = 2 ^ g2 * b1)
    (h3 : b3 + 9 = 2 ^ g3 * b2) (h4 : b4 + 27 = 2 ^ g4 * b3) :
    ((b1 + 1).factorization 2 = g1 /\ (b1 + 1) / 2 ^ g1 = b0) /\
    ((b2 + 3).factorization 2 = g2 /\ (b2 + 3) / 2 ^ g2 = b1) /\
    ((b3 + 9).factorization 2 = g3 /\ (b3 + 9) / 2 ^ g3 = b2) /\
    ((b4 + 27).factorization 2 = g4 /\ (b4 + 27) / 2 ^ g4 = b3) :=
  ⟨peel_back_step hb0 h1, peel_back_step hb1 h2,
   peel_back_step hb2 h3, peel_back_step hb3 h4⟩

end CollatzConjecture.PeelBack
