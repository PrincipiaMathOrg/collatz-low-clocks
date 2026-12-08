import Collatz.Community.Ledger.FiniteKraftCodes
import Collatz.Community.Routes.KraftMatching

/-! Target-matching wrapper; its proof uses only the independent finite Kraft core. -/

namespace CollatzConjecture.KraftDischarge

open scoped BigOperators
open CollatzConjecture.MatchingBlocks

theorem finite_kraft {ι : Type} [Fintype ι]
    (a : ι → ℕ) (L : ℕ) (offset : Fin L → Equiv.Perm ι)
    (ha : ∀ i, 0 < a i)
    (hinj : Function.Injective (fun i => fun t : Fin L => a (offset t i))) :
    ∑ i, (1 / 2 : ℝ) ^ blockCost a L offset i ≤ 1 :=
  KraftCodes.finite_kraft a L offset ha hinj

#print axioms finite_kraft

end CollatzConjecture.KraftDischarge
