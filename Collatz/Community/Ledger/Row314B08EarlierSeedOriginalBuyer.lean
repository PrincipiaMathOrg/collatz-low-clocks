import Collatz.Community.Ledger.Row314B08GateFourGraphOriginal
import Collatz.Community.Ledger.Row314B08EarlierOriginal10625
import Collatz.Community.Ledger.Row314B08CycleThickening

namespace CollatzConjecture.Row314B08EarlierSeedOriginalBuyer

open Axis36OddGate (Agree N)
open Axis36ReturnPrice (buyer)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
set_option autoImplicit false

/-- The literal earlier-buyer pilot, with its graph exclusion supplied. -/
theorem pilot10625 (k : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (buyer (Row314B08EarlierOriginal10625.source k))) :
    Agree P (buyer (Row314B08EarlierOriginal10625.source k)) :=
  Row314B08EarlierOriginal10625.original Row314B08GateFourGraph.unmarked k inv below

/-- Every natural lift at the two witnessed hitting times uses the same
original B08 gate and charged buyer as the 10625 control. -/
theorem adaptive (c i j k : ℕ)
    (lo : shortcutStep^[i] (N c) = 2)
    (hi : shortcutStep^[j] (9*N c+2) = 2)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (buyer (c+4*2^(max i j)*k))) :
    Agree P (buyer (c+4*2^(max i j)*k)) :=
  Row314B08CycleThickening.adaptive Row314B08GateFourGraph.unmarked
    c i j k lo hi inv below

#print axioms pilot10625
#print axioms adaptive
end CollatzConjecture.Row314B08EarlierSeedOriginalBuyer
