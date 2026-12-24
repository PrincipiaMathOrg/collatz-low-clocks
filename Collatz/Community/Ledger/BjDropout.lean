import Mathlib
import Collatz.Community.Ledger.BjDefinitions
import Collatz.Community.Ledger.BjUniqueEntrance

namespace BjDropout

open BjDefinitions

/-- If `m` drops below itself at a time `1 ≤ t ≤ 5j`, then `(m, e)` is not
in `pairs j` for any `e`: the persistence window `H_j(m)` fails. -/
theorem not_mem_pairs_of_drop {j m e t : ℕ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ 5 * j) (hdrop : shortcut^[t] m < m) :
    (m, e) ∉ pairs j := by
  intro hx
  have hH : H j m := (BjUniqueEntrance.mem_pairs hx).2.2.2.1
  have := hH t ht1 ht2
  omega

/-- Eventual dropout: if `m` drops below itself at some time `t ≥ 1`, then
`(m, e) ∉ pairs j` for all sufficiently large `j`. -/
theorem eventually_not_mem_pairs_of_drop {m e t : ℕ}
    (ht1 : 1 ≤ t) (hdrop : shortcut^[t] m < m) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → (m, e) ∉ pairs j :=
  ⟨t, fun j hj => not_mem_pairs_of_drop ht1 (by omega) hdrop⟩

end BjDropout
