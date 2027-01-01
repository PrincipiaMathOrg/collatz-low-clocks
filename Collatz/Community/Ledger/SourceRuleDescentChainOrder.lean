import Mathlib
import Collatz.Community.Ledger.SourceRuleDescentChainAlgebra

/- [lean-i] BACKUP do-not-submit until
   SourceRuleDescentChainAlgebra lands (one in-flight check
   discipline, driver v7 stage order). Descent-chain order
   facts (lean-0bbef7abaf72): a chain starts inside P, its
   endpoint cannot exceed its start, a chain that returns
   to at least its start is trivial (no nontrivial descent
   cycle), and chains to a common endpoint compose with
   the drop bound. Consumer: finite request paths to a
   component minimum cannot cycle back upward. Abstract
   only: component graph, actual requests/pivots and
   StepOnS NOT established. -/

namespace SourceRuleDescentChainOrder

open SourceRuleDescentChain

theorem DescentChain.head_mem {P : ℕ → Prop} {n z : ℕ}
    (h : DescentChain P n z) : P n := by
  induction h with
  | refl hn => exact hn
  | step hn _ _ _ _ => exact hn

/-- No nontrivial descent cycle: if a chain from n ends
    at or above n, it ends exactly at n. -/
theorem DescentChain.eq_of_le_end {P : ℕ → Prop} {n z : ℕ}
    (h : DescentChain P n z) (hle : n ≤ z) : z = n :=
  le_antisymm h.end_le hle

/-- A chain ending strictly below its start cannot be
    extended back up to the start. -/
theorem DescentChain.not_chain_back {P : ℕ → Prop} {n z : ℕ}
    (h : DescentChain P n z) (hlt : z < n) :
    ¬ DescentChain P z n := by
  intro hback
  have hle := hback.end_le
  omega

/-- Two chains from a common start to endpoints z and w
    with z ≤ w: the drop to z is at least the drop to w
    (endpoint order reverses drop order). -/
theorem DescentChain.drop_antitone {P : ℕ → Prop}
    {n z w : ℕ} (hz : DescentChain P n z)
    (hw : DescentChain P n w) (hzw : z ≤ w) :
    n - w ≤ n - z := by
  have h1 := hz.end_le
  have h2 := hw.end_le
  omega

end SourceRuleDescentChainOrder
