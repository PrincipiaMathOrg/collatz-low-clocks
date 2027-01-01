import Mathlib
import Collatz.Community.Ledger.SourceRuleDescentChain

/- [lean-i] BACKUP do-not-submit until driver v9 stages
   land (one in-flight check discipline); append after
   SourceRuleDescentChainOrder on next driver restart.
   Terminal descent chain (lean-0bbef7abaf72): iterating
   "some strictly smaller P-element exists" reaches, by an
   explicit finite DescentChain, a terminal P-element with
   no strictly smaller P-element, hence the least
   P-element at or below the start. Consumer: finite
   request path from a component element to its minimum,
   with the path itself retained for incidence columns.
   Abstract only: component graph, actual requests/pivots,
   incidence identification and StepOnS NOT established.
   Collatz not proved. -/

namespace SourceRuleDescentChainTerminal

open SourceRuleDescentChain

theorem exists_chain_to_terminal (P : ℕ → Prop) :
    ∀ n : ℕ, P n →
      ∃ z : ℕ, DescentChain P n z ∧
        (∀ y : ℕ, P y → ¬ (y < z)) := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih hn
  by_cases h : ∃ y : ℕ, y < n ∧ P y
  · obtain ⟨y, hy, hPy⟩ := h
    obtain ⟨z, hchain, hterm⟩ := ih y hy hPy
    exact ⟨z, DescentChain.step hn hy hPy hchain, hterm⟩
  · exact ⟨n, DescentChain.refl hn,
      fun y hy hlt => h ⟨y, hlt, hy⟩⟩

theorem exists_chain_to_minimal_le (P : ℕ → Prop)
    {n : ℕ} (hn : P n) :
    ∃ z : ℕ, DescentChain P n z ∧ P z ∧ z ≤ n ∧
      (∀ y : ℕ, P y → z ≤ y) := by
  obtain ⟨z, hchain, hterm⟩ :=
    exists_chain_to_terminal P n hn
  exact ⟨z, hchain,
    SourceRuleDescentChain.DescentChain.end_mem hchain,
    SourceRuleDescentChain.DescentChain.end_le hchain,
    fun y hy => by have h := hterm y hy; omega⟩

end SourceRuleDescentChainTerminal
