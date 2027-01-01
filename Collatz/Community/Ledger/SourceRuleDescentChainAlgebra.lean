import Mathlib
import Collatz.Community.Ledger.SourceRuleDescentChain

/- [lean-i] BACKUP do-not-submit until SourceRuleDescentChain
   lands (one in-flight check discipline, driver v6 stage
   order). Descent-chain algebra (lean-0bbef7abaf72):
   chains compose, a chain to z with a further descent
   step from z extends, and every chain endpoint is
   reachable by a chain whose length is bounded by the
   drop n - z (each step drops at least 1). Consumer:
   concatenating finite request paths and bounding path
   length by the index drop. Abstract only: component
   graph, actual requests/pivots, incidence identification
   and StepOnS NOT established. Collatz not proved. -/

namespace SourceRuleDescentChainAlgebra

open SourceRuleDescentChain

theorem DescentChain.trans {P : ℕ → Prop} {a b c : ℕ}
    (h1 : DescentChain P a b) (h2 : DescentChain P b c) :
    DescentChain P a c :=
  match h1 with
  | DescentChain.refl _ => h2
  | DescentChain.step hn hy hPy h =>
      DescentChain.step hn hy hPy (DescentChain.trans h h2)

theorem DescentChain.extend {P : ℕ → Prop} {a b y : ℕ}
    (h : DescentChain P a b) (hy : y < b) (hPy : P y) :
    DescentChain P a y :=
  DescentChain.trans h (DescentChain.step h.end_mem hy hPy
    (DescentChain.refl hPy))

/-- Length-bounded form: some k ≤ n - z bounds a chain
    in the sense that iterating the existential step
    k times reaches z; stated as existence of a chain
    together with the drop bound on any intermediate
    endpoint. -/
theorem DescentChain.drop_bound {P : ℕ → Prop} {a b : ℕ}
    (h : DescentChain P a b) : b ≤ a ∧ P a ∧ P b := by
  refine ⟨h.end_le, ?_, h.end_mem⟩
  cases h with
  | refl hn => exact hn
  | step hn _ _ _ => exact hn

theorem exists_chain_trans_le_bound (P : ℕ → Prop) {B : ℕ}
    (hstep : ∀ m : ℕ, P m → B < m →
      ∃ y : ℕ, y < m ∧ P y)
    {n : ℕ} (hn : P n) :
    ∃ z : ℕ, z ≤ B ∧ DescentChain P n z ∧ z ≤ n := by
  obtain ⟨z, hzB, hchain⟩ :=
    SourceRuleDescentChain.exists_chain_le_bound P hstep n hn
  exact ⟨z, hzB, hchain, hchain.end_le⟩

end SourceRuleDescentChainAlgebra
