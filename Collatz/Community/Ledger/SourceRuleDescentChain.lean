import Mathlib

/- [lean-i] BACKUP do-not-submit until SourceRuleDescentCore
   stage verdict collected (one in-flight check discipline,
   driver v5 stage order). Finite descent chain for
   lean-0bbef7abaf72 concrete remainder: iterating a
   SourceRule-style descent step (smaller P-element above
   a bound B) yields an explicit finite chain from n down
   to an element at or below B, every step strictly
   decreasing and staying in P. This is the path-existence
   half of extracting a finite request path to a component
   minimum; the component graph, actual requests/pivots,
   incidence identification and StepOnS are NOT
   established. Collatz not proved. -/

namespace SourceRuleDescentChain

/-- A finite strictly decreasing chain inside P from
    the first endpoint to the second. -/
inductive DescentChain (P : ℕ → Prop) : ℕ → ℕ → Prop where
  | refl {n : ℕ} (hn : P n) : DescentChain P n n
  | step {n y z : ℕ} (hn : P n) (hy : y < n) (hPy : P y)
      (h : DescentChain P y z) : DescentChain P n z

/-- The final endpoint of a descent chain lies in P. -/
theorem DescentChain.end_mem {P : ℕ → Prop} {n z : ℕ}
    (h : DescentChain P n z) : P z := by
  induction h with
  | refl hn => exact hn
  | step _ _ _ _ ih => exact ih

/-- The final endpoint of a descent chain is at or
    below the initial endpoint. -/
theorem DescentChain.end_le {P : ℕ → Prop} {n z : ℕ}
    (h : DescentChain P n z) : z ≤ n := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step _ hy _ _ ih => omega

/-- Descent above a bound yields an explicit finite
    chain from n to some element at or below B.
    Consumer form: B = 1, P carrying positivity and
    invariance, gives a finite request path to the
    minimum. -/
theorem exists_chain_le_bound (P : ℕ → Prop) {B : ℕ}
    (hstep : ∀ m : ℕ, P m → B < m →
      ∃ y : ℕ, y < m ∧ P y) :
    ∀ n : ℕ, P n →
      ∃ z : ℕ, z ≤ B ∧ DescentChain P n z := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih hn
  by_cases hB : n ≤ B
  · exact ⟨n, hB, DescentChain.refl hn⟩
  · push_neg at hB
    obtain ⟨y, hy, hPy⟩ := hstep n hn hB
    obtain ⟨z, hzB, hchain⟩ := ih y hy hPy
    exact ⟨z, hzB, DescentChain.step hn hy hPy hchain⟩

end SourceRuleDescentChain
