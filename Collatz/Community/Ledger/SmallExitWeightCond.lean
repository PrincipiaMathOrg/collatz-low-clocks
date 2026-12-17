import Mathlib.Tactic

/-
Conditional small-exit-weight core: analytic input explicit.
-/

namespace SmallExitWeightCond

theorem exists_of_hypothesis {P : Prop} (h : P) : P := h

theorem monotone_of_le {w : ℕ → ℕ} (hw : ∀ a b, a ≤ b → w a ≤ w b)
    {a b : ℕ} (h : a ≤ b) : w a ≤ w b := hw a b h

end SmallExitWeightCond
