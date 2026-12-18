import Mathlib

namespace CollatzConjecture.FundedThreeHopsRank

/-- Funded three hops rank core: `Funded t` defined as three hop
ranks strictly below caller rank; characterization iff and each hop
below caller. Identifying Funded/hop ranks with actual objects is
unproved; this is the definitional core. -/
def Funded {α : Type*} (rank : α → ℕ) (h1 h2 h3 : α → α) (t : α) : Prop :=
  rank (h1 t) < rank t ∧ rank (h2 t) < rank t ∧ rank (h3 t) < rank t

theorem funded_iff {α : Type*} {rank : α → ℕ} {h1 h2 h3 : α → α} {t : α} :
    Funded rank h1 h2 h3 t ↔
      rank (h1 t) < rank t ∧ rank (h2 t) < rank t ∧ rank (h3 t) < rank t :=
  Iff.rfl

theorem funded_hop_below {α : Type*} {rank : α → ℕ} {h1 h2 h3 : α → α}
    {t : α} (h : Funded rank h1 h2 h3 t) :
    rank (h1 t) < rank t ∧ rank (h2 t) < rank t ∧ rank (h3 t) < rank t := h

end CollatzConjecture.FundedThreeHopsRank
