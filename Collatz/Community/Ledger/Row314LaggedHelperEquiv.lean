import Collatz.Community.Ledger.Row314LaggedHelperRank

namespace CollatzConjecture.Row314LaggedHelperEquiv
/-! For think-f8608bcaabd3: a lagged helper whose two arms meet the caller's is an
equivalent comparison. If its previous price is not below the caller's, it is cheaper
exactly when the caller supports itself at its own price. -/
open Row314ResidualBuyerRank (Live rank)
open Row314ExternalBudget (previous)
open Row314CertifiedBudgetRank (Supports)
open ThreeLowPairRank (Q)

theorem supports_congr {W : ℕ → ℕ} {b c k : ℕ}
    (meet : ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → (Q P c ↔ Q P b)) :
    Supports W c k ↔ Supports W b k := by
  constructor
  · intro h P inv below
    exact (meet P inv).mp (h P inv below)
  · intro h P inv below
    exact (meet P inv).mpr (h P inv below)

theorem denied_helper_iff {b c : ℕ} (live : Live b) (off : ¬Live c)
    (meet : ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → (Q P c ↔ Q P b))
    (denied : ¬previous c < previous b) :
    rank c < rank b ↔ Supports previous b (previous b) := by
  rw [Row314LaggedHelperRank.rank_lt_iff live off, supports_congr meet]
  constructor
  · rintro (h|h)
    · exact (denied h).elim
    · exact h
  · intro h
    exact Or.inr h

#print axioms supports_congr

#print axioms denied_helper_iff
end CollatzConjecture.Row314LaggedHelperEquiv
