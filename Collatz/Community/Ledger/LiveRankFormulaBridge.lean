import Collatz.Community.Ledger.Row314ResidualBuyerRank

namespace CollatzConjecture.LiveRankFormulaBridge

open Row314CommonRank (Below)
open Row314ExternalBudget (previous)
open Row314ResidualBuyerRank (Live rank)

/-- A live residual buyer is protected in its own certified-budget rank:
the repricing set is `fun c => ¬Live c`, so a live buyer is not repriced
and its rank is exactly `2 * previous b + 1`. -/
theorem live_rank_eq {b : ℕ} (live : Live b) : rank b = 2 * previous b + 1 :=
  Row314CertifiedBudgetRank.at_protected (fun notLive => notLive live)

/-- For live buyers, equality of the previous budget is exactly equality
of the live rank. -/
theorem previous_eq_iff_rank_eq {b b' : ℕ} (live : Live b) (live' : Live b') :
    previous b = previous b' ↔ rank b = rank b' := by
  rw [live_rank_eq live, live_rank_eq live']
  omega

/-- For live buyers, strict order of previous budgets is exactly strict
order of live ranks. -/
theorem previous_lt_iff_rank_lt {b b' : ℕ} (live : Live b) (live' : Live b') :
    previous b < previous b' ↔ rank b < rank b' := by
  rw [live_rank_eq live, live_rank_eq live']
  omega

/-- For live buyers, weak order of previous budgets is exactly weak
order of live ranks. -/
theorem previous_le_iff_rank_le {b b' : ℕ} (live : Live b) (live' : Live b') :
    previous b ≤ previous b' ↔ rank b ≤ rank b' := by
  rw [live_rank_eq live, live_rank_eq live']
  omega

/-- Equal previous budgets give the same `Below` hypothesis at the live
rank. This is the equal-rank transfer used by the bridge, with no extra
payment or closure assumption. -/
theorem below_iff_of_previous_eq {P : ℕ → Prop} {b b' : ℕ}
    (live : Live b) (live' : Live b') (eq : previous b = previous b') :
    Below rank P b ↔ Below rank P b' := by
  have rankEq : rank b = rank b' := (previous_eq_iff_rank_eq live live').mp eq
  unfold Below
  constructor
  · intro below c cp cu fee
    exact below c cp cu (rankEq ▸ fee)
  · intro below c cp cu fee
    exact below c cp cu (rankEq.symm ▸ fee)

/-- Conditional Close bridge. `Close` is not a landed definition in the
residual-buyer rank file, so the only honest form is conditional: if a
closure predicate depends only on the live rank, then live buyers with
equal previous budgets have equivalent closure. -/
theorem close_iff_of_previous_eq {Close : ℕ → Prop}
    (rankOnly : ∀ x y : ℕ, rank x = rank y → (Close x ↔ Close y))
    {b b' : ℕ} (live : Live b) (live' : Live b')
    (eq : previous b = previous b') :
    Close b ↔ Close b' :=
  rankOnly b b' ((previous_eq_iff_rank_eq live live').mp eq)

end CollatzConjecture.LiveRankFormulaBridge
