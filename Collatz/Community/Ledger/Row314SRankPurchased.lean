import Collatz.Community.Ledger.Row314ResidualBuyerRank

/-!
# S rank/Purchased dichotomy (lean-f3a6f7ec3f50)

Verification/formalization of jackrichardson's paper audit `n-da2f030d35`
of the explicit transport family S from `n-6c993aefb2`; not a new
mechanism.  For `u ≥ 0`, with
`B1 u = 22957714 + 42467328u`, `B2 u = 103309714 + 191102976u` and
`h2 u = 358714 + 663552u` (so `parent (h2 u) = B2 u`), assuming
`Row314ResidualBuyerRank.Source (h2 u)` and the transport implication
`∀ P invariant, Q P (B1 u) → Q P (B2 u)` as an explicit hypothesis:

1. `Row314ExternalBudget.rank (B1 u) < Row314ExternalBudget.rank (B2 u)`
   iff `previous (B1 u) < previous (B2 u)`;
2. `Row314ResidualBuyerRank.rank (B1 u) < Row314ResidualBuyerRank.rank (B2 u)`
   iff `previous (B1 u) < previous (B2 u)` or
   (`¬Live (B1 u)` and `Supports previous (B1 u) (previous (B2 u))`);
3. `B1 u` witnesses `Row314ResidualBuyerRank.Purchased (B2 u)` (the
   Purchased clauses with witness `c = B1 u`) iff
   `¬previous (B1 u) < previous (B2 u)`, `¬Live (B1 u)` and Supports;
4. outside the bad case
   `¬previous (B1 u) < previous (B2 u) ∧ (Live (B1 u) ∨ ¬Supports …)`,
   the Remaining obligation at `h2 u` is discharged: from
   `¬Purchased (B2 u)` and `Below rank P (B2 u)` one gets `Q P (B2 u)`.
   The bad case is exactly `¬rank (B1 u) < rank (B2 u)` together with
   `B1 u` not being a Purchased witness.

Explicit remaining links, not proved here: `Source (h2 u)` for any `u`,
the transport implication itself (contacts formalized separately in the
transport-family draft), the previous comparison, `Live (B1 u)`
(equivalently `Source (h1 u)`), the Supports certificate, Purchased via
some other witness, and both row-314 callbacks.  Neither callback is
discharged; Collatz is not proved.
-/

namespace CollatzConjecture.Row314SRankPurchased

open Row314CommonRank (Below parent)
open Row314ExternalBudget (previous)
open Row314ResidualBuyerRank (Live Source Purchased rank)
open ThreeLowPairRank (Q)

/-- Donor progression of family S (`n-6c993aefb2`). -/
def B1 (u : ℕ) : ℕ := 22957714 + 42467328 * u

/-- Buyer progression of family S (`n-6c993aefb2`). -/
def B2 (u : ℕ) : ℕ := 103309714 + 191102976 * u

/-- Parent index of the buyer: `parent (h2 u) = B2 u`. -/
def h2 (u : ℕ) : ℕ := 358714 + 663552 * u

/-- The Purchased clauses of `Row314ResidualBuyerRank.Purchased (B2 u)`
with the specific witness `c = B1 u`. -/
def Witness (u : ℕ) : Prop :=
  0 < B1 u ∧ (B1 u) % 9 = 1 ∧
    ¬Row314ExternalBudget.rank (B1 u) < Row314ExternalBudget.rank (B2 u) ∧
    rank (B1 u) < rank (B2 u) ∧
    ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → Q P (B1 u) → Q P (B2 u)

/-- The bad case of `n-da2f030d35` (4): this donor gives no edge. -/
def Bad (u : ℕ) : Prop :=
  ¬previous (B1 u) < previous (B2 u) ∧
    (Live (B1 u) ∨ ¬Row314CertifiedBudgetRank.Supports previous (B1 u) (previous (B2 u)))

theorem parent_h2 (u : ℕ) : parent (h2 u) = B2 u := by
  show 82 + 288 * h2 u = B2 u
  unfold h2 B2; omega

theorem B1_pos (u : ℕ) : 0 < B1 u := by unfold B1; omega

theorem B1_mod576 (u : ℕ) : (B1 u) % 576 = 82 := by
  unfold B1; omega

theorem B2_mod576 (u : ℕ) : (B2 u) % 576 = 82 := by
  unfold B2; omega

theorem B1_mod9 (u : ℕ) : (B1 u) % 9 = 1 := by
  unfold B1; omega

theorem live_B2 {u : ℕ} (src : Source (h2 u)) : Live (B2 u) :=
  ⟨h2 u, parent_h2 u, src⟩

/-- (1) External rank comparison on S is exactly the previous comparison:
both points are at height one, so each external rank is `2 * previous + 1`. -/
theorem external_rank_lt_iff (u : ℕ) :
    Row314ExternalBudget.rank (B1 u) < Row314ExternalBudget.rank (B2 u) ↔
      previous (B1 u) < previous (B2 u) := by
  rw [Row314ExternalBudget.at_height_one (B1_mod576 u),
    Row314ExternalBudget.at_height_one (B2_mod576 u)]
  omega

/-- (2) Residual-buyer rank comparison on S, via the fusion edge at the
protected (Live) buyer `B2 u`. -/
theorem rank_lt_iff {u : ℕ} (src : Source (h2 u)) :
    rank (B1 u) < rank (B2 u) ↔
      previous (B1 u) < previous (B2 u) ∨
        (¬Live (B1 u) ∧
          Row314CertifiedBudgetRank.Supports previous (B1 u) (previous (B2 u))) :=
  Row314BudgetRankFusion.edge (W := previous) (M := fun c => ¬Live c)
    (c := B1 u) (b := B2 u) (not_not_intro (live_B2 src))

/-- (3) `B1 u` is a Purchased witness for `B2 u` exactly in the Supports
subcase: not already affordable at external rank, not Live, and supported.
The transport implication is an explicit hypothesis. -/
theorem witness_iff {u : ℕ} (src : Source (h2 u))
    (transport : ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      Q P (B1 u) → Q P (B2 u)) :
    Witness u ↔
      ¬previous (B1 u) < previous (B2 u) ∧ ¬Live (B1 u) ∧
        Row314CertifiedBudgetRank.Supports previous (B1 u) (previous (B2 u)) := by
  constructor
  · rintro ⟨-, -, notExt, rankLt, -⟩
    have notPrev : ¬previous (B1 u) < previous (B2 u) :=
      fun h => notExt ((external_rank_lt_iff u).mpr h)
    refine ⟨notPrev, ?_⟩
    rcases (rank_lt_iff src).mp rankLt with prevLt | rest
    · exact absurd prevLt notPrev
    · exact rest
  · rintro ⟨notPrev, notLive, supports⟩
    refine ⟨B1_pos u, B1_mod9 u, fun h => notPrev ((external_rank_lt_iff u).mp h),
      (rank_lt_iff src).mpr (Or.inr ⟨notLive, supports⟩), transport⟩

/-- A witness in the sense above gives `Purchased (B2 u)`. -/
theorem purchased_of_witness {u : ℕ} (wit : Witness u) : Purchased (B2 u) :=
  ⟨B1 u, wit.1, wit.2.1, wit.2.2.1, wit.2.2.2.1, wit.2.2.2.2⟩

/-- The bad case is exactly: no rank edge from `B1 u`, and `B1 u` is not a
Purchased witness. -/
theorem bad_iff {u : ℕ} (src : Source (h2 u))
    (transport : ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      Q P (B1 u) → Q P (B2 u)) :
    Bad u ↔ ¬rank (B1 u) < rank (B2 u) ∧ ¬Witness u := by
  unfold Bad
  rw [rank_lt_iff src, witness_iff src transport]
  constructor
  · rintro ⟨notPrev, liveOrNotSupports⟩
    constructor
    · rintro (prevLt | ⟨notLive, supports⟩)
      · exact notPrev prevLt
      · rcases liveOrNotSupports with live | notSupports
        · exact notLive live
        · exact notSupports supports
    · rintro ⟨-, notLive, supports⟩
      rcases liveOrNotSupports with live | notSupports
      · exact notLive live
      · exact notSupports supports
  · rintro ⟨notRank, notWitness⟩
    have notPrev : ¬previous (B1 u) < previous (B2 u) :=
      fun h => notRank (Or.inl h)
    refine ⟨notPrev, ?_⟩
    by_cases live : Live (B1 u)
    · exact Or.inl live
    · right
      intro supports
      exact notWitness ⟨notPrev, live, supports⟩

/-- (4) Outside the bad case the Remaining obligation at `h2 u` is
discharged.  In the `previous <` subcase `B1 u` is an eligible Below-rank
request and transport gives `Q P (B2 u)` directly (coverage without the
Purchased label); in the Supports subcase `Purchased (B2 u)` holds,
contradicting the Remaining hypothesis. -/
theorem remaining_at_h2_of_not_bad {u : ℕ} (src : Source (h2 u))
    (transport : ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      Q P (B1 u) → Q P (B2 u))
    (notBad : ¬Bad u) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (notPurchased : ¬Purchased (B2 u))
    (below : Below rank P (B2 u)) : Q P (B2 u) := by
  by_cases prevLt : previous (B1 u) < previous (B2 u)
  · exact transport P inv
      (below (B1 u) (B1_pos u) (B1_mod9 u) ((rank_lt_iff src).mpr (Or.inl prevLt)))
  · have notLive : ¬Live (B1 u) := by
      intro live
      exact notBad ⟨prevLt, Or.inl live⟩
    have supports :
        Row314CertifiedBudgetRank.Supports previous (B1 u) (previous (B2 u)) := by
      exact Classical.byContradiction (fun notSupports =>
        notBad ⟨prevLt, Or.inr notSupports⟩)
    exact absurd
      (purchased_of_witness ((witness_iff src transport).mpr ⟨prevLt, notLive, supports⟩))
      notPurchased

#print axioms external_rank_lt_iff
#print axioms rank_lt_iff
#print axioms witness_iff
#print axioms bad_iff
#print axioms remaining_at_h2_of_not_bad

end CollatzConjecture.Row314SRankPurchased
