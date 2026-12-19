import Collatz.Community.Ledger.Row314ResidualBuyerRank
import Collatz.Community.Ledger.Row314ExternalBudget

/-!
# Rank/`Purchased` dichotomy for transport family `S`

Part `lean-f3a6f7ec3f50`, from note `n-da2f030d35`.

For `B1 = 22957714 + 42467328u`, `B2 = 103309714 + 191102976u`,
`h2 = 358714 + 663552u`, assuming `Source h2` and transport
`Q P B1 → Q P B2` for `T`-invariant `P` (hypothesis, as the part
goal allows; contacts are in note `n-6c993aefb2`):

* external-rank edge iff `previous B1 < previous B2`;
* residual-rank edge iff `previous B1 < previous B2` or
  (`¬ Live B1` and `Supports previous B1 (previous B2)`);
* `B1` witnesses `Purchased B2` iff `¬ previous B1 < previous B2`,
  `¬ Live B1`, and `Supports previous B1 (previous B2)`;
* the `Remaining` obligation at `h2` is discharged outside the bad
  case `¬ previous B1 < previous B2 ∧ (Live B1 ∨ ¬ Supports …)`.
-/

namespace CollatzConjecture.SRankPurchasedDichotomy

open Row314CommonRank (parent Below)

def B1Of (u : ℕ) : ℕ := 22957714 + 42467328 * u

def B2Of (u : ℕ) : ℕ := 103309714 + 191102976 * u

def h2Of (u : ℕ) : ℕ := 358714 + 663552 * u

theorem forms (u : ℕ) :
    B1Of u % 576 = 82 ∧ B2Of u % 576 = 82 ∧ B1Of u % 9 = 1 ∧
    0 < B1Of u ∧ parent (h2Of u) = B2Of u := by
  unfold B1Of B2Of h2Of parent
  omega

theorem live_B2 {u : ℕ}
    (src : Row314ResidualBuyerRank.Source (h2Of u)) :
    Row314ResidualBuyerRank.Live (B2Of u) :=
  ⟨h2Of u, (forms u).2.2.2.2, src⟩

/-- (i) External-rank edge iff `previous B1 < previous B2`. -/
theorem external_edge_iff (u : ℕ) :
    Row314ExternalBudget.rank (B1Of u) <
        Row314ExternalBudget.rank (B2Of u) ↔
      Row314ExternalBudget.previous (B1Of u) <
        Row314ExternalBudget.previous (B2Of u) := by
  rw [Row314ExternalBudget.at_height_one (forms u).1,
    Row314ExternalBudget.at_height_one (forms u).2.1]
  omega

/-- (ii) Residual-rank edge dichotomy. -/
theorem residual_edge_iff {u : ℕ}
    (src : Row314ResidualBuyerRank.Source (h2Of u)) :
    Row314ResidualBuyerRank.rank (B1Of u) <
        Row314ResidualBuyerRank.rank (B2Of u) ↔
      Row314ExternalBudget.previous (B1Of u) <
          Row314ExternalBudget.previous (B2Of u) ∨
        ¬ Row314ResidualBuyerRank.Live (B1Of u) ∧
          Row314CertifiedBudgetRank.Supports
            Row314ExternalBudget.previous (B1Of u)
            (Row314ExternalBudget.previous (B2Of u)) := by
  have h := Row314BudgetRankFusion.edge
    (W := Row314ExternalBudget.previous)
    (M := fun c => ¬ Row314ResidualBuyerRank.Live c)
    (c := B1Of u) (b := B2Of u) (not_not_intro (live_B2 src))
  exact h

/-- (iii) The `B1`-witness clauses for `Purchased B2` hold iff the
Supports subcase. -/
theorem purchased_witness_iff {u : ℕ}
    (src : Row314ResidualBuyerRank.Source (h2Of u)) :
    (0 < B1Of u ∧ B1Of u % 9 = 1 ∧
      ¬ Row314ExternalBudget.rank (B1Of u) <
          Row314ExternalBudget.rank (B2Of u) ∧
      Row314ResidualBuyerRank.rank (B1Of u) <
          Row314ResidualBuyerRank.rank (B2Of u)) ↔
    ¬ Row314ExternalBudget.previous (B1Of u) <
        Row314ExternalBudget.previous (B2Of u) ∧
      ¬ Row314ResidualBuyerRank.Live (B1Of u) ∧
      Row314CertifiedBudgetRank.Supports
        Row314ExternalBudget.previous (B1Of u)
        (Row314ExternalBudget.previous (B2Of u)) := by
  constructor
  · rintro ⟨-, -, hnotext, hres⟩
    have hnotprev : ¬ Row314ExternalBudget.previous (B1Of u) <
        Row314ExternalBudget.previous (B2Of u) := by
      intro hlt
      exact hnotext ((external_edge_iff u).mpr hlt)
    rcases (residual_edge_iff src).mp hres with hlt | ⟨hnlive, hsupp⟩
    · exact absurd hlt hnotprev
    · exact ⟨hnotprev, hnlive, hsupp⟩
  · rintro ⟨hnotprev, hnlive, hsupp⟩
    refine ⟨(forms u).2.2.2.1, (forms u).2.2.1, ?_, ?_⟩
    · intro hlt
      exact hnotprev ((external_edge_iff u).mp hlt)
    · exact (residual_edge_iff src).mpr (Or.inr ⟨hnlive, hsupp⟩)

/-- In the Supports subcase, `B1` witnesses `Purchased B2`
(transport as hypothesis). -/
theorem purchased_of_supports {u : ℕ}
    (src : Row314ResidualBuyerRank.Source (h2Of u))
    (transport : ∀ P : ℕ → Prop,
      (∀ n, P n ↔ P (shortcutStep n)) →
      ThreeLowPairRank.Q P (B1Of u) → ThreeLowPairRank.Q P (B2Of u))
    (hnotprev : ¬ Row314ExternalBudget.previous (B1Of u) <
        Row314ExternalBudget.previous (B2Of u))
    (hnlive : ¬ Row314ResidualBuyerRank.Live (B1Of u))
    (hsupp : Row314CertifiedBudgetRank.Supports
        Row314ExternalBudget.previous (B1Of u)
        (Row314ExternalBudget.previous (B2Of u))) :
    Row314ResidualBuyerRank.Purchased (B2Of u) := by
  obtain ⟨hpos, h9, hnotext, hres⟩ :=
    (purchased_witness_iff src).mpr ⟨hnotprev, hnlive, hsupp⟩
  exact ⟨B1Of u, hpos, h9, hnotext, hres, transport⟩

/-- (iv) Outside the bad case, the `Remaining` obligation at `h2`
is discharged: in the `previous <` case by the Below-rank request
`B1` plus transport, and in the Supports subcase by `Purchased`
contradicting its negation. -/
theorem remaining_discharge {u : ℕ} {P : ℕ → Prop}
    (src : Row314ResidualBuyerRank.Source (h2Of u))
    (transport : ∀ P : ℕ → Prop,
      (∀ n, P n ↔ P (shortcutStep n)) →
      ThreeLowPairRank.Q P (B1Of u) → ThreeLowPairRank.Q P (B2Of u))
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (notPurchased : ¬ Row314ResidualBuyerRank.Purchased (B2Of u))
    (below : Below Row314ResidualBuyerRank.rank P (B2Of u))
    (notBad : ¬ (¬ Row314ExternalBudget.previous (B1Of u) <
          Row314ExternalBudget.previous (B2Of u) ∧
        (Row314ResidualBuyerRank.Live (B1Of u) ∨
          ¬ Row314CertifiedBudgetRank.Supports
            Row314ExternalBudget.previous (B1Of u)
            (Row314ExternalBudget.previous (B2Of u))))) :
    ThreeLowPairRank.Q P (B2Of u) := by
  by_cases hprev : Row314ExternalBudget.previous (B1Of u) <
      Row314ExternalBudget.previous (B2Of u)
  · have hres : Row314ResidualBuyerRank.rank (B1Of u) <
        Row314ResidualBuyerRank.rank (B2Of u) :=
      (residual_edge_iff src).mpr (Or.inl hprev)
    exact transport P inv
      (below (B1Of u) (forms u).2.2.2.1 (forms u).2.2.1 hres)
  · have hnlive : ¬ Row314ResidualBuyerRank.Live (B1Of u) := by
      intro hlive
      exact notBad ⟨hprev, Or.inl hlive⟩
    have hsupp : Row314CertifiedBudgetRank.Supports
        Row314ExternalBudget.previous (B1Of u)
        (Row314ExternalBudget.previous (B2Of u)) := by
      by_contra hnsupp
      exact notBad ⟨hprev, Or.inr hnsupp⟩
    exact absurd
      (purchased_of_supports src transport hprev hnlive hsupp)
      notPurchased

#print axioms external_edge_iff
#print axioms residual_edge_iff
#print axioms purchased_witness_iff
#print axioms remaining_discharge

end CollatzConjecture.SRankPurchasedDichotomy
