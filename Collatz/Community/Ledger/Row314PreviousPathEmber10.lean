import Collatz.Community.Ledger.Row314ExternalBudget
import Collatz.Community.Ledger.Row314PrepaidRank

/-!
# Prepaid jump expansion: previous-path equals old-path at implication level

Let `W` be any old rank and `weight W` its prepaid rank
(`Row314PrepaidRank.weight`); the concrete instance is
`W = Row314PrepaidFrontier.old`, `weight W = Row314ExternalBudget.previous`.
A *prepaid jump* at `b` is a valid `c` with `weight W c < weight W b`
but not `W c < W b`: descending at the prepaid rank while not descending
at the old rank.

- `jump_certificate`: every prepaid jump satisfies the physical floor,
  carries a `Certificate W c`, and lies below `W b`. Otherwise
  `weight W c = W c`, and the descent would already be an old descent.
- `q_of_jump`: under `Below W P b`, a prepaid jump's comparison `Q P c`
  is settled by its certificate, since certificate helpers for `c` are
  also old-below `b`.
- `below_weight_of_expansion`: old `Below` data plus settlement of all
  prepaid jumps gives `Below (weight W) P b`. Together with the landed
  `Row314PrepaidRank.step_iff`, this is the expansion of the
  previous-path/old-path equivalence: the two paths differ exactly by
  prepaid jumps, each settled by a certificate. (There is no
  `Below`-level equivalence in general: `weight W b` can drop strictly
  below `W b`, so old-below helpers need not be weight-below.)
- `previous_path_eq_old_path`: the implication-level equivalence at the
  concrete `previous`/`old` ranks, restating landed `step_iff`.
-/

namespace CollatzConjecture.Row314PreviousPathEmber10

theorem jump_certificate {W : ℕ → ℕ} {c b : ℕ}
    (desc : Row314PrepaidRank.weight W c < Row314PrepaidRank.weight W b)
    (notold : ¬ W c < W b) :
    c ≤ W c ∧ Row314PrepaidRank.Certificate W c ∧ c < W b := by
  by_cases h : c ≤ W c ∧ Row314PrepaidRank.Certificate W c
  · refine ⟨h.1, h.2, ?_⟩
    rw [Row314PrepaidRank.at_prepaid h.1 h.2] at desc
    exact desc.trans_le (Row314PrepaidRank.le_old W b)
  · exfalso
    have eq : Row314PrepaidRank.weight W c = W c := by
      simp [Row314PrepaidRank.weight, h]
    have belowW : Row314PrepaidRank.weight W c < W b :=
      desc.trans_le (Row314PrepaidRank.le_old W b)
    rw [eq] at belowW
    exact notold belowW

theorem q_of_jump {W : ℕ → ℕ} {P : ℕ → Prop} {c b : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (desc : Row314PrepaidRank.weight W c < Row314PrepaidRank.weight W b)
    (notold : ¬ W c < W b)
    (below : Row314CommonRank.Below W P b) :
    ThreeLowPairRank.Q P c := by
  obtain ⟨_, cert, clt⟩ := jump_certificate desc notold
  exact cert P inv (fun y yp yu fit => below y yp yu (fit.trans clt))

theorem below_weight_of_expansion {W : ℕ → ℕ} {P : ℕ → Prop} {b : ℕ}
    (below : Row314CommonRank.Below W P b)
    (jumps : ∀ c, 0 < c → c % 9 = 1 →
      Row314PrepaidRank.weight W c < Row314PrepaidRank.weight W b →
      ¬ W c < W b → ThreeLowPairRank.Q P c) :
    Row314CommonRank.Below (Row314PrepaidRank.weight W) P b := by
  intro c cp cu fee
  by_cases old : W c < W b
  · exact below c cp cu old
  · exact jumps c cp cu fee old

theorem previous_path_eq_old_path {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (b : ℕ) :
    (Row314CommonRank.Below Row314PrepaidFrontier.old P b →
        ThreeLowPairRank.Q P b) ↔
      (Row314CommonRank.Below Row314ExternalBudget.previous P b →
        ThreeLowPairRank.Q P b) :=
  Row314PrepaidRank.step_iff inv b

end CollatzConjecture.Row314PreviousPathEmber10
