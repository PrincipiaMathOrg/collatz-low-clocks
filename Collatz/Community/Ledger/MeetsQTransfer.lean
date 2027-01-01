import Collatz.Community.Ledger.Row314SmallerTransfers

/-! Public Meets Q-transfer packaging (lean-927e889fa310, from
thinking-k note n-a55c59cfc5, a068 shape B slice2).

`Row314CommonRank.meet_labels` and `Row314SmallerTransfers.meet_labels`
are private.  This file publishes the abstract transfer with NO
Below/price/stock hypotheses: for a shortcutStep-invariant predicate
`P`, `Meets d c` and `Meets (9*d-1) (9*c-1)` (in the
`Row314SmallerTransfers.Meets` sense) plus `Q P c` imply `Q P d`,
where `Q P x` is `ThreeLowPairRank.Q`, i.e. `P x <-> P (9*x-1)`.
Consumer: a068 shapes B/C Q-transfer (think-6a5cdf9e5a12 /
think-69d8a07ccb62), where `Q P c` comes from the AtStock range.
The Meets-existence half for concrete windows remains open; nothing
here proves Below, price, or stock facts. -/

namespace CollatzConjecture.MeetsQTransfer

open Row314SmallerTransfers (Meets)
open ThreeLowPairRank (Q)

/-- Invariance of `P` under one shortcut step, as in the delegate. -/
def Inv (P : ℕ → Prop) : Prop := ∀ n, P n ↔ P (shortcutStep n)

/-- An invariant predicate has the same truth value at every iterate. -/
theorem inv_iterate {P : ℕ → Prop} (inv : Inv P) (k n : ℕ) :
    P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (inv _)

/-- Public form of the private `meet_labels`: meeting trajectories
carry the same invariant-predicate label. -/
theorem meets_label {P : ℕ → Prop} (inv : Inv P) {a b : ℕ}
    (m : Meets a b) : P a ↔ P b := by
  obtain ⟨i, j, e⟩ := m
  exact (inv_iterate inv i a).trans (e ▸ (inv_iterate inv j b).symm)

/-- `Meets` is reflexive. -/
theorem meets_refl (a : ℕ) : Meets a a := ⟨0, 0, rfl⟩

/-- `Meets` is symmetric. -/
theorem meets_symm {a b : ℕ} (m : Meets a b) : Meets b a := by
  obtain ⟨i, j, e⟩ := m
  exact ⟨j, i, e.symm⟩

/-- `Meets` is transitive: iterate counts add. -/
theorem meets_trans {a b c : ℕ} (m₁ : Meets a b) (m₂ : Meets b c) :
    Meets a c := by
  obtain ⟨i, j, e₁⟩ := m₁
  obtain ⟨k, l, e₂⟩ := m₂
  refine ⟨k + i, j + l, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, e₁, ← e₂,
    ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm k j]

/-- The Q-transfer packaging: `Meets d c`, `Meets (9*d-1) (9*c-1)`,
invariance, and `Q P c` imply `Q P d`.  No Below/price/stock
hypothesis. -/
theorem q_transfer {P : ℕ → Prop} (inv : Inv P) {d c : ℕ}
    (lo : Meets d c) (hi : Meets (9 * d - 1) (9 * c - 1))
    (qc : Q P c) : Q P d :=
  (meets_label inv lo).trans (qc.trans (meets_label inv hi).symm)

/-- The same transfer read in the other direction: `Q P d` implies
`Q P c` under the same two meetings. -/
theorem q_transfer_symm {P : ℕ → Prop} (inv : Inv P) {d c : ℕ}
    (lo : Meets d c) (hi : Meets (9 * d - 1) (9 * c - 1))
    (qd : Q P d) : Q P c :=
  q_transfer inv (meets_symm lo) (meets_symm hi) qd

/-- Iff form: under the two meetings, `Q P d` and `Q P c` are
equivalent. -/
theorem q_transfer_iff {P : ℕ → Prop} (inv : Inv P) {d c : ℕ}
    (lo : Meets d c) (hi : Meets (9 * d - 1) (9 * c - 1)) :
    Q P d ↔ Q P c :=
  ⟨q_transfer_symm inv lo hi, q_transfer inv lo hi⟩

end CollatzConjecture.MeetsQTransfer
