import Collatz.Community.Ledger.WalletSourceEmptiness

namespace CollatzConjecture.Row314BoundedSourceEmptiness

open Row314CommonRank (parent Paid)
open Row314ResidualBuyerRank (Source)
open Row314PrepaidFrontier (old)
open RayFortyClass1841 (Mark)
open WalletFirstOriginalFloor (first)
open WalletGlobalMarkFailure (cheap left right)
open Row314BatchRetainedShield (stock K)
open Row314TwoFamilyIndependentFootprints (Shield)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

theorem shield_pay_local {h : ℕ} (one : (parent h) % 576 = 82) (sh : Shield (parent h))
    (nm : ¬Mark Extra (parent h))
    (l : ShortcutReachesOne (parent h)) (r : ShortcutReachesOne (9 * parent h - 1)) :
    Paid old h := by
  classical
  have bound : old first ≤ K * stock first := Row314BatchMixedPrice.ceiling Extra first
  rw [cheap] at bound
  have rate : old (parent h) = K * (2 ^ 30 * parent h) :=
    (Row314CostlyTerminalLift.at_retained nm).trans (congrArg (K * ·) (shield_stock one sh))
  have fit : first < 2 ^ 30 * parent h := by unfold first parent; omega
  obtain ⟨i, li⟩ := l
  obtain ⟨j, rj⟩ := r
  refine Or.inr (Or.inr (Or.inl ⟨first, by decide, by decide, ?_,
    ⟨i, 46, li.trans left.symm⟩, ⟨j, 130, rj.trans right.symm⟩⟩))
  rw [rate]
  exact bound.trans_lt (Nat.mul_lt_mul_of_pos_left fit (Nat.succ_pos _))

theorem not_source_of_not_mark_shield {h : ℕ} (nm : ¬Mark Extra (parent h))
    (reach : Shield (parent h) → ShortcutReachesOne (parent h) ∧
      ShortcutReachesOne (9 * parent h - 1)) : ¬Source h := by
  intro s
  have sh : Shield (parent h) := by
    rcases s.stalled with ⟨_, sh⟩ | ⟨hm, _⟩
    · exact sh
    · exact (nm hm).elim
  exact s.crossed (Or.inl (shield_pay_local
    (Row314CostedPointed.only_height_one s.callback).1 sh nm (reach sh).1 (reach sh).2))

theorem not_source_of_bounds {B h : ℕ} (hb : parent h ≤ B)
    (hmark : ∀ c, c ≤ B → ¬Mark Extra c)
    (hreach : ∀ j, parent j ≤ B → Shield (parent j) →
      ShortcutReachesOne (parent j) ∧ ShortcutReachesOne (9 * parent j - 1)) :
    ¬Source h :=
  not_source_of_not_mark_shield (hmark _ hb) (hreach h hb)

#print axioms shield_pay_local
#print axioms not_source_of_not_mark_shield
#print axioms not_source_of_bounds

end CollatzConjecture.Row314BoundedSourceEmptiness
