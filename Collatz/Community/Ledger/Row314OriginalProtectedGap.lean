import Collatz.Community.Ledger.Row314CommonSparse
import Collatz.Community.Ledger.Row314UnitContacts

namespace CollatzConjecture.Row314OriginalProtectedGap

open Row314CriticalOriginal (old L lp)
open Row314CriticalTransfer (Valid Active Inv)
open Row314CommonRank (Below)
open Row314CommonSparse (cost Moved Paid)
open Row314MixedRank (W)
open ThreeLowPairRank (Q)

/-- Data at the actual original caller, keeping the same invariant predicate. -/
def Gap (P : ℕ → Prop) (b d : ℕ) : Prop :=
  Valid d ∧ Moved d ∧ Below cost P d ∧ Below W P d ∧
    old b ≤ old d ∧ 1917 * (L * d) < 1729 * old b

theorem request {P : ℕ → Prop} {b : ℕ} (inv : Inv P)
    (protected_price : cost b = 1729 * old b) (covered : Paid b)
    (original : Below old P b) (miss : ¬ Q P b) :
    ∃ d, Gap P b d ∧ ¬ Q P d := by
  classical
  have earlier : ∃ c, Valid c ∧ cost c < cost b ∧ ¬ Q P c := by
    by_contra no
    apply miss
    apply covered P inv
    intro c pos res cheaper
    by_contra bad
    exact no ⟨c, ⟨pos, res⟩, cheaper, bad⟩
  obtain ⟨c, vc, cb, bad⟩ := earlier
  have ex : ∃ n, ∃ d, Valid d ∧ cost d = n ∧ ¬ Q P d :=
    ⟨cost c, c, vc, rfl, bad⟩
  obtain ⟨d, valid, eq, failed⟩ := Nat.find_spec ex
  have bound : cost d ≤ cost c :=
    eq.trans_le (Nat.find_min' ex ⟨c, vc, rfl, bad⟩)
  have low : Below cost P d := by
    intro e pos res cheaper
    by_contra wrong
    exact Nat.find_min ex (cheaper.trans_eq eq) ⟨e, ⟨pos, res⟩, rfl, wrong⟩
  have retained : old b ≤ old d := by
    by_contra! cheaper
    exact failed (original d valid.1 valid.2 cheaper)
  have price : cost d < 1729 * old b :=
    (bound.trans_lt cb).trans_eq protected_price
  have drop : cost d < 1729 * old d :=
    price.trans_le (Nat.mul_le_mul_left _ retained)
  have active : Active cost d := ⟨valid, P, inv, low, failed⟩
  rcases Row314CommonSparse.classify active with ⟨_, same⟩ | moved
  · exact ((ne_of_lt drop) same).elim
  · refine ⟨d, ⟨valid, moved, low, ?_, retained, ?_⟩, failed⟩
    · exact Row314CommonSparse.sparse_below inv low moved.exact_cost moved.support
    · exact moved.exact_cost.symm.trans_lt price

theorem recover {P : ℕ → Prop} {b : ℕ} (inv : Inv P)
    (protected_price : cost b = 1729 * old b) (covered : Paid b)
    (original : Below old P b) (solve : ∀ d, Gap P b d → Q P d) : Q P b := by
  by_contra miss
  obtain ⟨d, gap, bad⟩ := request inv protected_price covered original miss
  exact bad (solve d gap)

theorem ray29 {P : ℕ → Prop} {t : ℕ} (inv : Inv P)
    (covered : Paid (Row314Ray29Transfer.B t))
    (original : Below old P (Row314Ray29Transfer.B t))
    (miss : ¬ Q P (Row314Ray29Transfer.B t)) :
    ∃ d, Gap P (Row314Ray29Transfer.B t) d ∧ ¬ Q P d ∧
      1917 * d < 1729 * Row314Ray29Transfer.B t := by
  have pb := Row314CommonSparse.protected_at
    (b := Row314Ray29Transfer.B t) (by unfold Row314Ray29Transfer.B; omega)
  obtain ⟨d, gap, bad⟩ := request inv pb covered original miss
  have price := gap.2.2.2.2.2
  rw [Row314UnitContacts.price29] at price
  rw [mul_left_comm 1917 L, mul_left_comm 1729 L] at price
  exact ⟨d, gap, bad, (Nat.mul_lt_mul_left lp).mp price⟩

#print axioms request
#print axioms recover
#print axioms ray29
end CollatzConjecture.Row314OriginalProtectedGap
