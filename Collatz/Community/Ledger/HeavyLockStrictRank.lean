import Collatz.Community.Ledger.HeavyLockSeedStrict
import Collatz.Community.Ledger.HeavyLockDeepSeedRank
import Collatz.Community.Ledger.HeavyLockOriginalPrice
import Collatz.Community.Ledger.Row314PaidCrossed
namespace CollatzConjecture.HeavyLockStrictRank
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314CommonRank (parent)
open HeavyLockOriginalPrice (Mark cost)
open HeavyLockSeedGeometry (Seed Valid b e)

open HeavyLockSeedWindow (Unequal)
open HeavyLockDeepSeedRank (row_bounds)
set_option exponentiation.threshold 10000
theorem cofinal (extra : ℕ→Prop) {s : Seed} (v : Valid s) (different : Unequal s) (floor G : ℕ) :
    ∃ t, floor≤t ∧ e s t%2^(s.atDepth+1)=2^s.atDepth ∧
      (∀ i j, i≤G → j≤G → shortcutStep^[i] (b s t)≠shortcutStep^[j] (9*b s t-1)) ∧
      ∀ h, parent h=b s t → Row314PaidCrossed.PaidCrossed (cost extra) h := by
  obtain ⟨t,u,tg,_,lock,_,wall,fit,lo,hi⟩ :=
    HeavyLockSeedStrict.purchase v different floor G 2000 (2^1137) (by decide)
      HeavyLockNegativeCompression.universal_factor
  refine ⟨t,tg,lock,wall,?_⟩
  intro h hb
  have c : b s u%576=82 := by unfold b;omega
  have a : b s t%576=82 := by unfold b;omega
  have funds := ((row_bounds extra c).2.trans_lt fit).trans_le (row_bounds extra a).1
  apply Or.inl; apply Or.inr; apply Or.inr; apply Or.inl
  refine ⟨b s u,by unfold b;omega,by omega,by simpa only [hb] using funds,
    ⟨s.leftClock,s.leftClock+2000,?_⟩,⟨s.rightClock,s.rightClock+2000,?_⟩⟩
  · simpa only [hb] using lo
  · simpa only [hb] using hi


theorem original {s : Seed} (v : Valid s) (different : Unequal s) (floor G : ℕ) :
    ∃ t, floor≤t ∧ e s t%2^(s.atDepth+1)=2^s.atDepth ∧
      (∀ i j, i≤G → j≤G → shortcutStep^[i] (b s t)≠shortcutStep^[j] (9*b s t-1)) ∧
      ∀ h, parent h=b s t → Row314PaidCrossed.PaidCrossed Row314CrossedFloorBatchCriterion.weight h :=
  cofinal _ v different floor G
#print axioms original
end CollatzConjecture.HeavyLockStrictRank
