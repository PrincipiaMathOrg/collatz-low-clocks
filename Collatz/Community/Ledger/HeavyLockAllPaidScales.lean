import Collatz.Community.Ledger.HeavyLockOriginalPopulation
import Collatz.Community.Ledger.HeavyLockPureFamilies
import Collatz.Community.Ledger.HeavyLockPurchased
namespace CollatzConjecture.HeavyLockAllPaidScales
open HeavyLockFloorBook HeavyLockEveryDepth HeavyLockPureLogBook
open HeavyLockDisjointScales (atIdx existsIdx)
open Row314CommonRank (parent)
open Row314CrossedFloorBatchCriterion (weight)
set_option maxHeartbeats 10000000
set_option maxRecDepth 40000

def exit (t : ℕ) : Prop := ∀ h, parent h=B t → Row314PaidCrossed.PaidCrossed weight h
def wall (t : ℕ) : Prop := ∀ i j, i ≤ max 768 (B t).log2 → j ≤ max 768 (B t).log2 →
  shortcutStep^[i] (B t)≠shortcutStep^[j] (9*B t-1)

theorem fixed_cofactor {x : Plate} (mem : x∈plates) {c : ℕ} (hc : Usable c) (floor : ℕ) :
    ∃ t H, floor≤t ∧ floor≤H ∧ 940+6561*Qparam t=2^H*c ∧ Hit x t ∧ wall t ∧ exit t := by
  obtain ⟨t,H,tg,hg,lock,hit,no⟩:=HeavyLockPureFamilies.funded_class mem hc floor
  exact ⟨t,H,tg,hg,lock,hit,no,fun _ src=>HeavyLockPurchased.original mem src hit⟩

theorem every (H : ℕ) (deep : 3000≤H) :
    ∃ T : Fin 45 × Fin (population H) → ℕ, Function.Injective T ∧
      ∀ v, ∃ c, c%2=1 ∧ 940+6561*Qparam (T v)=2^H*c ∧
        Hit (atIdx v.1) (T v) ∧ wall (T v) ∧ exit (T v) := by
  obtain ⟨T,inj,each⟩:=HeavyLockDisjointScales.every H deep
  refine ⟨T,inj,?_⟩
  intro v
  obtain ⟨c,odd,eq,hit,no⟩:=each v
  exact ⟨c,odd,eq,hit,no,fun _ src=>HeavyLockPurchased.original (existsIdx v.1) src hit⟩

#print axioms every
#print axioms fixed_cofactor
end CollatzConjecture.HeavyLockAllPaidScales
