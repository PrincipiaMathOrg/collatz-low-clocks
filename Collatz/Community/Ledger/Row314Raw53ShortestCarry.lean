import Collatz.Community.Ledger.Row314RegisteredCarryCharts
import Collatz.Community.Ledger.Row314Raw53Original6696

namespace CollatzConjecture.Row314Raw53ShortestCarry

open Row314RegisteredCarryCharts (Chart FootEntry UsedEntry source buyer)
open Row314Raw53NativePhases (raw)
open Row314Raw53Original6696 (Guard guards signedBuyer same_buyer)
set_option maxRecDepth 50000
set_option maxHeartbeats 1800000

private def foot_b243_203_4 : FootEntry :=
  ⟨⟨2056114,1119744⟩, Row314FootRank.b243_203[4]'(by decide +kernel),
    ⟨Row314FootRank.b243_203, .b243_203, .of243_203, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_462_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_462[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_462, .breplace729_462, List.getElem_mem (by decide +kernel)⟩⟩

private def fundedChart : Chart := ⟨foot_b243_203_4,unit_replace729_462_0,(4215796292201,4398046511104),(222317382595,231928233984),371366209,387420489,48,false⟩

theorem raw_original (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (371366209+387420489*k))) :
    ThreeLowPairRank.Q P (buyer (371366209+387420489*k)) :=
  Row314RegisteredCarryCharts.original fundedChart (by decide +kernel) k inv below

theorem original (g : Guard) (hg : g∈guards) (i : ℕ)
    (addr : (raw g.nativeRow i)%387420489=371366209) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (signedBuyer g i)) :
    ThreeLowPairRank.Q P (signedBuyer g i) := by
  rw [same_buyer _ hg] at prior ⊢
  have eq : raw g.nativeRow i = 371366209+387420489*((raw g.nativeRow i)/387420489) := by omega
  rw [eq] at prior ⊢
  exact raw_original _ inv prior

#print axioms raw_original
#print axioms original
end CollatzConjecture.Row314Raw53ShortestCarry
