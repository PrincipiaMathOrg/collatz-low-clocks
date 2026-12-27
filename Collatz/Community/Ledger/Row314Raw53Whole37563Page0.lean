import Collatz.Community.Ledger.Row314RegisteredCarryCharts
import Collatz.Community.Ledger.Row314SignedFloorBuyer
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Raw53Whole37563
open Row314RegisteredCarryCharts (FootEntry UsedEntry Chart buyer)
open Row314DirectAffineCoupons (stock)
open Row314Shared54Coupons (priced)
set_option maxRecDepth 50000
set_option maxHeartbeats 1600000

private def foot_b81_37_0 : FootEntry :=
  ⟨⟨544690,373248⟩, Row314FootRank.b81_37[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_37, .b81_37, .of81_37, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace2187_1834_13 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace2187_1834[13]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace2187_1834, .breplace2187_1834, List.getElem_mem (by decide +kernel)⟩⟩

private def c0 : Chart := ⟨foot_b81_37_0,unit_replace2187_1834_13,(7452766190707146620,18446744073709551616),(9211335166126690,22799473113563136),214710,531441,77,false⟩

theorem chart0 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (214710+531441*k))) :
    ThreeLowPairRank.Q P (buyer (214710+531441*k)) :=
  Row314RegisteredCarryCharts.original c0 (by decide +kernel) k inv below

private def foot_b81_64_0 : FootEntry :=
  ⟨⟨669106,373248⟩, Row314FootRank.b81_64[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_64, .b81_64, .of81_64, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def c1 : Chart := ⟨foot_b81_64_0,unit_replace2187_1834_13,(13601680881943663825,18446744073709551616),(16811159537314402,22799473113563136),391857,531441,77,false⟩

theorem chart1 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (391857+531441*k))) :
    ThreeLowPairRank.Q P (buyer (391857+531441*k)) :=
  Row314RegisteredCarryCharts.original c1 (by decide +kernel) k inv below

theorem wallet2 (k : ℕ) : stock (63621121547498439239237292850 + 178263365657094759585473888256 * k) = (63621121547498439239237292850 + 178263365657094759585473888256 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨470098,419904⟩,Row314JointCheap.book729_87,.of729_87,Row314JointCheap.book729_87[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(210673019447255264517 + 590295810358705651712 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b6561_5173,.of6561_5173,Row314FootRank.b6561_5173[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (470098+419904*(210673019447255264517 + 590295810358705651712 * k)) % 2415919104 = 4320818578 % 2415919104
    omega
  · change (63621121547498439239237292850 + 178263365657094759585473888256 * k) = 338088754+301989888*(210673019447255264517 + 590295810358705651712 * k)
    omega


theorem chart2 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (569004+1594323*k))) :
    ThreeLowPairRank.Q P (buyer (569004+1594323*k)) :=
  Row314SignedFloorBuyer.original 569004 1594323 (63621121547498439239237292850,178263365657094759585473888256) 94 false .zero wallet2 (by decide +kernel) k True.intro inv below

#print axioms chart0
#print axioms chart1
#print axioms chart2
end CollatzConjecture.Row314Raw53Whole37563
