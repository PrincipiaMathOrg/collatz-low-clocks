import Collatz.Ledger.TriplingLateClockEightyRangeCharts

namespace CollatzConjecture

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

private def clock76LowFamily : TriplingAffineCofactorFamily := ⟨2187, 2157, 2 ^ 29, 2, 5, 1458, 1247⟩

private def clock76LowCharts : List TriplingAffineCofactorChart := [
  ⟨1, 0, [⟨736560, 11, 0, 3, false, 2, 11, true⟩, ⟨1473093, 12, 0, 3, false, 11, 12, true⟩, ⟨207154, 6, 2, 0, false, 12, 6, true⟩, ⟨2946189, 13, 0, 1, true, 6, 13, true⟩, ⟨524359, 1, 6, 0, false, 13, 1, true⟩], (1, 2)⟩,
  ⟨2, 3, [⟨2976048, 12, 0, 3, false, 3, 12, true⟩, ⟨5952072, 13, 0, 1, false, 12, 13, true⟩, ⟨2118682, 2, 6, 0, false, 13, 2, true⟩], (2, 3)⟩,
  ⟨3, 5, [⟨69831, 7, 0, 2, false, 4, 7, true⟩, ⟨71504775, 17, 0, 4, false, 7, 17, true⟩, ⟨8938056, 14, 0, 1, false, 17, 14, true⟩, ⟨3181564, 3, 6, 0, false, 14, 3, true⟩], (3, 4)⟩,
  ⟨4, 1, [⟨11586, 7, 0, 1, false, 5, 7, true⟩, ⟨47456712, 19, 0, 3, false, 7, 19, true⟩, ⟨1055800, 4, 6, 0, false, 19, 4, true⟩], (4, 5)⟩,
  ⟨5, 9, [⟨58242, 8, 0, 1, false, 6, 8, true⟩, ⟨24571, 2, 3, 0, false, 8, 2, true⟩, ⟨5307328, 5, 6, 0, false, 2, 5, true⟩], (5, 6)⟩,
  ⟨6, 57, [⟨21643308, 15, 0, 3, false, 7, 15, true⟩, ⟨1385177355, 21, 0, 4, false, 15, 21, true⟩, ⟨30816496, 6, 6, 0, false, 21, 6, true⟩], (6, 7)⟩,
  ⟨7, 89, [⟨1074796128, 21, 0, 4, false, 8, 21, true⟩, ⟨1574407, 10, 1, 0, false, 21, 10, true⟩, ⟨18892882, 12, 2, 0, false, 10, 12, true⟩], (12, 8)⟩,
  ⟨8, 153, [⟨57475116, 17, 0, 3, false, 9, 17, true⟩, ⟨2694151, 11, 1, 0, false, 17, 11, true⟩, ⟨32329810, 13, 2, 0, false, 11, 13, true⟩], (13, 9)⟩
]

private theorem clock76LowCharts_checked : clock76LowCharts.all (·.checked clock76LowFamily) = true := by
  decide

private theorem clock76LowCharts_found : ∀ i : Fin 256, (2157 + 2187 * i.val) % 256 ≠ 0 →
    (clock76LowCharts.any fun r => decide (r.index = i.val % 2 ^ r.precision ∧ 2 ^ r.precision ∣ 256)) = true := by
  decide

/-- These exact comparisons cover every late clock-76 cofactor with fewer
than eight binary factors at the forced ternary residue. -/
theorem triplingLateClock76_shortAttachment {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hr : w % 2187 = 2157) (hshort : w % 256 ≠ 0)
    (hprice : 2 ^ 29 * w ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 * w + 5) ↔ P (1458 * w + 1247) :=
  triplingAgreement_of_affineCofactorTable hp hW (guard := fun z => z ≠ 0)
    (by decide : 0 < 256) clock76LowCharts_checked clock76LowCharts_found hr hshort hprice hbelow

#print axioms triplingLateClock76_shortAttachment

end CollatzConjecture
