import Collatz.Ledger.TriplingLateClockEightyRangeCharts

namespace CollatzConjecture

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

private def clock77LowFamily : TriplingAffineCofactorFamily := ⟨2187, 532, 2 ^ 31, 2, 2, 1458, 259⟩

private def clock77LowCharts : List TriplingAffineCofactorChart := [
  ⟨1, 1, [⟨58005, 7, 0, 2, false, 2, 7, true⟩, ⟨464079, 10, 0, 1, false, 7, 10, true⟩, ⟨928155, 11, 0, 1, false, 2, 3, true⟩, ⟨3712584, 13, 0, 1, false, 7, 9, true⟩, ⟨4698739, 7, 4, 0, false, 6, 0, true⟩], (5, 0)⟩,
  ⟨2, 2, [⟨26166, 6, 0, 1, false, 1, 4, true⟩, ⟨3349278, 13, 0, 2, true, 6, 13, true⟩, ⟨6698568, 14, 0, 1, false, 2, 3, true⟩, ⟨8477875, 8, 4, 0, false, 6, 0, true⟩], (5, 0)⟩,
  ⟨3, 0, [⟨2838, 7, 0, 1, false, 1, 4, true⟩, ⟨90820, 12, 0, 0, true, 7, 12, true⟩, ⟨726600, 15, 0, 1, false, 10, 13, true⟩, ⟨919603, 9, 4, 0, false, 6, 0, true⟩], (5, 0)⟩,
  ⟨4, 12, [⟨142806, 8, 0, 1, false, 1, 4, true⟩, ⟨120493, 3, 3, 0, true, 7, 2, true⟩, ⟨36558408, 16, 0, 1, false, 0, 13, true⟩, ⟨46269235, 10, 4, 0, false, 6, 0, true⟩], (5, 0)⟩,
  ⟨5, 20, [⟨236118, 9, 0, 1, false, 1, 4, true⟩, ⟨199225, 4, 3, 0, true, 9, 4, true⟩, ⟨60446280, 17, 0, 1, false, 0, 13, true⟩, ⟨76502323, 11, 4, 0, false, 6, 0, true⟩], (5, 0)⟩,
  ⟨6, 36, [⟨422742, 10, 0, 1, false, 1, 4, true⟩, ⟨356689, 5, 3, 0, true, 8, 3, true⟩, ⟨108222024, 18, 0, 1, false, 0, 13, true⟩, ⟨136968499, 12, 4, 0, false, 6, 0, true⟩], (5, 0)⟩,
  ⟨7, 4, [⟨49494, 11, 0, 1, false, 1, 4, true⟩, ⟨41761, 6, 3, 0, true, 8, 3, true⟩, ⟨12670536, 19, 0, 1, false, 0, 13, true⟩, ⟨16036147, 13, 4, 0, false, 6, 0, true⟩], (5, 0)⟩
]

private theorem clock77LowCharts_checked : clock77LowCharts.all (·.checked clock77LowFamily) = true := by
  decide

private theorem clock77LowCharts_found : ∀ i : Fin 128, (532 + 2187 * i.val) % 128 ≠ 0 →
    (clock77LowCharts.any fun r => decide (r.index = i.val % 2 ^ r.precision ∧ 2 ^ r.precision ∣ 128)) =
      true := by
  decide

/-- The first seven binary valuations at clock 77 have exact affine
comparisons on the entire forced ternary progression. -/
theorem triplingLateClock77_shortCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hres : w % 2187 = 532) (hshort : w % 128 ≠ 0)
    (hprice : 2 ^ 31 * w ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 * w + 2) ↔ P (1458 * w + 259) :=
  triplingAgreement_of_affineCofactorTable hp hW (guard := fun z => z ≠ 0)
    (by decide : 0 < 128) clock77LowCharts_checked clock77LowCharts_found hres hshort hprice hbelow

#print axioms triplingLateClock77_shortCofactor

end CollatzConjecture
