import Collatz.Ledger.TriplingLateClockEightyRangeCharts

namespace CollatzConjecture

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

private def clock78Family : TriplingAffineCofactorFamily := ⟨2187, 251, 2 ^ 27, 2, 4, 54, 28⟩

private def clock78Charts : List TriplingAffineCofactorChart := [
  ⟨1, 0, [⟨343440, 13, 0, 4, false, 2, 13, true⟩, ⟨85863, 11, 0, 1, true, 13, 11, true⟩, ⟨343386, 13, 0, 3, false, 6, 8, true⟩, ⟨18109, 4, 3, 0, true, 11, 2, true⟩], (4, 2)⟩,
  ⟨2, 1, [⟨26028, 7, 0, 3, true, 3, 7, true⟩, ⟨1629, 3, 0, 2, false, 4, 0, true⟩, ⟨26010, 7, 0, 2, false, 2, 6, true⟩], (7, 3)⟩,
  ⟨3, 3, [⟨568, 1, 0, 0, true, 4, 1, true⟩, ⟨290655, 10, 0, 3, false, 1, 10, true⟩, ⟨36334, 7, 0, 0, false, 9, 6, true⟩, ⟨72667, 8, 0, 0, false, 3, 4, true⟩], (8, 4)⟩,
  ⟨4, 7, [⟨331947, 10, 0, 2, true, 5, 10, true⟩, ⟨82990, 8, 0, 0, false, 10, 8, true⟩, ⟨165979, 9, 0, 0, false, 3, 4, true⟩], (9, 5)⟩,
  ⟨5, 31, [⟨5671, 3, 0, 0, true, 6, 3, true⟩, ⟨2903391, 12, 0, 3, false, 0, 9, true⟩, ⟨362926, 9, 0, 0, false, 10, 7, true⟩, ⟨725851, 10, 0, 0, false, 3, 4, true⟩], (10, 6)⟩,
  ⟨6, 15, [⟨2755, 4, 0, 0, true, 7, 4, true⟩, ⟨352602, 11, 0, 2, false, 0, 7, true⟩, ⟨55783, 2, 4, 0, false, 9, 0, true⟩], (2, 7)⟩,
  ⟨7, 111, [⟨20251, 5, 0, 0, true, 8, 5, true⟩, ⟨2592090, 12, 0, 2, false, 0, 7, true⟩, ⟨307558, 1, 5, 0, false, 12, 1, true⟩, ⟨2592091, 12, 0, 0, false, 0, 11, true⟩], (12, 8)⟩,
  ⟨8, 47, [⟨28981, 3, 3, 0, false, 9, 3, true⟩, ⟨57961, 4, 3, 0, false, 2, 3, true⟩, ⟨115921, 5, 3, 0, false, 4, 5, true⟩, ⟨130411, 2, 5, 0, false, 3, 0, true⟩, ⟨1099099, 13, 0, 0, false, 1, 12, true⟩], (13, 9)⟩,
  ⟨9, 431, [⟨265177, 4, 3, 0, false, 10, 4, true⟩, ⟨530353, 5, 3, 0, false, 4, 5, true⟩, ⟨5028526, 13, 0, 0, false, 3, 11, true⟩, ⟨10057051, 14, 0, 0, false, 3, 4, true⟩], (14, 10)⟩
]

private theorem clock78Charts_checked : clock78Charts.all (·.checked clock78Family) = true := by decide

private theorem clock78Charts_found : ∀ i : Fin 512, (251 + 2187 * i.val) % 512 ≠ 0 →
    (clock78Charts.any fun r => decide (r.index = i.val % 2 ^ r.precision ∧ 2 ^ r.precision ∣ 512)) = true := by
  decide

/-- The short clock-78 cofactors reach the smaller admissible helper
whose upper arm is the original late-clock label. -/
theorem triplingLateClock78_shortAttachment {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hr : w % 2187 = 251) (hshort : w % 512 ≠ 0)
    (hprice : 2 ^ 27 * w ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 * w + 4) ↔ P (54 * w + 28) :=
  triplingAgreement_of_affineCofactorTable hp hW (guard := fun z => z ≠ 0)
    (by decide : 0 < 512) clock78Charts_checked clock78Charts_found hr hshort hprice hbelow

#print axioms triplingLateClock78_shortAttachment

end CollatzConjecture
