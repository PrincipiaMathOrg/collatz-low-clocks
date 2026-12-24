import Collatz.Community.Ledger.Row314Original54LegacyFloor
import Collatz.Community.Ledger.Row314RetainedEmpty
import Collatz.Community.Ledger.Row314FloorPrimePromotion

namespace CollatzConjecture.Row314FloorPrimeLegacyPhases

open Original54Crossed (B)
open Row314MiddleFloorFive (FloorClass floorClass_cell floorCell_h2)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor parent)
open Row314Floor127PromotionAudit (Retained caller_chart buyer_chart)
open Row314FloorPrimePromotion (Kept' rank clause2_removed clause2_paid)
open Row314FootRank (Foot)
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)

theorem floor_of_phase {v : Fin 36} {q : ℕ} (phase : FloorClass v q) :
    Floor LowDonors (B v q) := by
  rcases phase with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact (Row314Original54LegacyFloor.floor18 q).2 (by simpa using h)
  · exact (Row314Original54LegacyFloor.floor20 q).2 (by simpa [or_left_comm] using h)
  · exact (Row314Original54LegacyFloor.floor28 q).2 (by simpa [or_left_comm] using h)
  · exact (Row314Original54LegacyFloor.floor31 q).2 (by simpa using h)
  · exact (Row314Original54LegacyFloor.floor34 q).2 (by simpa using h)

/-- Match the witness extracted from Floor to the independently screened
    Retained witness at the very same physical caller. -/
theorem matched {v : Fin 36} {q : ℕ} (phase : FloorClass v q) :
    ∃ t, B v q = parent (127+288*t) ∧ Foot (parent (226+512*t)) ∧ ¬Retained t := by
  have h2 := floorCell_h2 (floorClass_cell phase)
  rcases floor_of_phase phase with low | ⟨t, address, foot⟩ | image
  · exact (Row314Original54FloorScreen.no_low v h2 q low).elim
  · obtain ⟨u, same, _, noShield, noLow, noSix, noFive⟩ :=
      Row314RetainedEmpty.retained_empty v q phase
    have chart : B v q = 36658+82944*t := address.trans (caller_chart t)
    have index : t=u := by omega
    subst u
    refine ⟨t, address, foot, ?_⟩
    intro keep
    rcases keep with shield | donor | donor | donor
    · exact noShield (by simpa only [buyer_chart] using shield)
    · apply noLow
      rw [address]
      exact donor
    · apply noSix
      rw [address]
      exact donor
    · apply noFive
      rw [address]
      exact donor
  · exact (Row314Original54FloorScreen.image_empty _ image).elim

theorem removed {v : Fin 36} {q : ℕ} (phase : FloorClass v q) :
    ¬Kept' (B v q) := by
  obtain ⟨t, address, foot, outside⟩ := matched phase
  rw [address]
  exact (clause2_removed foot outside).2

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    {v : Fin 36} {q : ℕ} (phase : FloorClass v q) (live : Live (B v q))
    (below : TriplingAgreementBelowWith (rank L) P (B v q)) : Q P (B v q) := by
  obtain ⟨t, address, foot, outside⟩ := matched phase
  rw [address] at live below ⊢
  exact clause2_paid inv foot outside live below

end CollatzConjecture.Row314FloorPrimeLegacyPhases
