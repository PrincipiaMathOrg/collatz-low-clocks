import Collatz.Community.Ledger.OriginalExactClockRealization
import Collatz.Community.Ledger.OriginalPrescribedMeetingClock
import Collatz.Community.Ledger.WidePaidSeparation

/-! # Every sufficiently large clock is a first meeting in the fourth residual

For each sufficiently large prescribed clock r some sparse B in the
historical fourth residual has between 3r and 4r binary digits.
Among all independent clocks that meet, the unique minimum of i+j
is attained at (r,r).
-/
namespace CollatzConjecture.OriginalResidualMeetingSpectrum

open Function Filter
open OriginalRelativeMeetingWindow (Exact)
open OriginalExactClockRealization (WordAt)
open OriginalSinglePairReduction (upper)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
local notation "T" => shortcutStep
set_option Elab.async false

theorem word {r : ℕ} (enough : 47219≤r) : WordAt r := by
  obtain ⟨b,bp,bs,profile,sub⟩:=OriginalPrescribedMeetingClock.prescribed r enough
  refine ⟨b,bp,bs,profile,?_⟩
  intro B near
  have p:=sub near
  exact ⟨p.head,p.meeting,p.apart⟩

theorem spectrum : ∀ᶠ r : ℕ in atTop, ∃ B,S B ∧ Residual4 B ∧ Exact B r := by
  have estimate:=WidePaidInfinitude.integer_estimate_of_CZ CorvajaZannier.rational23
  filter_upwards [OriginalExactClockRealization.eventually_realized estimate,
    eventually_ge_atTop (47219:ℕ)] with r actual enough
  exact actual (word enough)

theorem minimum {B r : ℕ} (g : Exact B r) :
    T^[r] B=T^[r] (upper B) ∧
    ∀ i j,T^[i] B=T^[j] (upper B) → 2*r ≤ i+j ∧ (i+j=2*r ↔ i=r ∧ j=r) := by
  have diag : r+r≤2*r := by omega
  refine ⟨(g.best r r diag).mpr ⟨rfl,rfl⟩,?_⟩
  intro i j h
  by_cases le : i+j≤2*r
  · obtain ⟨rfl,rfl⟩:=(g.best i j le).mp h
    omega
  · omega

#print axioms spectrum
#print axioms minimum
end CollatzConjecture.OriginalResidualMeetingSpectrum
