import Collatz.Community.Ledger.TriplingTenPhysicalCoordinatesReduction
import Collatz.Community.Ledger.TriplingClockTwoNineVerified

/-!
Final composition for Principia part lean-8b0afb98db0f.

The ten-callback reduction, its original-parent retention clients and the
class-refinement cover transport are Christian Kudeba's accepted modules
(Collatz.Community.Ledger.TriplingTenPhysicalCoordinates, check
b535fa432bcd4150975ec21115257f44, and
Collatz.Community.Ledger.TriplingTenPhysicalCoordinatesReduction, check
3d1ddec60e4f4dfca3b750d5c2832c0d), over Sven Ullrich's exact
WholePhysicalTenCompact eb07b539 physical classifier. The nine-mark interval
kernel certificate is the separate M9 delivery
Collatz.Community.Ledger.TriplingClockTwoNineVerified, owned by part
lean-09a38dc22647 and its publisher. All original physical, finite-upper,
charged-rank, interval-tree, source and Mathlib credits are retained.

This file adds exactly one step and no new mathematics: it transports the
accepted nine-mark cover to the assigned ten-mark charge list with
TriplingTenIndexRefinement.cover_weaken, on the SAME tree, factor 38,
denominator 38, start 2 and stride 1, which discharges the last open
hypothesis TriplingTenPhysicalCoordinates.Certified. The consequence is
ReachesOne for every positive n from the TEN remaining physical callbacks
alone, so four whole M36 profile rows, (g;d,D) = (2;4,6), (2;4,7), (3;2,4)
and (3;3,5), are charged together at one rank. The callback shrinks from
fourteen rows to ten. The ten rows of
TriplingTenPhysicalCoordinates.profiles remain OPEN and are not claimed here.
-/

namespace CollatzConjecture.TriplingTenIndexVerified

open TriplingLowClockTree (NCover)

/-- The outstanding interval hypothesis of the landed ten-index reduction,
discharged from the accepted M9 kernel certificate. The two charge lists
differ in one entry only, (288,136) against (576,136), and 288 ∣ 576 with
136 % 288 = 136, so the finite residue-containment test closes by kernel
evaluation and `cover_weaken` reuses the very same cover tree. -/
theorem ten_certified : TriplingTenPhysicalCoordinates.Certified := by
  obtain ⟨t, ht⟩ := TriplingClockTwoNineVerified.certified
  refine ⟨t, ?_⟩
  exact TriplingTenIndexRefinement.cover_weaken
    (TriplingTenIndexRefinement.refinement_sound (by decide +kernel)) t ht

/-- ReachesOne for every positive n from the TEN remaining physical callbacks
alone. No interval hypothesis is left. -/
theorem collatz (low : TriplingTenPhysicalCoordinates.Remaining ReachesOne)
    (n : ℕ) (pos : 0 < n) : ReachesOne n :=
  TriplingTenPhysicalCoordinates.collatz ten_certified low n pos

/-- Every admitted comparison, for any shortcut-invariant P, from the ten callbacks. -/
theorem agreement {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : TriplingTenPhysicalCoordinates.Remaining P) {b : ℕ}
    (pos : 0 < b) (adm : b % 9 = 1) : P b ↔ P (9*b-1) :=
  TriplingTenPhysicalCoordinates.agreement ten_certified hp low pos adm

/-- The 38-interval at the ten-mark rank, at the original parent's own Below. -/
theorem interval {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B n : ℕ}
    (below : TriplingAgreementBelowWith TriplingTenPhysicalCoordinates.rank P B)
    (pos : 0 < n) (fee : 38*n < TriplingTenPhysicalCoordinates.rank B) : P n ↔ P 1 :=
  TriplingTenPhysicalCoordinates.interval ten_certified hp below pos fee

/-- The FOUR whole physical profiles, now with no interval premise:
(g;d,D) = (2;4,6), (2;4,7), (3;2,4), (3;3,5), all depths, phases and cofactors. -/
theorem four_profiles {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {d D g u v : ℕ}
    (which : (g,d,D) ∈ TriplingTenPhysicalCoordinates.newlyClosed)
    (ou : Odd u) (ov : Odd v) (adm : (2^d*u) % 9 = 1) (shape : 3^D*u = 1+2^g*v)
    (below : TriplingAgreementBelowWith TriplingTenPhysicalCoordinates.rank P (2^d*u)) :
    P u ↔ P v :=
  TriplingTenPhysicalCoordinates.four_profiles ten_certified hp which ou ov adm shape below

/-- Every physical index outside the exact ten is charged at this one rank. -/
theorem outside_profiles {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {d D g u v : ℕ}
    (outside : (g,d,D) ∉ TriplingTenPhysicalCoordinates.profiles)
    (ou : Odd u) (ov : Odd v) (adm : (2^d*u) % 9 = 1) (hg : 2 ≤ g)
    (phase : D = d+2 ∨ D = d+3) (shape : 3^D*u = 1+2^g*v)
    (below : TriplingAgreementBelowWith TriplingTenPhysicalCoordinates.rank P (2^d*u)) :
    P u ↔ P v :=
  TriplingTenPhysicalCoordinates.outside_profiles ten_certified hp outside ou ov adm hg phase
    shape below

/-- Retention: every previously closed clock g ≥ 4 survives at this rank. -/
theorem retains_all_high_clocks {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d D g u v : ℕ} (high : 4 ≤ g) (ou : Odd u) (ov : Odd v) (adm : (2^d*u) % 9 = 1)
    (phase : D = d+2 ∨ D = d+3) (shape : 3^D*u = 1+2^g*v)
    (below : TriplingAgreementBelowWith TriplingTenPhysicalCoordinates.rank P (2^d*u)) :
    P u ↔ P v :=
  TriplingTenPhysicalCoordinates.retains_all_high_clocks ten_certified hp high ou ov adm phase
    shape below

/-- Retention: every physical depth d ≥ 4 survives at this rank, with no depth cap. -/
theorem retains_all_high_depths {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d D g u v : ℕ} (high : 4 ≤ d) (ou : Odd u) (ov : Odd v) (adm : (2^d*u) % 9 = 1)
    (hg : 2 ≤ g) (phase : D = d+2 ∨ D = d+3) (shape : 3^D*u = 1+2^g*v)
    (below : TriplingAgreementBelowWith TriplingTenPhysicalCoordinates.rank P (2^d*u)) :
    P u ↔ P v :=
  TriplingTenPhysicalCoordinates.retains_all_high_depths ten_certified hp high ou ov adm hg phase
    shape below

/-- The honest count, machine-checked: the callback left by `collatz` has exactly
ten rows, the four rows discharged here are four, and none of the four is among
the ten. Fourteen rows become ten. -/
theorem callback_count :
    TriplingTenPhysicalCoordinates.profiles.length = 10 ∧
    TriplingTenPhysicalCoordinates.newlyClosed.length = 4 ∧
    TriplingTenPhysicalCoordinates.newlyClosed.all
      (fun row => decide (row ∉ TriplingTenPhysicalCoordinates.profiles)) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms ten_certified
#print axioms collatz
#print axioms agreement
#print axioms interval
#print axioms four_profiles
#print axioms outside_profiles
#print axioms retains_all_high_clocks
#print axioms retains_all_high_depths
#print axioms callback_count

end CollatzConjecture.TriplingTenIndexVerified
