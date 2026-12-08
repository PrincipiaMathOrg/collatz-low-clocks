import Collatz.Community.Ledger.TriplingClockTwentyOneShallowDonors

/-!
# The remaining comparison on two exceptional clock-13 progressions
On each progression C=B/2−4. Ordinary shortcuts identify 9B−1 with C.
B and 9C−1 each have a positive funded donor. Consequently the parent
comparison is equivalent to crossing the gate at C, even when C is charged.
-/
namespace CollatzConjecture.TriplingClockThirteenChargedGate
open TriplingClockTwentyOneShallowDonors

private structure Data where
  parent : EarlySignedAffine
  upper : EarlySignedAffine
  gate : EarlySignedAffine
  gateUpper : EarlySignedAffine
  clocks : ℕ × ℕ
  low : DonorRoute
  high : DonorRoute

private def data (i : Fin 2) : Data := if i.val=0 then
  ⟨⟨461902534219399168, 1314732507698036736⟩, ⟨4157122807974592511, 11832592569282330624⟩, ⟨230951267109699580, 657366253849018368⟩, ⟨2078561403987296219, 5916296284641165312⟩, (38, 37), ⟨⟨7217227097178112, 20542695432781824⟩, [], (6,0)⟩, ⟨⟨7812217766082272, 22236242266222092⟩, [⟨60747805349055746100, 7, 32, 6, true, 34, 4, false⟩], (5, 0)⟩⟩
  else ⟨⟨5732780294471415758848, 21540577406124633882624⟩, ⟨51595022650242741829631, 193865196655121704943616⟩, ⟨2866390147235707879420, 10770288703062316941312⟩, ⟨25797511325121370914779, 96932598327560852471808⟩, (52, 51), ⟨⟨89574692101115871232, 336571521970697404416⟩, [], (6,0)⟩, ⟨⟨103539991384840517391, 389045294689821721632⟩, [⟨1610253946017039726469206, 11, 39, 6, true, 40, 0, false⟩], (7, 1)⟩⟩

private def good (i : Fin 2) : Prop :=
  let r := data i
  earlySignedCheck r.parent r.gate 0 r.clocks r.upper []=true ∧
  checkDonorRoute r.parent r.parent 0 r.low=true ∧
  checkDonorRoute r.parent r.gateUpper 0 r.high=true

private instance (i : Fin 2) : Decidable (good i) := by unfold good; infer_instance
set_option maxRecDepth 8000 in
private theorem allRows : ∀ i : Fin 2, good i := by decide +kernel

private theorem repair {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (i : Fin 2) (j : ℕ) (r : Data)
    (below : TriplingAgreementBelowWith W P (r.parent.value j)) (hr : r=data i := by rfl) :
    (P (r.gateUpper.value j) ↔ P 1) ∧
    ((P (r.parent.value j) ↔ P (r.upper.value j)) ↔
      (P (r.gate.value j) ↔ P (r.gateUpper.value j))) := by
  subst r
  obtain ⟨join, low, high⟩ := allRows i
  have l := triplingAffineIntervalDonor38RouteToOne hp hw low j le_rfl below
  have h := triplingAffineIntervalDonor38RouteToOne hp hw high j le_rfl below
  have a := earlySignedCheck_sound hp hw join j le_rfl below
  exact ⟨h,⟨fun x => a.symm.trans (x.symm.trans (l.trans h.symm)),
    fun x => l.trans (h.symm.trans (x.symm.trans a.symm))⟩⟩

/-- Exact comparison on the remaining depth-24 progression, with its right gate arm funded. -/
theorem triplingClockThirteenChargedGateTwentyFour {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (B : ℕ := 461902534219399168+1314732507698036736*j) (C : ℕ := 230951267109699580+657366253849018368*j)
    (below : TriplingAgreementBelowWith W P B)
    (base : B=461902534219399168+1314732507698036736*j := by rfl)
    (gate : C=230951267109699580+657366253849018368*j := by rfl) :
    (P (9*C-1) ↔ P 1) ∧ ((P B ↔ P (9*B-1)) ↔ (P C ↔ P (9*C-1))) := by
  subst B
  subst C
  have h := repair hp hw 0 j (data 0) below rfl
  change (P (2078561403987296219+5916296284641165312*j) ↔ P 1) ∧ ((P (461902534219399168+1314732507698036736*j) ↔ P (4157122807974592511+11832592569282330624*j)) ↔
    (P (230951267109699580+657366253849018368*j) ↔ P (2078561403987296219+5916296284641165312*j))) at h
  rw [show 9*(461902534219399168+1314732507698036736*j)-1=4157122807974592511+11832592569282330624*j by omega,
    show 9*(230951267109699580+657366253849018368*j)-1=2078561403987296219+5916296284641165312*j by omega]
  exact h

#print axioms triplingClockThirteenChargedGateTwentyFour

/-- Exact comparison on the remaining depth-38 progression, with its right gate arm funded. -/
theorem triplingClockThirteenChargedGateThirtyEight {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (B : ℕ := 5732780294471415758848+21540577406124633882624*j) (C : ℕ := 2866390147235707879420+10770288703062316941312*j)
    (below : TriplingAgreementBelowWith W P B)
    (base : B=5732780294471415758848+21540577406124633882624*j := by rfl)
    (gate : C=2866390147235707879420+10770288703062316941312*j := by rfl) :
    (P (9*C-1) ↔ P 1) ∧ ((P B ↔ P (9*B-1)) ↔ (P C ↔ P (9*C-1))) := by
  subst B
  subst C
  have h := repair hp hw 1 j (data 1) below rfl
  change (P (25797511325121370914779+96932598327560852471808*j) ↔ P 1) ∧ ((P (5732780294471415758848+21540577406124633882624*j) ↔ P (51595022650242741829631+193865196655121704943616*j)) ↔
    (P (2866390147235707879420+10770288703062316941312*j) ↔ P (25797511325121370914779+96932598327560852471808*j))) at h
  rw [show 9*(5732780294471415758848+21540577406124633882624*j)-1=51595022650242741829631+193865196655121704943616*j by omega,
    show 9*(2866390147235707879420+10770288703062316941312*j)-1=25797511325121370914779+96932598327560852471808*j by omega]
  exact h

#print axioms triplingClockThirteenChargedGateThirtyEight

end CollatzConjecture.TriplingClockThirteenChargedGate
