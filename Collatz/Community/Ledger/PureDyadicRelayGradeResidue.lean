import Collatz.Community.Ledger.PureDyadicRelayResidue

namespace CollatzConjecture.PureDyadicRelayGradeResidue
open Function MixedLateSquare TriplingNineStackedThree PureDyadicRelayVerifier

set_option exponentiation.threshold 10000
set_option maxRecDepth 160000
set_option maxHeartbeats 16000000

private theorem lowShape (t : ℕ) : low t=3^(808+66*t)-1 := by
  unfold low PureSuccessorLower5120.lowerExit MixedLateSquare.grade
  rw [show 11*(73+6*t)+5=808+66*t by ring]

private theorem highShape (t : ℕ) : high t=3^(517+42*t)-17 := by
  unfold high PureExitSandwich.U MixedLateSquare.grade
  rw [show 7*(73+6*t)+6=517+42*t by ring]

theorem evidence (s t l u : ℕ) (h : s≤t) (hu : 5≤u)
    (lo : PureDyadicRelayResidue.Check l (808+66*s) (66*(t-s)) 1)
    (hi : PureDyadicRelayResidue.Check u (517+42*s) (42*(t-s)) 17) :
    Evidence s t l u := by
  have lowPositive : 1≤(3:ℕ)^(808+66*s) :=
    Nat.succ_le_of_lt (pow_pos (by decide : 0<(3:ℕ)) _)
  have highPositive : 17≤(3:ℕ)^(517+42*s) :=
    (show (17:ℕ)≤3^3 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have highThreshold : 17≤(2:ℕ)^u :=
    (show (17:ℕ)≤2^5 by decide).trans (Nat.pow_le_pow_right (by decide) hu)
  have lower := PureDyadicRelayResidue.certify l (808+66*s) (66*(t-s)) 1
    (Nat.two_pow_pos l) lowPositive lo
  have upper := PureDyadicRelayResidue.certify u (517+42*s) (42*(t-s)) 17
    highThreshold highPositive hi
  rw [show 808+66*s+66*(t-s)=808+66*t by omega] at lower
  rw [show 517+42*s+42*(t-s)=517+42*t by omega] at upper
  unfold Evidence
  rw [lowShape, lowShape, highShape, highShape]
  exact ⟨lower,upper⟩

/-- The parent and donor grades advance together on the same dyadic progression. -/
theorem relay (s t l u p : ℕ) (h : s<t) (hu : 5≤u)
    (hlp : l≤p+3) (hup : u≤p+3)
    (lo : PureDyadicRelayResidue.Check l (808+66*s) (66*(t-s)) 1)
    (hi : PureDyadicRelayResidue.Check u (517+42*s) (42*(t-s)) 17)
    (v : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let C := source (s+2^p*v)
    let B := source (t+2^p*v)
    (2:ℕ)^(66*(t-s))*C<B ∧
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  purchases h (evidence s t l u h.le hu lo hi) hlp hup v inv

theorem gapTwo148703 (v : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let C := source (148701+2^2281*v)
    let B := source (148703+2^2281*v)
    (2:ℕ)^132*C<B ∧
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  relay 148701 148703 2284 1911 2281 (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) v inv

theorem period529At230328680 (v : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let C := source (230328679+2^529*v)
    let B := source (230328680+2^529*v)
    (2:ℕ)^66*C<B ∧
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  relay 230328679 230328680 532 495 529 (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) v inv

theorem period494At556957518 (v : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let C := source (556957517+2^494*v)
    let B := source (556957518+2^494*v)
    (2:ℕ)^66*C<B ∧
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  relay 556957517 556957518 497 489 494 (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) v inv

#print axioms evidence
#print axioms relay
#print axioms gapTwo148703
#print axioms period529At230328680
#print axioms period494At556957518
end CollatzConjecture.PureDyadicRelayGradeResidue
