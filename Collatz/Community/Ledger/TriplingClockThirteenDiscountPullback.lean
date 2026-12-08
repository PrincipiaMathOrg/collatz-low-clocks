import Collatz.Ledger.TriplingRevisedRank

namespace CollatzConjecture.TriplingDiscountPullback

abbrev Gate (P : ℕ → Prop) (x : ℕ) := P x ↔ P (9*x-1)
def parent (x : ℕ) := 2*x+8

/-- Move eligible children at the single missing rank up to the parent rank. -/
def liftTies (W : ℕ → ℕ) (B x : ℕ) : ℕ :=
  if x%9=1 ∧ W x+1=B then B else W x

theorem liftTies_compatible {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {B : ℕ} (hb : B%9=1) (even : B%2=0) :
    TriplingRaisedWeightCompatible (liftTies W B) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    have lo := hw.1 x
    unfold liftTies
    split <;> omega
  · intro x
    have hi := hw.2.1 x
    unfold liftTies
    split <;> omega
  · intro x he hp hd
    have hi := hw.2.2 x he hp hd
    have lo := (extendedTriplingWeight_ge x).trans (hw.1 x)
    unfold liftTies
    split <;> omega

/-- The old parent and the exposed helper are equivalent obligations, even with
    an arbitrary compatible weight that assigns an eligible child rank B-1. -/
theorem localStep_iff {P : ℕ → Prop} (E : ℕ → Prop)
    (V : (ℕ → ℕ) → ℕ → ℕ)
    (rankOn : ∀ W, TriplingRaisedWeightCompatible W → ∀ t, E t → V W t + 1 = parent t)
    (rankOff : ∀ W, TriplingRaisedWeightCompatible W → ∀ t, ¬E t → V W t = W t)
    (rankLe : ∀ W, TriplingRaisedWeightCompatible W → ∀ t, V W t ≤ W t)
    (parentLight : ∀ W, TriplingRaisedWeightCompatible W → ∀ t, E t → W (parent t)=parent t)
    (parentAdmitted : ∀ t, E t → parent t %9=1)
    (bridge : ∀ W, TriplingRaisedWeightCompatible W → ∀ t, E t →
      TriplingAgreementBelowWith W P (parent t) → (Gate P (parent t) ↔ Gate P t))
    (c : ℕ) (ec : E c) :
    (∀ W, TriplingRaisedWeightCompatible W →
      TriplingAgreementBelowWith W P (parent c) → Gate P (parent c)) ↔
    (∀ W, TriplingRaisedWeightCompatible W →
      TriplingAgreementBelowWith (V W) P c → Gate P c) := by
  constructor
  · intro original W hw under
    let B := parent c
    let U := liftTies W B
    have eB : B%2=0 := by dsimp [B,parent]; omega
    have hu : TriplingRaisedWeightCompatible U :=
      liftTies_compatible hw (parentAdmitted c ec) eB
    have hB : U B = B := parentLight U hu c ec
    have visible : TriplingAgreementBelowWith U P B := by
      intro a apos adm cheap
      apply under a apos adm
      have vl := rankLe W hw a
      have rc : V W c+1=B := rankOn W hw c ec
      rw [hB] at cheap
      change liftTies W B a < B at cheap
      unfold liftTies at cheap
      split at cheap <;> omega
    exact (bridge U hu c ec visible).mp (original U hu visible)
  · intro revised W hw below
    have bprice := parentLight W hw c ec
    have rc := rankOn W hw c ec
    have visible : TriplingAgreementBelowWith (V W) P c := by
      intro a apos adm cheap
      by_cases ea : E a
      · have ra := rankOn W hw a ea
        have ap := parentLight W hw a ea
        have earlier : W (parent a) < W (parent c) := by omega
        have bpos : 0 < parent a := by unfold parent; omega
        have g := below (parent a) bpos (parentAdmitted a ea) earlier
        have earlierBelow : TriplingAgreementBelowWith W P (parent a) := by
          intro x pos residue hx
          exact below x pos residue (hx.trans earlier)
        exact (bridge W hw a ea earlierBelow).mp g
      · rw [rankOff W hw a ea] at cheap
        exact below a apos adm (by omega)
    exact (bridge W hw c ec below).mpr (revised W hw visible)

#print axioms liftTies_compatible
#print axioms localStep_iff
end CollatzConjecture.TriplingDiscountPullback
