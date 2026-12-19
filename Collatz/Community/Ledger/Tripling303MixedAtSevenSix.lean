import Collatz.Community.Ledger.Tripling303MixedCofactorRays
import Collatz.Community.Ledger.TriplingJoint224225SevenInterval
import Collatz.Community.Ledger.TriplingJoint224225Six

namespace CollatzConjecture.Tripling303MixedAtSevenSix
open TriplingChargedClassRank Tripling303MixedCofactorRays

/-- Both physical comparisons take the original Below hypothesis at B. -/
def Callback (V : ℕ → ℕ) (k : ℕ) : Prop := ∀ P : ℕ → Prop,
    (∀ n, P n ↔ P (shortcutStep n)) → TriplingAgreementBelowWith V P (91+144*k) →
    (P (91+144*k) ↔ P (307+486*k)) ∧ (P (91+144*k) ↔ P (9*(91+144*k)-1))

def fiveMarks := TriplingClockTwoNine.marks ++ [(288,244),(288,28),(288,82),(576,460)]

/-- The native Seven and Six masks and the proposed Five mask all admit
the physical helper class in their published order. -/
theorem literal_permits : permit TriplingJoint224225Seven.marks (91,144) = true ∧
    permit TriplingJoint224225Six.marks (91,144) = true ∧ permit fiveMarks (91,144) = true := by
  decide +kernel

/-- The Seven comparison uses its canonical checked interval. A certificate
for the Six mask supplies both Six comparisons at the original Six rank. -/
theorem direct_seven_six (k j h s t : ℕ) (ht : 0 < t) (height : 31 ≤ h)
    (long : 16 < (2:ℕ)^s) (lo : 2^(h+s) ≤ 16*3^h) (hi : 32*3^h < 3*2^(h+s))
    (physical : 2^h*t=308+486*k) (cut : 3^h*t=1+2^s*(6283+9216*j)) :
    Callback TriplingJoint224225Seven.rank k ∧
      (TriplingJoint224225Six.Certified → Callback TriplingJoint224225Six.rank k) := by
  constructor
  · intro P hp below
    exact Tripling303CofactorPurchase.at_original_rank hp TriplingJoint224225SevenInterval.checked
      literal_permits.1 k j h s t ht height long lo hi physical cut below
  · rintro ⟨tree,checked⟩ P hp below
    exact Tripling303CofactorPurchase.at_original_rank hp checked literal_permits.2.1
      k j h s t ht height long lo hi physical cut below

private theorem purchase {bl : List (ℕ × ℕ)} {tree : TriplingLowClockTree.NCover}
    (safe : gSafe bl 38 38 tree 2 1 = true) (paid : permit bl (91,144) = true)
    {h m k : ℕ} (height : 31 ≤ h) (point : OnRay h m k) : Callback (rank bl) k := by
  obtain ⟨s,t,j,_,odd,long,lo,hi,physical,cut⟩ := point
  intro P hp below
  exact Tripling303AllHeightPurchase.at_original_rank hp safe paid k j h s t (by omega)
    height long lo hi physical cut below

theorem at_seven {h m k : ℕ} (height : 31 ≤ h) (point : OnRay h m k) :
    Callback TriplingJoint224225Seven.rank k :=
  purchase TriplingJoint224225SevenInterval.checked literal_permits.1 height point

theorem at_six (cert : TriplingJoint224225Six.Certified) {h m k : ℕ}
    (height : 31 ≤ h) (point : OnRay h m k) : Callback TriplingJoint224225Six.rank k := by
  obtain ⟨tree,checked⟩ := cert
  exact purchase checked literal_permits.2.1 height point

theorem at_five_of_interval {tree : TriplingLowClockTree.NCover}
    (safe : gSafe fiveMarks 38 38 tree 2 1 = true) {h m k : ℕ}
    (height : 31 ≤ h) (point : OnRay h m k) : Callback (rank fiveMarks) k :=
  purchase safe literal_permits.2.2 height point

/-- The relaxed smaller-parent maps encounter a charged parent or an
inadmissible parent on the central mixed cylinder. -/
theorem relaxed_maps {bl : List (ℕ × ℕ)} (charged : (144,19) ∈ bl) (k : ℕ)
    (dyadic : 8 ∣ 308+486*k) (ternary : 27 ∣ k) :
    91+144*k < rank bl (91+108*k) ∧ (75+32*k/3)%9=3 := by
  obtain ⟨a,ha⟩ := dyadic
  obtain ⟨b,hb⟩ := ternary
  have cell : (91+108*k)%144=19 := by omega
  have hit : ¬Free bl (91+108*k) := by
    intro f
    exact f (144,19) charged cell
  rw [rank_charged hit]
  omega

/-- Every exact height and ternary precision give a whole progression on
which Seven holds. The same progression works for every Six certificate. -/
theorem cofinal_ready (h m : ℕ) (height : 31 ≤ h) :
    ∃ a d : ℕ, 0 < d ∧ ∀ z : ℕ, OnRay h m (a+d*z) ∧
      Callback TriplingJoint224225Seven.rank (a+d*z) ∧
      (TriplingJoint224225Six.Certified → Callback TriplingJoint224225Six.rank (a+d*z)) := by
  obtain ⟨a,d,dp,ray⟩ := cofinal_rays h m height
  exact ⟨a,d,dp,fun z => ⟨ray z, at_seven height (ray z), fun cert => at_six cert height (ray z)⟩⟩

/-- A single application with a checked Six interval gives both original
rank comparisons on the same progression. -/
theorem cofinal_seven_six (cert : TriplingJoint224225Six.Certified) (h m : ℕ) (height : 31 ≤ h) :
    ∃ a d : ℕ, 0 < d ∧ ∀ z : ℕ, OnRay h m (a+d*z) ∧
      Callback TriplingJoint224225Seven.rank (a+d*z) ∧
      Callback TriplingJoint224225Six.rank (a+d*z) := by
  obtain ⟨a,d,dp,point⟩ := cofinal_ready h m height
  exact ⟨a,d,dp,fun z => ⟨(point z).1,(point z).2.1,(point z).2.2 cert⟩⟩

#print axioms literal_permits
#print axioms direct_seven_six
#print axioms at_seven
#print axioms at_six
#print axioms at_five_of_interval
#print axioms relaxed_maps
#print axioms cofinal_ready
#print axioms cofinal_seven_six
end CollatzConjecture.Tripling303MixedAtSevenSix
