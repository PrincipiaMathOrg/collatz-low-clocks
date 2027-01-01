import Collatz.Community.Ledger.OneFamilySparseForwardWordClasses

namespace CollatzConjecture.OneFamilySparseForwardWordClassControls
open OneFamilySparseForwardWordClasses
open OneFamilySparseForwardedRay (Selected)

/-- An accepted representative in the first full raw period pins the charge without a search. -/
theorem first_period (j k : Fin 5) (l u : List Bool) {r : ℕ} (hr : Good j k l u r)
    (small : r<3^(exponent j k l u)) (v : ℕ) :
    Selected (buyer v) (buyer r) 4 (2+exponent j k l u) ↔ Good j k l u v := by
  rcases classification j k l u with empty|⟨b,_,eq⟩
  · exact (empty r hr).elim
  · obtain ⟨z,hz⟩ := (eq r).1 hr
    cases z with
    | zero =>
      have same : r=b := by simpa using hz
      rw [same,physical_reading]
      exact (eq v).symm
    | succ z => rw [Nat.mul_succ] at hz; omega

private def bits : ℕ → ℕ → List Bool
  | 0, _ => []
  | h+1,n => (n%2==1)::bits h (n/2)

private def lower14783 := bits 79 158644249320787829325823

private def upper14783 := bits 81 545364214139025092509695

private theorem accepts14783 : Good 3 3 lower14783 upper14783 13784231706594263082387735972 := by
  constructor
  · refine ⟨by decide +kernel, 7075863393454631436681215, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · refine ⟨by decide +kernel, 9434484524606175248908287, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem exact14783 (v : ℕ) :
    Selected (buyer v) 1984929365749573883863833979978 4 61 ↔ Good 3 3 lower14783 upper14783 v := by
  have same : buyer 13784231706594263082387735972 = 1984929365749573883863833979978 := by decide +kernel
  have ex : exponent 3 3 lower14783 upper14783 = 59 := by decide +kernel
  rw [←same, ←show 2+exponent 3 3 lower14783 upper14783=61 by rw [ex]]
  exact first_period _ _ _ _ accepts14783 (by rw [ex]; decide +kernel) v

theorem original14783 (v : ℕ) (hit : Selected (buyer v) 1984929365749573883863833979978 4 61)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (buyer v)) :
    TriplingOneFamilySparseRequests.Q P (buyer v) :=
  original 3 3 lower14783 upper14783 ((exact14783 v).mp hit) inv below

#print axioms exact14783
#print axioms original14783

private def lower6866 := bits 76 19776331553045865299967

private def upper6866 := bits 79 142510670088939285512191

private theorem accepts6866 : Good 3 3 lower6866 upper6866 3447314128736856235378328539 := by
  constructor
  · refine ⟨by decide +kernel, 1990812031786917650497535, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · refine ⟨by decide +kernel, 1769610694921704578220031, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem exact6866 (v : ℕ) :
    Selected (buyer v) 496413234538107297894479309626 4 60 ↔ Good 3 3 lower6866 upper6866 v := by
  have same : buyer 3447314128736856235378328539 = 496413234538107297894479309626 := by decide +kernel
  have ex : exponent 3 3 lower6866 upper6866 = 58 := by decide +kernel
  rw [←same, ←show 2+exponent 3 3 lower6866 upper6866=60 by rw [ex]]
  exact first_period _ _ _ _ accepts6866 (by rw [ex]; decide +kernel) v

theorem original6866 (v : ℕ) (hit : Selected (buyer v) 496413234538107297894479309626 4 60)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (buyer v)) :
    TriplingOneFamilySparseRequests.Q P (buyer v) :=
  original 3 3 lower6866 upper6866 ((exact6866 v).mp hit) inv below

#print axioms exact6866
#print axioms original6866
end CollatzConjecture.OneFamilySparseForwardWordClassControls
