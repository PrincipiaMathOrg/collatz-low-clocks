import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
import Collatz.Community.Ledger.Original54CrossedRank
namespace CollatzConjecture.HeavyLockFloorTariff
open Row314FootRank (Foot b19683_12894)
open Row314CommonRank (parent)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
set_option maxRecDepth 36000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

noncomputable abbrev fee := Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade

def d (u : ℕ) := 7306363146034+10711401679872*u
def idx (u : ℕ) := 88087904+129140163*u
private theorem shape (u : ℕ) : d u=parent (127+288*idx u) := by
  unfold d idx parent;omega

theorem foot (u : ℕ) : Foot (parent (226+512*idx u)) := by
  refine ⟨b19683_12894,.of19683_12894,b19683_12894[7]'(by decide +kernel),
    List.getElem_mem (by decide +kernel),?_⟩
  change (82+288*(226+512*idx u))%297538935552=492454744210%297538935552
  unfold idx;omega

theorem tariff (u : ℕ) : fee (d u)=1 := by
  have five : d u%2304=2098 := by unfold d;omega
  have plain : ¬Row314OwnThreeFourFive.Raised (d u) := by unfold Row314OwnThreeFourFive.Raised d;omega
  have keep : Row314StratifiedPrice.Keep LowDonors Donors (d u) :=
    Or.inr (Or.inl ⟨idx u,shape u,foot u⟩)
  have floor : Row314StratifiedPrice.Floor LowDonors (d u) :=
    Or.inr (Or.inl ⟨idx u,shape u,foot u⟩)
  change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (d u)=1
  rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega),
      Row314StratifiedPrice.at_floor grade five plain keep floor]

noncomputable abbrev stock (scale : ℕ) := Row314TwoFamilyIndependentFootprints.weight scale
theorem unit (scale u : ℕ) : stock scale (d u)=d u := by
  have row : d u%2304=2098 := by unfold d;omega
  have live : ThreeRow224Price.Live (d u) := by
    rw [show d u=2098+2304*(d u/2304) by omega];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight scale fee _ (d u)=d u
  rw [ThreeRow314Price.at_open314 live (by omega),tariff,Nat.one_mul]

#print axioms foot
#print axioms unit
end CollatzConjecture.HeavyLockFloorTariff
