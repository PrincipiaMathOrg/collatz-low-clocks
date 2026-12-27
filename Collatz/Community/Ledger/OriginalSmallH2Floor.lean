import Collatz.Community.Ledger.OriginalSmallTariffAnchor
import Collatz.Community.Ledger.OriginalSmallCompanionFoot
import Collatz.Community.Ledger.OriginalSmallLowDonors
import Collatz.Community.Ledger.OriginalMiddleOwnerTariff
namespace CollatzConjecture.OriginalSmallH2Floor
open Row314CommonRank (parent)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentPointed (fee)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314OwnOneFullGradeTable (grade)
open OriginalSmallTariffAnchor (point)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 10000000

theorem no_floor {t : ℕ} (small : t<633) :
    ¬Row314StratifiedPrice.Floor LowDonors (2098+2304*t) :=by
  rintro (low|⟨u,eq,foot⟩|⟨u,eq,low⟩)
  · exact OriginalSmallLowDonors.no_low (Or.inl ⟨t,small,rfl⟩) low
  · change 2098+2304*t=82+288*(127+288*u) at eq
    have h : u<18 :=by omega
    have id : parent (226+512*u)=OriginalSmallCompanionFoot.target u :=by unfold parent OriginalSmallCompanionFoot.target;ring
    change Row314FootRank.Foot (parent (226+512*u)) at foot
    rw [id] at foot
    exact OriginalSmallCompanionFoot.none h foot
  · change 2098+2304*t=82+288*(1007+1728*u) at eq
    have h : u<3 :=by omega
    exact OriginalSmallLowDonors.no_low (Or.inr ⟨u,h,by change 82+288*(4775+8192*u)=_;ring⟩) low

theorem cheap {t : ℕ} (small : t<633) :
    OriginalMarkedOwner.tariff point<OriginalMarkedOwner.tariff (2098+2304*t) :=by
  classical
  let o:=2098+2304*t
  have five : o%2304=2098 := by dsimp [o];omega
  have plain : ¬Row314OwnThreeFourFive.Raised o :=by unfold Row314OwnThreeFourFive.Raised o;omega
  have prior : 2^30≤fee o :=by
    change 2^30≤Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade o
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    unfold Row314StratifiedPrice.price
    rw [if_pos ⟨five,plain⟩]
    split
    · decide +kernel
    rw [if_neg (no_floor small)]
    split <;> decide +kernel
  have live : ThreeRow224Price.Live o :=Original54CrossedRank.h2live t
  rw [OriginalSmallTariffAnchor.price]
  change point<ThreeRow314Price.weight _ fee _ o
  rw [ThreeRow314Price.at_open314 live (by omega)]
  have pos : 0<o :=by dsimp [o];omega
  exact (by decide : point<2^30).trans_le (prior.trans (Nat.le_mul_of_pos_right _ pos))
#print axioms no_floor
#print axioms cheap
end CollatzConjecture.OriginalSmallH2Floor
