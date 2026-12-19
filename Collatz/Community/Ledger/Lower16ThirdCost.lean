import Collatz.Community.Ledger.Lower16SiblingPrice
import Collatz.Community.Ledger.Lower16ThirdSiblingExact
namespace CollatzConjecture.Lower16ThirdCost
open Lower16SiblingPrice (stock fee O)
open Lower16ThirdSiblingExact (G)
open Row314CommonRank (parent Guard)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix Donors)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open ThreeRow224Price (Live)
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000
variable {L : ℕ}

theorem owner_exact {h z : ℕ} (eq : parent h=O z) (guard : Guard h) : stock L (parent h)=2^65*O z :=by
  have atRow : (O z)%2304=2098 :=by unfold O;omega
  have nr : ¬Row314OwnThreeFourFive.Raised (O z) :=by unfold Row314OwnThreeFourFive.Raised O;omega
  have live : Live (O z) :=by
    rw [←eq]
    exact ⟨Or.inr (Or.inr ⟨h,rfl,guard⟩),.inr (by rw [eq];omega)⟩
  have foot:=Lower16SiblingPrice.foot z
  have keep : Row314StratifiedPrice.Keep LowDonors Donors (O z) :=Row314JointPrice.keep_of_foot foot
  have middle : Row314StratifiedPrice.Middle (O z) :=.inl foot
  have inside : Lower16FootException.cells.hit (O z)=true :=by
    change decide (O z%13759414272=11298484018%13759414272)=true
    apply decide_eq_true;unfold O;omega
  have noFloor : ¬Row314StratifiedPrice.Floor LowDonors (O z) :=by
    rintro (low|⟨w,hit,_⟩|⟨w,hit,_⟩)
    · exact Lower16FootException.noLow inside low
    · change O z=82+288*(127+288*w) at hit
      unfold O at hit;omega
    · change O z=82+288*(1007+1728*w) at hit
      unfold O at hit;omega
  have rate : fee (O z)=2^65 :=by
    change Row314TwoFamilyPrice.price _ _ _ _ grade (O z)=_
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    change Row314StratifiedPrice.price LowDonors Donors grade (O z)=Row314StratifiedPrice.middleCharge
    simp [Row314StratifiedPrice.price, atRow, nr, keep, noFloor, middle]
  rw [eq,show stock L (O z)=fee (O z)*O z from ThreeRow314Price.at_open314 live (by omega),rate]

theorem iff_fit {h z : ℕ} (eq : parent h=O z) (guard : Guard h) :
   stock L (parent h) ≤ stock L (G z) ↔ z%129140163≠76024744 :=by
  have row : G z%576=82 :=by unfold G;omega
  rw [owner_exact eq guard]
  constructor
  · intro high phase
    have sh := (Lower16ThirdSiblingExact.iff_phase z).mpr phase
    have e : fee (G z)=2^30 :=by
      change Row314TwoFamilyPrice.price _ _ _ _ grade (G z)=_
      rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_low grade row sh]
      rfl
    have live : Live (G z) :=by
      let j:=2*(G z/576)
      have shape : G z=parent j :=by unfold parent j;omega
      rw [shape]
      refine ⟨Or.inr (Or.inr ⟨j,rfl,?_⟩),.inr (by unfold parent;omega)⟩
      rintro (⟨w,p⟩|⟨w,p⟩|⟨k,w,p,_⟩)
      · change 46+162*j=64*w at p
        unfold j at p;omega
      · change 56+216*j=128*w at p
        unfold j at p;omega
      · have dvd : (256:ℕ)∣4^(k+11)*w :=dvd_mul_of_dvd_left (Nat.pow_dvd_pow 4 (by omega : 4≤k+11)) w
        obtain ⟨t,dt⟩:=dvd
        rw [dt,←shape] at p
        unfold G at p;omega
    rw [show stock L (G z)=fee (G z)*G z from ThreeRow314Price.at_open314 live (by omega),e] at high
    unfold O G at high;omega
  · intro miss
    have no : ¬Shield (G z) :=fun sh=>miss ((Lower16ThirdSiblingExact.iff_phase z).mp sh)
    have bound:=Lower16SiblingPrice.stock_floor (L:=L) row no
    have val : O z≤G z :=by unfold O G;omega
    exact (Nat.mul_le_mul (by decide : 2^65≤2^96) val).trans bound
#print axioms owner_exact
#print axioms iff_fit
end CollatzConjecture.Lower16ThirdCost
