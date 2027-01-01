import Collatz.Community.Ledger.WalletFirstOriginalFloor
import Collatz.Community.Ledger.WalletLastPivotRank
namespace CollatzConjecture.WalletGlobalMarkFailure
open WalletFirstOriginalFloor (first)
open WalletLastPivotRank (stock_floor)
open Row314CommonRank (parent Paid)
open Row314BatchRetainedShield (stock)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix Donors)
open Row314TwoFamilyIndependentPointed (Keep fee)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314StratifiedPrice (Floor Middle)
open RayFortyClass1841 (Mark)
local notation "T" =>shortcutStep
theorem cheap : stock first=first:=stock_floor (by decide +kernel) (by decide +kernel) WalletFirstOriginalFloor.present
theorem left : T^[46] first=1:=by decide +kernel
theorem right : T^[130] (9*first-1)=1:=by decide +kernel
private theorem merged : T^[130] first=T^[130] (9*first-1):=by decide +kernel

/-- Every five-gate eligibility witness has a uniformly cheaper convergent donor,
unless it is that actual first Floor, whose arms coalesce. -/
theorem pay {h : ℕ} (five : h%8=7) (exc : h%32768≠20871) (keep : Keep (parent h))
    (l : ShortcutReachesOne (parent h)) (r : ShortcutReachesOne (9*parent h-1)) : Paid stock h :=by
  classical
  let b:=parent h
  have ph : b%2304=2098:=by dsimp [b,parent];omega
  have nr : ¬Row314OwnThreeFourFive.Raised b:=by unfold Row314OwnThreeFourFive.Raised b parent;omega
  by_cases eq : b=first
  · refine Or.inl ⟨130,?_⟩
    change T^[130] b=T^[130] (9*b-1);rw [eq];exact merged
  have cost : first<stock b:=by
    by_cases fl : Floor LowDonors b
    · rw [stock_floor ph nr fl]
      exact lt_of_le_of_ne (WalletFirstOriginalFloor.minimum ph fl) (Ne.symm eq)
    have live : ThreeRow224Price.Live b:=by
      have shape : b=2098+2304*(b/2304):=by omega
      exact shape ▸ Original54CrossedRank.h2live _
    change ThreeRow314Price.weight ThreeRow224Closed.scale _ _ b>first
    rw [ThreeRow314Price.at_open314 live (by omega),Row314TwoFamilyPrice.off_six grade (by omega),
      Row314FlexiblePrice.at_not_one grade (by omega)]
    have kp : Row314StratifiedPrice.Keep LowDonors Donors b:=keep
    have pos : 0<b:=by dsimp [b,parent];omega
    by_cases m : Middle b
    · have rate : Row314StratifiedPrice.price LowDonors Donors grade b=Row314StratifiedPrice.middleCharge :=by
        simp [Row314StratifiedPrice.price,ph,nr,kp,fl,m]
      rw [rate];change 1460530<36893488147419103232*b;omega
    · have rate : Row314StratifiedPrice.price LowDonors Donors grade b=Row314StratifiedPrice.gradeCharge :=by
        simp [Row314StratifiedPrice.price,ph,nr,kp,fl,m]
      rw [rate];change 1460530<19807040628566084398385987584*b;omega
  have cash : stock first<stock (parent h):=by rw [cheap];exact cost
  obtain ⟨i,li⟩:=l;obtain ⟨j,rj⟩:=r
  exact Or.inr (Or.inr (Or.inl ⟨first,by decide,by decide,cash,⟨i,46,li.trans left.symm⟩,⟨j,130,rj.trans right.symm⟩⟩))

theorem witness {extra : ℕ→Prop} {c : ℕ} (m : Mark extra c) :
    ∃ h,Row314CostedPointed.terminal h c ∧
      (¬ShortcutReachesOne (parent h) ∨ ¬ShortcutReachesOne (9*parent h-1)) :=by
  obtain ⟨_,h,_,res,five,used,_⟩:=m
  have keep : Keep (parent h):=by
    rcases res.1 with ⟨even,_⟩|⟨_,kp⟩
    · omega
    · exact kp
  refine ⟨h,used,?_⟩
  by_contra! both
  exact res.2.2.2.1 (pay five res.2.1 keep both.1 both.2)
#print axioms pay
#print axioms witness
end CollatzConjecture.WalletGlobalMarkFailure
