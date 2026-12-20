import Collatz.Community.Ledger.Lower16Sibling0Clear
import Collatz.Community.Ledger.Lower16Sibling1Clear
import Collatz.Community.Ledger.Lower16SiblingPaths
import Collatz.Community.Ledger.NativeProfileFlow
import Collatz.Community.Ledger.Row314TwoFamilyPrice
import Collatz.Community.Ledger.Lower16FootException

namespace CollatzConjecture.Lower16SiblingPrice
open Row314CommonRank (parent Guard)

open Row314TwoFamilyIndependentFootprints (Shield CheapSix Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314FootRank (Foot)

open ThreeRow224Price (Live)
open Lower16SiblingPaths (B D F)
open NativeUpperPathAPI (value)
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
def O (z : ℕ):=1524834053938+3522410053632*z
noncomputable abbrev fee:=Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade
noncomputable abbrev stock (L : ℕ):=Row314TariffBottom.weight Row314FootRank.high fee L
variable {L : ℕ}
theorem foot (z : ℕ) : Foot (O z) :=
  NativeProfileFlow.companion .of6561_423 5 (by decide +kernel) _ _ (by decide +kernel) z

private theorem own1_guard {h : ℕ} (hh : h % 2 = 0) : Guard h := by
  rintro (⟨z, hz⟩ | ⟨z, hz⟩ | ⟨g, w, hw, _⟩)
  · change 46 + 162 * h = 64 * z at hz; omega
  · change 56 + 216 * h = 128 * z at hz; omega
  · have hdvd : (4194304 : ℕ) ∣ 4 ^ (g + 11) * w := by
      apply dvd_mul_of_dvd_left _ w
      change (4 : ℕ) ^ 11 ∣ 4 ^ (g + 11)
      exact Nat.pow_dvd_pow 4 (by omega)
    obtain ⟨z, hz⟩ := hdvd
    rw [hz] at hw
    change 3 * (82 + 288 * h) = 278 + 4194304 * z at hw
    omega

private theorem own1_live {h : ℕ} (hh : h % 2 = 0) : Live (parent h) :=
  ⟨Or.inr (Or.inr ⟨h, rfl, own1_guard hh⟩), Or.inr (by unfold parent; omega)⟩

theorem stock_floor {c : ℕ} (own : c%576=82) (clear : ¬Shield c) : 2^96*c ≤ stock L c :=by
  have addr : c=parent (2*(c/576)) :=by unfold parent;omega
  have live : Live c :=by rw [addr];exact own1_live (by omega)
  have rate : 2^96≤fee c :=by
    change _≤Row314TwoFamilyPrice.price _ _ _ _ grade c
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_grade grade own clear]
    exact Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right 96 _)
  rw [show stock L c=fee c*c from ThreeRow314Price.at_open314 live (by omega)]
  exact Nat.mul_le_mul_right _ rate

theorem owner_cap {h z : ℕ} (eq : parent h=O z) (guard : Guard h) : stock L (parent h)≤2^65*O z :=by
  have atRow : (O z)%2304=2098 :=by unfold O;omega
  have nr : ¬Row314OwnThreeFourFive.Raised (O z) :=by unfold Row314OwnThreeFourFive.Raised O;omega
  have live : Live (O z) :=by
    rw [←eq]
    exact ⟨Or.inr (Or.inr ⟨h,rfl,guard⟩),.inr (by rw [eq];omega)⟩
  have rate : fee (O z)≤2^65 :=by
    change Row314TwoFamilyPrice.price _ _ _ _ grade (O z)≤_
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_foot (A:=LowDonors) (X:=Donors) grade atRow nr (foot z)
  rw [eq,show stock L (O z)=fee (O z)*O z from ThreeRow314Price.at_open314 live (by omega)]
  exact Nat.mul_le_mul_right _ rate

theorem fits {h z : ℕ} (eq : parent h=O z) (guard : Guard h) :
    stock L (parent h) ≤ stock L (value D z) ∧ stock L (parent h) ≤ stock L (value F z) :=by
  have cap:=owner_cap (L:=L) eq guard
  have ok {c : ℕ} (lt : O z≤c) (row : c%576=82) (clear : ¬Shield c) : stock L (parent h) ≤ stock L c :=
    cap.trans ((Nat.mul_le_mul (by decide : 2^65≤2^96) lt).trans (stock_floor row clear))
  constructor
  · apply ok (c:=value D z) (by dsimp [O,D,value];omega) (by dsimp [D,value];omega)
    exact Lower16Sibling0Clear.unshielded z
  · apply ok (c:=value F z) (by dsimp [O,F,value];omega) (by dsimp [F,value];omega)
    exact Lower16Sibling1Clear.unshielded z
#print axioms foot
#print axioms fits
end CollatzConjecture.Lower16SiblingPrice
