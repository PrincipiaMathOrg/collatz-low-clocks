import Collatz.Community.Ledger.Row314Floor127PromotionAudit
import Collatz.Community.Ledger.CofactoredEvenHelpers

namespace CollatzConjecture.Kept4127CurrentTransfer
open Function
open Row314FootRank (b729_54 Foot)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors Checked)
open Row314OwnOneFullGradeTable (grade)
open Row314StratifiedPrice (Floor)
open Row314MiddleFootprints (weight Kept)
open ThreeRow224Price (Live)
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 1300

def rawCaller (s : ℕ) := 1188658+2359296*s
def rawHelper (s : ℕ) := 105778+209952*s
def parameter (z : ℕ) := 51462734370352+53496602689536*z
def caller (z : ℕ) := rawCaller (parameter z)
def helper (z : ℕ) := rawHelper (parameter z)

private def c0 : ℕ := 121415823349035180850
private def cStep : ℕ := 126214320739011526656
private def a0 : ℕ := 10804704006524248882
private def aStep : ℕ := 11231718727873462272

private theorem caller_chart (z : ℕ) : caller z=c0+cStep*z := by
  unfold caller rawCaller parameter c0 cStep
  ring

private theorem helper_chart (z : ℕ) : helper z=a0+aStep*z := by
  unfold helper rawHelper parameter a0 aStep
  ring

private theorem chart_mod (x d z M r : ℕ) (initial : x%M=r) (stride : d%M=0) :
    (x+d*z)%M=r := by
  rw [Nat.add_mod,Nat.mul_mod d z M,stride,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod,initial]

private theorem along (x a v j : ℕ) (dvd : 2^j∣a) :
    shortcutStep^[j] (x+a*v)=shortcutStep^[j] x+(shortcutSlope j x*(a/2^j))*v := by
  have form : a*v=2^j*((a/2^j)*v) := by rw [←mul_assoc,Nat.mul_div_cancel' dvd]
  rw [form,shortcutIterate_add_pow,mul_assoc]

private theorem upper_chart (a d z : ℕ) (pos : 0<a) :
    9*(a+d*z)-1=(9*a-1)+(9*d)*z := by
  rw [mul_add,←mul_assoc]
  omega

theorem lower_raw (s : ℕ) : shortcutStep^[17] (rawCaller s)=shortcutStep^[4] (rawHelper s) := by
  unfold rawCaller rawHelper
  rw [along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
    show shortcutStep^[17] 1188658=shortcutStep^[4] 105778 by decide +kernel,
    show shortcutSlope 17 1188658*(2359296/2^17)=
      shortcutSlope 4 105778*(209952/2^4) by decide +kernel]

theorem upper_raw (s : ℕ) : shortcutStep^[13] (9*rawCaller s-1)=9*rawHelper s-1 := by
  unfold rawCaller rawHelper
  rw [upper_chart 1188658 2359296 s (by decide +kernel),
    upper_chart 105778 209952 s (by decide +kernel),along _ _ _ _ (by decide +kernel),
    show shortcutStep^[13] (9*1188658-1)=9*105778-1 by decide +kernel,
    show shortcutSlope 13 (9*1188658-1)*((9*2359296)/2^13)=9*209952 by decide +kernel]

private theorem caller_floor (z : ℕ) : Floor LowDonors (caller z) := by
  have residue : caller z%14693280768=7892904754 := by
    rw [caller_chart]
    exact chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  let w := caller z/14693280768
  let t := 95159+177147*w
  have raw := Nat.mod_add_div (caller z) 14693280768
  rw [residue] at raw
  change 7892904754+14693280768*w=caller z at raw
  have form : caller z=Row314Floor127PromotionAudit.caller t := by
    rw [←raw,Row314Floor127PromotionAudit.caller_chart]
    unfold t
    omega
  have foot : Foot (Row314Floor127PromotionAudit.buyer t) := by
    refine ⟨b729_54,.of729_54,⟨⟨14031830674,13060694016⟩,13,false⟩,
      List.mem_iff_getElem.mpr ⟨16,by decide,rfl⟩,?_⟩
    change Row314Floor127PromotionAudit.buyer t%13060694016=971136658
    rw [Row314Floor127PromotionAudit.buyer_chart]
    unfold t
    rw [show 65170+147456*(95159+177147*w)=(65170+147456*95159)+13060694016*(2*w) by ring,
      Nat.add_mul_mod_self_left]
  rw [form]
  exact Row314Floor127PromotionAudit.previous_floor foot

private theorem helper_direct (z : ℕ) : Row314DirectSupport.Donors (helper z) := by
  have phase : helper z%9663676416=4632486706 := by
    rw [helper_chart]
    exact chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  let w := helper z/9663676416
  have raw := Nat.mod_add_div (helper z) 9663676416
  rw [phase] at raw
  change 4632486706+9663676416*w=helper z at raw
  have large : 9663676416≤helper z := by
    rw [helper_chart]
    exact (by decide +kernel : 9663676416≤a0).trans (Nat.le_add_right a0 _)
  have nonzero : 1≤w := by dsimp [w]; omega
  have form : helper z=14296163122+9663676416*(w-1) := by omega
  exact form.symm ▸ Row314DirectSupport.Donors.gate5 (w-1)

private theorem live_of_phase (n : ℕ) (row : n%288=82) (five : (n/288)%8=7)
    (off : ¬(2^22 : ℕ)∣3*n-278) : Live n := by
  apply ThreeRow224Price.live_of_cheap ?_ (.inr row)
  exact Or.inr (Or.inr ⟨row,by omega,by omega,off⟩)

private theorem helper_weight (z L : ℕ) : weight L (helper z)=helper z := by
  let b := helper z
  have tag : b%9437184=8266546 := by
    unfold b
    rw [helper_chart]
    exact chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have seed : b%4194304=1975090 := by
    unfold b
    rw [helper_chart]
    exact chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have outside : ¬(2^22 : ℕ)∣3*b-278 := by
    rintro ⟨k,hk⟩
    have raw := Nat.mod_add_div b 4194304
    rw [seed] at raw
    change 1975090+4194304*(b/4194304)=b at raw
    change 3*b-278=4194304*k at hk
    omega
  have row : b%288=82 := by omega
  have five : b%2304=2098 := by omega
  have active := live_of_phase b row (by omega) outside
  have ordinary : ¬Row314OwnThreeFourFive.Raised b := by
    unfold Row314OwnThreeFourFive.Raised
    omega
  have extra : LowDonors b := Or.inr (Or.inr (Or.inl (helper_direct z)))
  have floor : Floor LowDonors b := Or.inl extra
  have off : ¬Row314MiddleFootprints.Promoted b := fun hit => hit.2.2.2.1 floor
  have keep := (Row314TwoFamilyIndependentFootprints.protected_five_iff b).mpr (Or.inl floor)
  change Row314MiddleRaise.weight Row314MiddleFootprints.Allowed L b=b
  rw [Row314MiddleRaise.weight_eq off]
  change ThreeRow314Price.weight L (Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade)
    (Row314TariffBottom.ceiling Row314FootRank.high) b=b
  rw [ThreeRow314Price.at_open314 active row,Row314TwoFamilyPrice.off_six grade (by omega : b%4608≠946),
    Row314FlexiblePrice.at_not_one grade (by omega : b%576≠82),
    Row314StratifiedPrice.at_floor grade five ordinary keep floor,Nat.one_mul]

private theorem named_off {v : ℕ} (phase : v%1024=515) :
    (7+8*v)%32768≠20871 ∧ ¬Row314CompSixCuts.Six (7+8*v) ∧
      ¬Row314TwoFamilyIndependentFootprints.Checked (7+8*v) := by
  refine ⟨by omega,?_,?_⟩
  · rintro ⟨t,eq|eq|eq|eq|eq|eq⟩ <;> omega
  intro hit
  rcases hit with cheap|splice|inside|⟨w,h,o⟩
  · have c := cheap_even cheap
    omega
  · have c := splice_even splice
    omega
  · have c := interior_even inside
    omega
  have id : w=v := by omega
  subst w
  rcases o with d|remote
  · rcases d with old|more
    · cases old <;> omega
    · cases more <;> omega
  · cases remote <;> omega

private theorem caller_kept (z : ℕ) : Kept (caller z) := by
  have floor := caller_floor z
  exact ⟨(Row314TwoFamilyIndependentFootprints.protected_five_iff _).mpr (Or.inl floor),
    fun hit => hit.2.2.2.1 floor⟩

private theorem caller_live (z : ℕ) : Live (caller z) := by
  have seed : caller z%4194304=1188658 := by
    rw [caller_chart]
    exact chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have outside : ¬(2^22 : ℕ)∣3*caller z-278 := by
    rintro ⟨k,hk⟩
    have raw := Nat.mod_add_div (caller z) 4194304
    rw [seed] at raw
    change 1188658+4194304*(caller z/4194304)=caller z at raw
    change 3*caller z-278=4194304*k at hk
    omega
  have row : caller z%288=82 := by unfold caller rawCaller; omega
  have five : (caller z/288)%8=7 := by unfold caller rawCaller; omega
  exact live_of_phase _ row five outside

theorem explicit (z : ℕ) :
    ∃ h, caller z=82+288*h ∧ Row314MiddleFootprints.Explicit h := by
  let v := 515+1024*parameter z
  have row : caller z=82+288*(7+8*v) := by unfold caller rawCaller v; ring
  have phase : v%1024=515 := by unfold v; omega
  have off := named_off phase
  refine ⟨7+8*v,row,Or.inr ⟨by omega,?_⟩,off.1,off.2.1,off.2.2⟩
  change Kept (82+288*(7+8*v))
  rw [←row]
  exact caller_kept z

theorem affordable (z L : ℕ) : weight L (helper z)<weight L (caller z) := by
  have shorter : helper z<caller z := by unfold helper caller rawHelper rawCaller; omega
  have row : caller z%288=82 := by unfold caller rawCaller; omega
  have price : 0<Row314MiddleRaise.price Row314MiddleFootprints.Allowed (caller z) :=
    Row314MiddleRaise.positive _ _
  have price_eq : weight L (caller z)=
      Row314MiddleRaise.price Row314MiddleFootprints.Allowed (caller z)*caller z :=
    ThreeRow314Price.at_open314 (caller_live z) row
  rw [helper_weight,price_eq]
  exact shorter.trans_le (Nat.le_mul_of_pos_left _ price)

theorem paid (z L : ℕ) :
    ∃ h, caller z=82+288*h ∧ Row314MiddleFootprints.Explicit h ∧ Row314CommonRank.Paid (weight L) h := by
  obtain ⟨h,row,active⟩ := explicit z
  have unit : helper z%9=1 := by unfold helper rawHelper; omega
  have pos : 0<helper z := by unfold helper rawHelper; omega
  refine ⟨h,row,active,Or.inr (Or.inr (Or.inl ⟨helper z,pos,unit,?_,⟨17,4,?_⟩,⟨13,0,?_⟩⟩))⟩
  · change _<weight L (82+288*h)
    rw [←row]
    exact affordable z L
  · change shortcutStep^[17] (82+288*h)=shortcutStep^[4] (helper z)
    rw [←row]
    exact lower_raw (parameter z)
  change shortcutStep^[13] (9*(82+288*h)-1)=9*helper z-1
  rw [←row]
  exact upper_raw (parameter z)

#print axioms lower_raw
#print axioms upper_raw
#print axioms explicit
#print axioms affordable
#print axioms paid
end CollatzConjecture.Kept4127CurrentTransfer
