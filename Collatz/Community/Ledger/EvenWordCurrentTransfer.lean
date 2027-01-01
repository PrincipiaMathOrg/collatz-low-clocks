import Collatz.Community.Ledger.Row314MiddleFootprints
import Collatz.Community.Ledger.CofactoredEvenHelpers

namespace CollatzConjecture.EvenWordCurrentTransfer
open Function
open ThreeRow224Price (Live)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors Checked)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314MiddleFootprints (weight)
set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 1300

def caller (z : ℕ) := 15045795989650+21134460321792*z
def helper (z : ℕ) := 8463260244178+11888133931008*z
def exterior (z : ℕ) := 21422627493076+30091839012864*z

theorem caller_chart (z : ℕ) :
    caller z=82+576*(601+1024*(25508958+35831808*z)) := by unfold caller; ring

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

theorem lower (z : ℕ) : shortcutStep^[8] (caller z)=shortcutStep^[4] (helper z) := by
  unfold caller helper
  rw [along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
    show shortcutStep^[8] 15045795989650=shortcutStep^[4] 8463260244178 by decide +kernel,
    show shortcutSlope 8 15045795989650*(21134460321792/2^8)=
      shortcutSlope 4 8463260244178*(11888133931008/2^4) by decide +kernel]

theorem upper (z : ℕ) : shortcutStep^[30] (9*caller z-1)=shortcutStep^[26] (9*helper z-1) := by
  unfold caller helper
  rw [upper_chart _ _ _ (by decide +kernel),upper_chart _ _ _ (by decide +kernel),
    along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
    show shortcutStep^[30] (9*15045795989650-1)=shortcutStep^[26] (9*8463260244178-1) by decide +kernel,
    show shortcutSlope 30 (9*15045795989650-1)*((9*21134460321792)/2^30)=
      shortcutSlope 26 (9*8463260244178-1)*((9*11888133931008)/2^26) by decide +kernel]

theorem exterior_merge (z : ℕ) :
    shortcutStep^[21] (exterior z)=shortcutStep^[21] (9*exterior z-1) := by
  unfold exterior
  rw [upper_chart _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
    along _ _ _ _ (by decide +kernel),
    show shortcutStep^[21] 21422627493076=shortcutStep^[21] (9*21422627493076-1) by decide +kernel,
    show shortcutSlope 21 21422627493076*(30091839012864/2^21)=
      shortcutSlope 21 (9*21422627493076-1)*((9*30091839012864)/2^21) by decide +kernel]

theorem caller_shield (z : ℕ) : Shield (caller z) := by
  have ray : caller z=386091154+254803968*(59047+82944*z) := by unfold caller; ring
  rw [ray]
  exact Row314CarrySixShield.direct (.ray3 _)

theorem helper_shield (z : ℕ) : Shield (helper z) := by
  have ray : helper z=23149533394+11609505792*(727+1024*z) := by unfold helper; ring
  rw [ray]
  exact Row314CarrySixShield.direct (.ray6 _)

private theorem off_seed {n r : ℕ} (phase : n%4194304=r) (large : 278≤3*r)
    (outside : (3*r-278)%4194304≠0) : ¬ (2^22 : ℕ)∣3*n-278 := by
  rintro ⟨k,hk⟩
  have raw := Nat.mod_add_div n 4194304
  rw [phase] at raw
  change 3*n-278=4194304*k at hk
  exact outside (by omega)

private theorem live_one (n : ℕ) (one : n%576=82) (off : ¬ (2^22 : ℕ)∣3*n-278) : Live n := by
  have row : n%288=82 := by omega
  have even : (n/288)%2=0 := by omega
  have own : ¬ (2^6 : ℕ)∣46+162*(n/288) := by
    rintro ⟨k,eq⟩
    omega
  have comp : ¬ (2^7 : ℕ)∣56+216*(n/288) := by
    rintro ⟨k,eq⟩
    omega
  exact ThreeRow224Price.live_of_cheap (.inr (.inr ⟨row,own,comp,off⟩)) (.inr row)

private theorem price_shield {n L : ℕ} (one : n%576=82) (live : Live n) (held : Shield n) :
    weight L n=2^30*n := by
  have row : n%288=82 := by omega
  rw [show weight L n=Row314MiddleRaise.price Row314MiddleFootprints.Allowed n*n from
    ThreeRow314Price.at_open314 live row]
  rw [Row314MiddleRaise.non_five (by omega : n%2304≠2098)]
  change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade n*n=_
  rw [Row314TwoFamilyPrice.off_six grade (by omega : n%4608≠946),
    Row314FlexiblePrice.at_low grade one held] <;> rfl

private theorem phase_at (z : ℕ) : ∃ h, caller z=82+288*h ∧ h%7962624=7533746 := by
  have residue : caller z%2293235712=2169718930 :=
    chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  let w := caller z/2293235712
  have raw := Nat.mod_add_div (caller z) 2293235712
  rw [residue] at raw
  change 2169718930+2293235712*w=caller z at raw
  exact ⟨7533746+7962624*w,by omega,by omega⟩

private theorem no_mod {h b a : ℕ} (phase : h%7962624=7533746)
    (off : a % Nat.gcd 7962624 b ≠ 7533746 % Nat.gcd 7962624 b)
    (hit : h%b=a) : False := by
  let g := Nat.gcd 7962624 b
  have left : h%g=7533746%g := by
    rw [←phase, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)]
  have right : h%g=a%g := by
    rw [←hit, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right ..)]
  exact off (right.symm.trans left)

private theorem no_ray {h b a t : ℕ} (phase : h%7962624=7533746)
    (off : a % Nat.gcd 7962624 b ≠ 7533746 % Nat.gcd 7962624 b)
    (hit : h=a+b*t) : False := by
  let g := Nat.gcd 7962624 b
  have left : h%g=7533746%g := by
    rw [←phase, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)]
  have zero : b%g=0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right ..)
  have right : h%g=a%g := by
    rw [hit, Nat.add_mod, Nat.mul_mod b t g, zero, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod]
  exact off (right.symm.trans left)

private theorem notCheap {h : ℕ} (p : h%7962624=7533746) :
    ¬Row314CheapOne.Cheap h := by
  rintro ⟨t,eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq

private theorem notSplice {h : ℕ} (p : h%7962624=7533746) :
    ¬Row314CheapOneSplice.Splice h := by
  rintro ⟨t,eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq

private theorem notInterior {h : ℕ} (p : h%7962624=7533746) :
    ¬Row314JointInterior.Interior h := by
  intro cell
  rcases cell with a|b|c
  · unfold Row314JointInterior.Part0 at a
    rcases a with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> exact no_mod p (by decide +kernel) eq
  · unfold Row314JointInterior.Part1 at b
    rcases b with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> exact no_mod p (by decide +kernel) eq
  · unfold Row314JointInterior.Part2 at c
    exact no_mod p (by decide +kernel) c

private theorem named_off {h : ℕ} (p : h%7962624=7533746) :
    h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧ ¬Checked h := by
  refine ⟨by omega,?_,?_⟩
  · rintro ⟨t,eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq
  rintro (c|s|i|⟨v,r,_⟩)
  · exact notCheap p c
  · exact notSplice p s
  · exact notInterior p i
  omega


theorem explicit (z : ℕ) :
    ∃ h, caller z=82+288*h ∧ Row314MiddleFootprints.Explicit h := by
  obtain ⟨h,form,phase⟩ := phase_at z
  have off := named_off phase
  refine ⟨h,form,Or.inl ⟨by omega,?_⟩,off.1,off.2.1,off.2.2⟩
  change Shield (82+288*h)
  rw [←form]
  exact caller_shield z

theorem affordable (z L : ℕ) : weight L (helper z)<weight L (caller z) := by
  have cOne : caller z%576=82 := chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have aOne : helper z%576=82 := chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have cSeed : caller z%4194304=1263762 := chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have aSeed : helper z%4194304=2021586 := chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have cLive := live_one _ cOne (off_seed cSeed (by decide) (by decide))
  have aLive := live_one _ aOne (off_seed aSeed (by decide) (by decide))
  rw [price_shield aOne aLive (helper_shield z),price_shield cOne cLive (caller_shield z)]
  exact Nat.mul_lt_mul_of_pos_left (by unfold caller helper; omega) (by decide)

theorem paid (z L : ℕ) :
    ∃ h, caller z=82+288*h ∧ Row314MiddleFootprints.Explicit h ∧ Row314CommonRank.Paid (weight L) h := by
  obtain ⟨h,form,active⟩ := explicit z
  have unit : helper z%9=1 := chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have pos : 0<helper z := by unfold helper; omega
  refine ⟨h,form,active,Or.inr (Or.inr (Or.inl ⟨helper z,pos,unit,?_,⟨8,4,?_⟩,⟨30,26,?_⟩⟩))⟩
  · change _<weight L (82+288*h)
    rw [←form]
    exact affordable z L
  · change shortcutStep^[8] (82+288*h)=_
    rw [←form]
    exact lower z
  change shortcutStep^[30] (9*(82+288*h)-1)=_
  rw [←form]
  exact upper z

theorem free50 (z : ℕ) : OriginalPaidRayResidual.Merged (82+576*(12978+131072*z)) := by
  have form : 82+576*(12978+131072*z)=7475410+75497472*z := by ring
  rw [form]
  refine ⟨23,?_⟩
  rw [upper_chart _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
    along _ _ _ _ (by decide +kernel),
    show shortcutStep^[23] 7475410=shortcutStep^[23] (9*7475410-1) by decide +kernel,
    show shortcutSlope 23 7475410*(75497472/2^23)=
      shortcutSlope 23 (9*7475410-1)*((9*75497472)/2^23) by decide +kernel]

#print axioms lower
#print axioms upper
#print axioms exterior_merge
#print axioms explicit
#print axioms affordable
#print axioms paid
#print axioms free50
end CollatzConjecture.EvenWordCurrentTransfer
