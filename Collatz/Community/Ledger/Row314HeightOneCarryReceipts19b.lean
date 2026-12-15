-- Collatz/Community/Ledger/Row314HeightOneCarryReceipts19b.lean
import Collatz.Community.Ledger.RationalShieldPayment

namespace CollatzConjecture.Row314HeightOneCarryReceipts19b
open Function
open ThreeHeightSixGateCertificates (Gate value)
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open Row314MiddleFootprints (weight)
open Row314FootOne (Ticket)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors Checked)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 1300

private theorem chart_mod (x d z M r : ℕ) (initial : x%M=r) (stride : d%M=0) :
    (x+d*z)%M=r := by
  rw [Nat.add_mod, Nat.mul_mod d z M, stride, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod, initial]

private theorem shifted_div (x d y m : ℕ) (good : d ≤ x) (pm : 0 < m) :
    (x+m*y-d)/m=(x-d)/m+y := by
  rw [show x+m*y-d=x-d+m*y by omega,Nat.add_mul_div_left _ _ pm]

private theorem along (x a v j : ℕ) (dvd : 2^j∣a) :
    shortcutStep^[j] (x+a*v)=shortcutStep^[j] x+(shortcutSlope j x*(a/2^j))*v := by
  have form : a*v=2^j*((a/2^j)*v) := by rw [←mul_assoc,Nat.mul_div_cancel' dvd]
  rw [form,shortcutIterate_add_pow,mul_assoc]

private theorem upper_chart (a d z : ℕ) (pos : 0<a) :
    9*(a+d*z)-1=(9*a-1)+(9*d)*z := by
  rw [mul_add,←mul_assoc]
  omega

theorem price_ge {c : ℕ} (one : c%576=82) (notFive : c%2304≠2098)
    (notSix : c%4608≠946) :
    2^30 ≤ Row314MiddleRaise.price Row314MiddleFootprints.Allowed c := by
  rw [Row314MiddleRaise.non_five notFive]
  change 2^30 ≤ Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade c
  rw [Row314TwoFamilyPrice.off_six grade notSix]
  by_cases hit : Shield c
  · rw [Row314FlexiblePrice.at_low grade one hit]
    exact le_rfl
  · rw [Row314FlexiblePrice.at_grade grade one hit]
    unfold Row314FootRank.factor
    exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem off_seed {n : ℕ} (phase : n%4194304=1681042) :
    ¬ (2^22 : ℕ) ∣ 3*n-278 := by
  rintro ⟨k,hk⟩
  have raw := Nat.mod_add_div n 4194304
  rw [phase] at raw
  change 3*n-278=4194304*k at hk
  omega

namespace R375995230
private def c0 : ℕ := (11*2^86*375995230-2003231594)/243
private def cStep : ℕ := 11*2^86*3^15
private def a0 : ℕ := (11*2^91*375995230-64108577674)/243
private def aStep : ℕ := 11*2^91*3^15

def caller (z : ℕ) := c0+cStep*z
def helper (z : ℕ) := a0+aStep*z

theorem coordinates (z : ℕ) :
    caller z=(11*2^86*(375995230+3486784401*z)-2003231594)/243 ∧
      helper z=(11*2^91*(375995230+3486784401*z)-64108577674)/243 := by
  have cAdd : (11:ℕ)*2^86*(375995230+3486784401*z) =
      11*2^86*375995230+243*(cStep*z) := by
    rw [mul_add]
    have step : (11:ℕ)*2^86*3486784401=243*cStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have aAdd : (11:ℕ)*2^91*(375995230+3486784401*z) =
      11*2^91*375995230+243*(aStep*z) := by
    rw [mul_add]
    have step : (11:ℕ)*2^91*3486784401=243*aStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have cp : 2003231594≤11*(2:ℕ)^86*375995230 := by decide +kernel
  have ap : 64108577674≤11*(2:ℕ)^91*375995230 := by decide +kernel
  constructor
  · unfold caller c0
    rw [cAdd, shifted_div _ _ _ _ cp (by decide : 0<243)]
  unfold helper a0
  rw [aAdd, shifted_div _ _ _ _ ap (by decide : 0<243)]

theorem lower (z : ℕ) :
    shortcutStep^[38] (caller z)=shortcutStep^[43] (helper z) := by
  unfold caller helper
  rw [along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[38] c0=shortcutStep^[43] a0 by decide +kernel,
      show shortcutSlope 38 c0*(cStep/2^38)=shortcutSlope 43 a0*(aStep/2^43) by decide +kernel]

theorem upper (z : ℕ) :
    shortcutStep^[86] (9*caller z-1)=shortcutStep^[91] (9*helper z-1) := by
  unfold caller helper
  rw [upper_chart c0 cStep z (by decide +kernel),upper_chart a0 aStep z (by decide +kernel),
      along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[86] (9*c0-1)=shortcutStep^[91] (9*a0-1) by decide +kernel,
      show shortcutSlope 86 (9*c0-1)*((9*cStep)/2^86)=
        shortcutSlope 91 (9*a0-1)*((9*aStep)/2^91) by decide +kernel]

private theorem helper_weight (z L : ℕ) : weight L (helper z)=helper z := by
  have residue : helper z%14693280768=7892904754 :=
    chart_mod a0 aStep z _ _ (by decide +kernel) (by decide +kernel)
  let w := helper z/14693280768
  let t := 95159+177147*w
  have raw := Nat.mod_add_div (helper z) 14693280768
  rw [residue] at raw
  change 7892904754+14693280768*w=helper z at raw
  have eq : helper z=Row314Floor127PromotionAudit.caller t := by
    rw [←raw,Row314Floor127PromotionAudit.caller_chart]
    unfold t
    omega
  have foot : Row314FootRank.Foot (Row314Floor127PromotionAudit.buyer t) := by
    refine ⟨Row314FootRank.b729_54, .of729_54, Row314FootRank.b729_54[16]'(by decide),List.getElem_mem _,?_⟩
    have hdiv : 26121388032 % (Row314FootRank.b729_54[16]'(by decide)).form.slope = 0 := by decide +kernel
    have hres : 14031830674 % (Row314FootRank.b729_54[16]'(by decide)).form.slope =
        (Row314FootRank.b729_54[16]'(by decide)).form.constant %
        (Row314FootRank.b729_54[16]'(by decide)).form.slope := by decide +kernel
    rw [Row314Floor127PromotionAudit.buyer_chart]
    unfold t
    rw [show 65170+147456*(95159+177147*w)=14031830674+26121388032*w by ring,
      Nat.add_mod, Nat.mul_mod 26121388032 w _, hdiv, zero_mul, Nat.zero_mod, add_zero,
      Nat.mod_mod, hres]
  rw [eq]
  exact Row314Floor127PromotionAudit.old_weight foot L

private theorem phase_at (z : ℕ) : ∃ h, caller z=82+288*h ∧ h%109561042308169728=16163291061251106 := by
  have residue : caller z % 31553580184752881664=4655027825640318610 :=
    chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)
  let w := caller z/31553580184752881664
  have raw := Nat.mod_add_div (caller z) 31553580184752881664
  rw [residue] at raw
  change 4655027825640318610+31553580184752881664*w=caller z at raw
  exact ⟨16163291061251106+109561042308169728*w,by omega,by omega⟩

theorem phase_h (z : ℕ) : ∃ h, caller z=82+288*h ∧ h%2=0 ∧ h%32768=27682 := by
  obtain ⟨h,form,phase⟩ := phase_at z
  exact ⟨h,form,by omega,by omega⟩

private theorem live (z : ℕ) : Live (caller z) := by
  obtain ⟨h,form,phase⟩ := phase_at z
  have row : caller z%288=82 := by rw [form];omega
  have index : caller z/288=h := by rw [form];omega
  have off : caller z%4194304=1681042 :=
    chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)
  have even : h%2=0 := by omega
  have own : ¬ (2^6 : ℕ) ∣ 46+162*h := by
    clear * - even
    rintro ⟨k,eq⟩
    omega
  have comp : ¬ (2^7 : ℕ) ∣ 56+216*h := by
    clear * - even
    rintro ⟨k,eq⟩
    omega
  apply ThreeRow224Price.live_of_cheap ?_ (.inr row)
  exact Or.inr (Or.inr ⟨row,index.symm ▸ own,index.symm ▸ comp,off_seed off⟩)

theorem live_caller (z : ℕ) : Live (caller z) := live z

private theorem no_mod {h b a : ℕ} (phase : h%109561042308169728=16163291061251106)
    (off : a % Nat.gcd 109561042308169728 b ≠ 16163291061251106 % Nat.gcd 109561042308169728 b)
    (hit : h%b=a) : False := by
  let g := Nat.gcd 109561042308169728 b
  have left : h%g=16163291061251106%g := by
    rw [←phase, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)]
  have right : h%g=a%g := by
    rw [←hit, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right ..)]
  exact off (right.symm.trans left)

private theorem no_ray {h b a t : ℕ} (phase : h%109561042308169728=16163291061251106)
    (off : a % Nat.gcd 109561042308169728 b ≠ 16163291061251106 % Nat.gcd 109561042308169728 b)
    (hit : h=a+b*t) : False := by
  let g := Nat.gcd 109561042308169728 b
  have left : h%g=16163291061251106%g := by
    rw [←phase, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)]
  have zero : b%g=0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right ..)
  have right : h%g=a%g := by
    rw [hit, Nat.add_mod, Nat.mul_mod b t g, zero, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod]
  exact off (right.symm.trans left)

private theorem notCheap {h : ℕ} (p : h%109561042308169728=16163291061251106) :
    ¬Row314CheapOne.Cheap h := by
  rintro ⟨t,eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq

private theorem notSplice {h : ℕ} (p : h%109561042308169728=16163291061251106) :
    ¬Row314CheapOneSplice.Splice h := by
  rintro ⟨t,eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq

private theorem notInterior {h : ℕ} (p : h%109561042308169728=16163291061251106) :
    ¬Row314JointInterior.Interior h := by
  intro cell
  rcases cell with a|b|c
  · unfold Row314JointInterior.Part0 at a
    rcases a with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> exact no_mod p (by decide +kernel) eq
  · unfold Row314JointInterior.Part1 at b
    rcases b with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> exact no_mod p (by decide +kernel) eq
  · unfold Row314JointInterior.Part2 at c
    exact no_mod p (by decide +kernel) c

private theorem named_off {h : ℕ} (p : h%109561042308169728=16163291061251106) :
    h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧ ¬Checked h := by
  refine ⟨by omega,?_,?_⟩
  · rintro ⟨t,eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq
  rintro (c|s|i|⟨v,rr,_⟩)
  · exact notCheap p c
  · exact notSplice p s
  · exact notInterior p i
  omega


theorem receipt (z : ℕ) :
    ∃ h, caller z=82+288*h ∧ h%2=0 ∧ h%32768=27682 ∧ h%32768≠20871 ∧
      ¬Row314CompSixCuts.Six h ∧ ¬Checked h := by
  obtain ⟨h,form,phase⟩ := phase_at z
  have off := named_off phase
  exact ⟨h,form,by omega,by omega,off.1,off.2.1,off.2.2⟩

private theorem caller_weight_ge (z L : ℕ) : 2^30*caller z≤weight L (caller z) := by
  obtain ⟨h,shape,phase⟩ := phase_at z
  have row : caller z%288=82 := by rw [shape];omega
  have even : caller z%576=82 := by omega
  have notFive : caller z%2304≠2098 := by omega
  have notSix : caller z%4608≠946 := by omega
  have Live := live z
  rw [show weight L (caller z)=Row314MiddleRaise.price Row314MiddleFootprints.Allowed (caller z)*caller z from
    ThreeRow314Price.at_open314 Live row]
  exact Nat.mul_le_mul_right _ (price_ge even notFive notSix)

theorem weights (z L : ℕ) : weight L (helper z)=helper z ∧ 2^30*caller z≤weight L (caller z) :=
  ⟨helper_weight z L,caller_weight_ge z L⟩

theorem affordable (z L : ℕ) : weight L (helper z)<weight L (caller z) := by
  rw [helper_weight]
  have chart : (2:ℕ)^30*caller z=2^30*c0+(2^30*cStep)*z := by
    unfold caller
    rw [mul_add,←mul_assoc (2^30) cStep z]
  have lt : helper z<2^30*caller z := by
    rw [chart]
    unfold helper
    exact Nat.add_lt_add_of_lt_of_le (by decide +kernel : a0<2^30*c0)
      (Nat.mul_le_mul_right z (by decide +kernel : aStep≤2^30*cStep))
  exact lt.trans_le (caller_weight_ge z L)

theorem paid (z L : ℕ) :
    ∃ h, caller z=82+288*h ∧ ((h%2=0 ∧ h%32768=27682 ∧ h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧ ¬Checked h) ∧ Row314CommonRank.Paid (weight L) h) := by
  obtain ⟨h,form,active⟩ := receipt z
  have unit : helper z%9=1 := chart_mod a0 aStep z _ _ (by decide +kernel) (by decide +kernel)
  have pos : 0<helper z := (by decide +kernel : 0<a0).trans_le (Nat.le_add_right a0 _)
  refine ⟨h,form,?_⟩
  refine And.intro active ?_
  refine Or.inr (Or.inr (Or.inl ⟨helper z,pos,unit,?_,⟨38,43,?_⟩,⟨86,91,?_⟩⟩))
  · change _<weight L (82+288*h)
    rw [←form]
    exact affordable z L
  · change shortcutStep^[38] (82+288*h)=_
    rw [←form]
    exact lower z
  change shortcutStep^[86] (9*(82+288*h)-1)=_
  rw [←form]
  exact upper z

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (z L : ℕ) (below : TriplingAgreementBelowWith (weight L) P (caller z)) :
    Q P (caller z) := by
  obtain ⟨h,form,active⟩ := paid z L
  have receipt := active.2
  rw [form] at below ⊢
  exact Row314CommonRank.pay inv receipt below


end R375995230


namespace R48108923602
private def c0 : ℕ := (11*2^86*48108923602-2003231594)/243
private def cStep : ℕ := 11*2^86*3^18
private def a0 : ℕ := (11*2^91*48108923602-64108577674)/243
private def aStep : ℕ := 11*2^91*3^18

def caller (z : ℕ) := c0+cStep*z
def helper (z : ℕ) := a0+aStep*z

theorem coordinates (z : ℕ) :
    caller z=(11*2^86*(48108923602+94143178827*z)-2003231594)/243 ∧
      helper z=(11*2^91*(48108923602+94143178827*z)-64108577674)/243 := by
  have cAdd : (11:ℕ)*2^86*(48108923602+94143178827*z) =
      11*2^86*48108923602+243*(cStep*z) := by
    rw [mul_add]
    have step : (11:ℕ)*2^86*94143178827=243*cStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have aAdd : (11:ℕ)*2^91*(48108923602+94143178827*z) =
      11*2^91*48108923602+243*(aStep*z) := by
    rw [mul_add]
    have step : (11:ℕ)*2^91*94143178827=243*aStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have cp : 2003231594≤11*(2:ℕ)^86*48108923602 := by decide +kernel
  have ap : 64108577674≤11*(2:ℕ)^91*48108923602 := by decide +kernel
  constructor
  · unfold caller c0
    rw [cAdd, shifted_div _ _ _ _ cp (by decide : 0<243)]
  unfold helper a0
  rw [aAdd, shifted_div _ _ _ _ ap (by decide : 0<243)]

theorem lower (z : ℕ) :
    shortcutStep^[38] (caller z)=shortcutStep^[43] (helper z) := by
  unfold caller helper
  rw [along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[38] c0=shortcutStep^[43] a0 by decide +kernel,
      show shortcutSlope 38 c0*(cStep/2^38)=shortcutSlope 43 a0*(aStep/2^43) by decide +kernel]

theorem upper (z : ℕ) :
    shortcutStep^[86] (9*caller z-1)=shortcutStep^[91] (9*helper z-1) := by
  unfold caller helper
  rw [upper_chart c0 cStep z (by decide +kernel),upper_chart a0 aStep z (by decide +kernel),
      along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[86] (9*c0-1)=shortcutStep^[91] (9*a0-1) by decide +kernel,
      show shortcutSlope 86 (9*c0-1)*((9*cStep)/2^86)=
        shortcutSlope 91 (9*a0-1)*((9*aStep)/2^91) by decide +kernel]

private theorem helper_weight (z L : ℕ) : weight L (helper z)=helper z := by
  have residue : helper z%396718580736=301043708722 :=
    chart_mod a0 aStep z _ _ (by decide +kernel) (by decide +kernel)
  let w := helper z/396718580736
  let t := 3629481+4782969*w
  have raw := Nat.mod_add_div (helper z) 396718580736
  rw [residue] at raw
  change 301043708722+396718580736*w=helper z at raw
  have eq : helper z=Row314Floor127PromotionAudit.caller t := by
    rw [←raw,Row314Floor127PromotionAudit.caller_chart]
    unfold t
    omega
  have foot : Row314FootRank.Foot (Row314Floor127PromotionAudit.buyer t) := by
    refine ⟨Row314FootRank.b6561_858, .of6561_858, Row314FootRank.b6561_858[12]'(by decide),List.getElem_mem _,?_⟩
    have hdiv : 705277476864 % (Row314FootRank.b6561_858[12]'(by decide)).form.slope = 0 := by decide +kernel
    have hres : 535188815506 % (Row314FootRank.b6561_858[12]'(by decide)).form.slope =
        (Row314FootRank.b6561_858[12]'(by decide)).form.constant %
        (Row314FootRank.b6561_858[12]'(by decide)).form.slope := by decide +kernel
    rw [Row314Floor127PromotionAudit.buyer_chart]
    unfold t
    rw [show 65170+147456*(3629481+4782969*w)=535188815506+705277476864*w by ring,
      Nat.add_mod, Nat.mul_mod 705277476864 w _, hdiv, zero_mul, Nat.zero_mod, add_zero,
      Nat.mod_mod, hres]
  rw [eq]
  exact Row314Floor127PromotionAudit.old_weight foot L

private theorem phase_at (z : ℕ) : ∃ h, caller z=82+288*h ∧ h%328683126924509184=47771089263881250 := by
  have residue : caller z % 94660740554258644992=13758073707997800082 :=
    chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)
  let w := caller z/94660740554258644992
  have raw := Nat.mod_add_div (caller z) 94660740554258644992
  rw [residue] at raw
  change 13758073707997800082+94660740554258644992*w=caller z at raw
  exact ⟨47771089263881250+328683126924509184*w,by omega,by omega⟩

theorem phase_h (z : ℕ) : ∃ h, caller z=82+288*h ∧ h%2=0 ∧ h%32768=27682 := by
  obtain ⟨h,form,phase⟩ := phase_at z
  exact ⟨h,form,by omega,by omega⟩

private theorem live (z : ℕ) : Live (caller z) := by
  obtain ⟨h,form,phase⟩ := phase_at z
  have row : caller z%288=82 := by rw [form];omega
  have index : caller z/288=h := by rw [form];omega
  have off : caller z%4194304=1681042 :=
    chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)
  have even : h%2=0 := by omega
  have own : ¬ (2^6 : ℕ) ∣ 46+162*h := by
    clear * - even
    rintro ⟨k,eq⟩
    omega
  have comp : ¬ (2^7 : ℕ) ∣ 56+216*h := by
    clear * - even
    rintro ⟨k,eq⟩
    omega
  apply ThreeRow224Price.live_of_cheap ?_ (.inr row)
  exact Or.inr (Or.inr ⟨row,index.symm ▸ own,index.symm ▸ comp,off_seed off⟩)

theorem live_caller (z : ℕ) : Live (caller z) := live z

private theorem no_mod {h b a : ℕ} (phase : h%328683126924509184=47771089263881250)
    (off : a % Nat.gcd 328683126924509184 b ≠ 47771089263881250 % Nat.gcd 328683126924509184 b)
    (hit : h%b=a) : False := by
  let g := Nat.gcd 328683126924509184 b
  have left : h%g=47771089263881250%g := by
    rw [←phase, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)]
  have right : h%g=a%g := by
    rw [←hit, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right ..)]
  exact off (right.symm.trans left)

private theorem no_ray {h b a t : ℕ} (phase : h%328683126924509184=47771089263881250)
    (off : a % Nat.gcd 328683126924509184 b ≠ 47771089263881250 % Nat.gcd 328683126924509184 b)
    (hit : h=a+b*t) : False := by
  let g := Nat.gcd 328683126924509184 b
  have left : h%g=47771089263881250%g := by
    rw [←phase, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)]
  have zero : b%g=0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right ..)
  have right : h%g=a%g := by
    rw [hit, Nat.add_mod, Nat.mul_mod b t g, zero, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod]
  exact off (right.symm.trans left)

private theorem notCheap {h : ℕ} (p : h%328683126924509184=47771089263881250) :
    ¬Row314CheapOne.Cheap h := by
  rintro ⟨t,eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq

private theorem notSplice {h : ℕ} (p : h%328683126924509184=47771089263881250) :
    ¬Row314CheapOneSplice.Splice h := by
  rintro ⟨t,eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq

private theorem notInterior {h : ℕ} (p : h%328683126924509184=47771089263881250) :
    ¬Row314JointInterior.Interior h := by
  intro cell
  rcases cell with a|b|c
  · unfold Row314JointInterior.Part0 at a
    rcases a with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> exact no_mod p (by decide +kernel) eq
  · unfold Row314JointInterior.Part1 at b
    rcases b with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> exact no_mod p (by decide +kernel) eq
  · unfold Row314JointInterior.Part2 at c
    exact no_mod p (by decide +kernel) c

private theorem named_off {h : ℕ} (p : h%328683126924509184=47771089263881250) :
    h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧ ¬Checked h := by
  refine ⟨by omega,?_,?_⟩
  · rintro ⟨t,eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq
  rintro (c|s|i|⟨v,rr,_⟩)
  · exact notCheap p c
  · exact notSplice p s
  · exact notInterior p i
  omega


theorem receipt (z : ℕ) :
    ∃ h, caller z=82+288*h ∧ h%2=0 ∧ h%32768=27682 ∧ h%32768≠20871 ∧
      ¬Row314CompSixCuts.Six h ∧ ¬Checked h := by
  obtain ⟨h,form,phase⟩ := phase_at z
  have off := named_off phase
  exact ⟨h,form,by omega,by omega,off.1,off.2.1,off.2.2⟩

private theorem caller_weight_ge (z L : ℕ) : 2^30*caller z≤weight L (caller z) := by
  obtain ⟨h,shape,phase⟩ := phase_at z
  have row : caller z%288=82 := by rw [shape];omega
  have even : caller z%576=82 := by omega
  have notFive : caller z%2304≠2098 := by omega
  have notSix : caller z%4608≠946 := by omega
  have Live := live z
  rw [show weight L (caller z)=Row314MiddleRaise.price Row314MiddleFootprints.Allowed (caller z)*caller z from
    ThreeRow314Price.at_open314 Live row]
  exact Nat.mul_le_mul_right _ (price_ge even notFive notSix)

theorem weights (z L : ℕ) : weight L (helper z)=helper z ∧ 2^30*caller z≤weight L (caller z) :=
  ⟨helper_weight z L,caller_weight_ge z L⟩

theorem affordable (z L : ℕ) : weight L (helper z)<weight L (caller z) := by
  rw [helper_weight]
  have chart : (2:ℕ)^30*caller z=2^30*c0+(2^30*cStep)*z := by
    unfold caller
    rw [mul_add,←mul_assoc (2^30) cStep z]
  have lt : helper z<2^30*caller z := by
    rw [chart]
    unfold helper
    exact Nat.add_lt_add_of_lt_of_le (by decide +kernel : a0<2^30*c0)
      (Nat.mul_le_mul_right z (by decide +kernel : aStep≤2^30*cStep))
  exact lt.trans_le (caller_weight_ge z L)

theorem paid (z L : ℕ) :
    ∃ h, caller z=82+288*h ∧ ((h%2=0 ∧ h%32768=27682 ∧ h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧ ¬Checked h) ∧ Row314CommonRank.Paid (weight L) h) := by
  obtain ⟨h,form,active⟩ := receipt z
  have unit : helper z%9=1 := chart_mod a0 aStep z _ _ (by decide +kernel) (by decide +kernel)
  have pos : 0<helper z := (by decide +kernel : 0<a0).trans_le (Nat.le_add_right a0 _)
  refine ⟨h,form,?_⟩
  refine And.intro active ?_
  refine Or.inr (Or.inr (Or.inl ⟨helper z,pos,unit,?_,⟨38,43,?_⟩,⟨86,91,?_⟩⟩))
  · change _<weight L (82+288*h)
    rw [←form]
    exact affordable z L
  · change shortcutStep^[38] (82+288*h)=_
    rw [←form]
    exact lower z
  change shortcutStep^[86] (9*(82+288*h)-1)=_
  rw [←form]
  exact upper z

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (z L : ℕ) (below : TriplingAgreementBelowWith (weight L) P (caller z)) :
    Q P (caller z) := by
  obtain ⟨h,form,active⟩ := paid z L
  have receipt := active.2
  rw [form] at below ⊢
  exact Row314CommonRank.pay inv receipt below


end R48108923602


namespace R259571246119
private def c0 : ℕ := (11*2^86*259571246119-2003231594)/243
private def cStep : ℕ := 11*2^86*3^19
private def a0 : ℕ := (11*2^91*259571246119-64108577674)/243
private def aStep : ℕ := 11*2^91*3^19

def caller (z : ℕ) := c0+cStep*z
def helper (z : ℕ) := a0+aStep*z

theorem coordinates (z : ℕ) :
    caller z=(11*2^86*(259571246119+282429536481*z)-2003231594)/243 ∧
      helper z=(11*2^91*(259571246119+282429536481*z)-64108577674)/243 := by
  have cAdd : (11:ℕ)*2^86*(259571246119+282429536481*z) =
      11*2^86*259571246119+243*(cStep*z) := by
    rw [mul_add]
    have step : (11:ℕ)*2^86*282429536481=243*cStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have aAdd : (11:ℕ)*2^91*(259571246119+282429536481*z) =
      11*2^91*259571246119+243*(aStep*z) := by
    rw [mul_add]
    have step : (11:ℕ)*2^91*282429536481=243*aStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have cp : 2003231594≤11*(2:ℕ)^86*259571246119 := by decide +kernel
  have ap : 64108577674≤11*(2:ℕ)^91*259571246119 := by decide +kernel
  constructor
  · unfold caller c0
    rw [cAdd, shifted_div _ _ _ _ cp (by decide : 0<243)]
  unfold helper a0
  rw [aAdd, shifted_div _ _ _ _ ap (by decide : 0<243)]

theorem lower (z : ℕ) :
    shortcutStep^[38] (caller z)=shortcutStep^[43] (helper z) := by
  unfold caller helper
  rw [along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[38] c0=shortcutStep^[43] a0 by decide +kernel,
      show shortcutSlope 38 c0*(cStep/2^38)=shortcutSlope 43 a0*(aStep/2^43) by decide +kernel]

theorem upper (z : ℕ) :
    shortcutStep^[86] (9*caller z-1)=shortcutStep^[91] (9*helper z-1) := by
  unfold caller helper
  rw [upper_chart c0 cStep z (by decide +kernel),upper_chart a0 aStep z (by decide +kernel),
      along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[86] (9*c0-1)=shortcutStep^[91] (9*a0-1) by decide +kernel,
      show shortcutSlope 86 (9*c0-1)*((9*cStep)/2^86)=
        shortcutSlope 91 (9*a0-1)*((9*aStep)/2^91) by decide +kernel]

private theorem helper_weight (z L : ℕ) : weight L (helper z)=helper z := by
  have residue : helper z%1190155742208=560751906610 :=
    chart_mod a0 aStep z _ _ (by decide +kernel) (by decide +kernel)
  let w := helper z/1190155742208
  let t := 6760608+14348907*w
  have raw := Nat.mod_add_div (helper z) 1190155742208
  rw [residue] at raw
  change 560751906610+1190155742208*w=helper z at raw
  have eq : helper z=Row314Floor127PromotionAudit.caller t := by
    rw [←raw,Row314Floor127PromotionAudit.caller_chart]
    unfold t
    omega
  have foot : Row314FootRank.Foot (Row314Floor127PromotionAudit.buyer t) := by
    refine ⟨Row314FootRank.b2187_674, .of2187_674, Row314FootRank.b2187_674[6]'(by decide),List.getElem_mem _,?_⟩
    have hdiv : 2115832430592 % (Row314FootRank.b2187_674[6]'(by decide)).form.slope = 0 := by decide +kernel
    have hres : 996892278418 % (Row314FootRank.b2187_674[6]'(by decide)).form.slope =
        (Row314FootRank.b2187_674[6]'(by decide)).form.constant %
        (Row314FootRank.b2187_674[6]'(by decide)).form.slope := by decide +kernel
    rw [Row314Floor127PromotionAudit.buyer_chart]
    unfold t
    rw [show 65170+147456*(6760608+14348907*w)=996892278418+2115832430592*w by ring,
      Nat.add_mod, Nat.mul_mod 2115832430592 w _, hdiv, zero_mul, Nat.zero_mod, add_zero,
      Nat.mod_mod, hres]
  rw [eq]
  exact Row314Floor127PromotionAudit.old_weight foot L

private theorem phase_at (z : ℕ) : ∃ h, caller z=82+288*h ∧ h%328683126924509184=269943494013578274 := by
  have residue : caller z % 94660740554258644992=77743726275910542994 :=
    chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)
  let w := caller z/94660740554258644992
  have raw := Nat.mod_add_div (caller z) 94660740554258644992
  rw [residue] at raw
  change 77743726275910542994+94660740554258644992*w=caller z at raw
  exact ⟨269943494013578274+328683126924509184*w,by omega,by omega⟩

theorem phase_h (z : ℕ) : ∃ h, caller z=82+288*h ∧ h%2=0 ∧ h%32768=27682 := by
  obtain ⟨h,form,phase⟩ := phase_at z
  exact ⟨h,form,by omega,by omega⟩

private theorem live (z : ℕ) : Live (caller z) := by
  obtain ⟨h,form,phase⟩ := phase_at z
  have row : caller z%288=82 := by rw [form];omega
  have index : caller z/288=h := by rw [form];omega
  have off : caller z%4194304=1681042 :=
    chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)
  have even : h%2=0 := by omega
  have own : ¬ (2^6 : ℕ) ∣ 46+162*h := by
    clear * - even
    rintro ⟨k,eq⟩
    omega
  have comp : ¬ (2^7 : ℕ) ∣ 56+216*h := by
    clear * - even
    rintro ⟨k,eq⟩
    omega
  apply ThreeRow224Price.live_of_cheap ?_ (.inr row)
  exact Or.inr (Or.inr ⟨row,index.symm ▸ own,index.symm ▸ comp,off_seed off⟩)

theorem live_caller (z : ℕ) : Live (caller z) := live z

private theorem no_mod {h b a : ℕ} (phase : h%328683126924509184=269943494013578274)
    (off : a % Nat.gcd 328683126924509184 b ≠ 269943494013578274 % Nat.gcd 328683126924509184 b)
    (hit : h%b=a) : False := by
  let g := Nat.gcd 328683126924509184 b
  have left : h%g=269943494013578274%g := by
    rw [←phase, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)]
  have right : h%g=a%g := by
    rw [←hit, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right ..)]
  exact off (right.symm.trans left)

private theorem no_ray {h b a t : ℕ} (phase : h%328683126924509184=269943494013578274)
    (off : a % Nat.gcd 328683126924509184 b ≠ 269943494013578274 % Nat.gcd 328683126924509184 b)
    (hit : h=a+b*t) : False := by
  let g := Nat.gcd 328683126924509184 b
  have left : h%g=269943494013578274%g := by
    rw [←phase, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)]
  have zero : b%g=0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right ..)
  have right : h%g=a%g := by
    rw [hit, Nat.add_mod, Nat.mul_mod b t g, zero, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod]
  exact off (right.symm.trans left)

private theorem notCheap {h : ℕ} (p : h%328683126924509184=269943494013578274) :
    ¬Row314CheapOne.Cheap h := by
  rintro ⟨t,eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq

private theorem notSplice {h : ℕ} (p : h%328683126924509184=269943494013578274) :
    ¬Row314CheapOneSplice.Splice h := by
  rintro ⟨t,eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq

private theorem notInterior {h : ℕ} (p : h%328683126924509184=269943494013578274) :
    ¬Row314JointInterior.Interior h := by
  intro cell
  rcases cell with a|b|c
  · unfold Row314JointInterior.Part0 at a
    rcases a with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> exact no_mod p (by decide +kernel) eq
  · unfold Row314JointInterior.Part1 at b
    rcases b with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> exact no_mod p (by decide +kernel) eq
  · unfold Row314JointInterior.Part2 at c
    exact no_mod p (by decide +kernel) c

private theorem named_off {h : ℕ} (p : h%328683126924509184=269943494013578274) :
    h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧ ¬Checked h := by
  refine ⟨by omega,?_,?_⟩
  · rintro ⟨t,eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq
  rintro (c|s|i|⟨v,rr,_⟩)
  · exact notCheap p c
  · exact notSplice p s
  · exact notInterior p i
  omega


theorem receipt (z : ℕ) :
    ∃ h, caller z=82+288*h ∧ h%2=0 ∧ h%32768=27682 ∧ h%32768≠20871 ∧
      ¬Row314CompSixCuts.Six h ∧ ¬Checked h := by
  obtain ⟨h,form,phase⟩ := phase_at z
  have off := named_off phase
  exact ⟨h,form,by omega,by omega,off.1,off.2.1,off.2.2⟩

private theorem caller_weight_ge (z L : ℕ) : 2^30*caller z≤weight L (caller z) := by
  obtain ⟨h,shape,phase⟩ := phase_at z
  have row : caller z%288=82 := by rw [shape];omega
  have even : caller z%576=82 := by omega
  have notFive : caller z%2304≠2098 := by omega
  have notSix : caller z%4608≠946 := by omega
  have Live := live z
  rw [show weight L (caller z)=Row314MiddleRaise.price Row314MiddleFootprints.Allowed (caller z)*caller z from
    ThreeRow314Price.at_open314 Live row]
  exact Nat.mul_le_mul_right _ (price_ge even notFive notSix)

theorem weights (z L : ℕ) : weight L (helper z)=helper z ∧ 2^30*caller z≤weight L (caller z) :=
  ⟨helper_weight z L,caller_weight_ge z L⟩

theorem affordable (z L : ℕ) : weight L (helper z)<weight L (caller z) := by
  rw [helper_weight]
  have chart : (2:ℕ)^30*caller z=2^30*c0+(2^30*cStep)*z := by
    unfold caller
    rw [mul_add,←mul_assoc (2^30) cStep z]
  have lt : helper z<2^30*caller z := by
    rw [chart]
    unfold helper
    exact Nat.add_lt_add_of_lt_of_le (by decide +kernel : a0<2^30*c0)
      (Nat.mul_le_mul_right z (by decide +kernel : aStep≤2^30*cStep))
  exact lt.trans_le (caller_weight_ge z L)

theorem paid (z L : ℕ) :
    ∃ h, caller z=82+288*h ∧ ((h%2=0 ∧ h%32768=27682 ∧ h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧ ¬Checked h) ∧ Row314CommonRank.Paid (weight L) h) := by
  obtain ⟨h,form,active⟩ := receipt z
  have unit : helper z%9=1 := chart_mod a0 aStep z _ _ (by decide +kernel) (by decide +kernel)
  have pos : 0<helper z := (by decide +kernel : 0<a0).trans_le (Nat.le_add_right a0 _)
  refine ⟨h,form,?_⟩
  refine And.intro active ?_
  refine Or.inr (Or.inr (Or.inl ⟨helper z,pos,unit,?_,⟨38,43,?_⟩,⟨86,91,?_⟩⟩))
  · change _<weight L (82+288*h)
    rw [←form]
    exact affordable z L
  · change shortcutStep^[38] (82+288*h)=_
    rw [←form]
    exact lower z
  change shortcutStep^[86] (9*(82+288*h)-1)=_
  rw [←form]
  exact upper z

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (z L : ℕ) (below : TriplingAgreementBelowWith (weight L) P (caller z)) :
    Q P (caller z) := by
  obtain ⟨h,form,active⟩ := paid z L
  have receipt := active.2
  rw [form] at below ⊢
  exact Row314CommonRank.pay inv receipt below


end R259571246119


namespace R108571182685
private def c0 : ℕ := (11*2^86*108571182685-2003231594)/243
private def cStep : ℕ := 11*2^86*3^19
private def a0 : ℕ := (11*2^91*108571182685-64108577674)/243
private def aStep : ℕ := 11*2^91*3^19

def caller (z : ℕ) := c0+cStep*z
def helper (z : ℕ) := a0+aStep*z

theorem coordinates (z : ℕ) :
    caller z=(11*2^86*(108571182685+282429536481*z)-2003231594)/243 ∧
      helper z=(11*2^91*(108571182685+282429536481*z)-64108577674)/243 := by
  have cAdd : (11:ℕ)*2^86*(108571182685+282429536481*z) =
      11*2^86*108571182685+243*(cStep*z) := by
    rw [mul_add]
    have step : (11:ℕ)*2^86*282429536481=243*cStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have aAdd : (11:ℕ)*2^91*(108571182685+282429536481*z) =
      11*2^91*108571182685+243*(aStep*z) := by
    rw [mul_add]
    have step : (11:ℕ)*2^91*282429536481=243*aStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have cp : 2003231594≤11*(2:ℕ)^86*108571182685 := by decide +kernel
  have ap : 64108577674≤11*(2:ℕ)^91*108571182685 := by decide +kernel
  constructor
  · unfold caller c0
    rw [cAdd, shifted_div _ _ _ _ cp (by decide : 0<243)]
  unfold helper a0
  rw [aAdd, shifted_div _ _ _ _ ap (by decide : 0<243)]

theorem lower (z : ℕ) :
    shortcutStep^[38] (caller z)=shortcutStep^[43] (helper z) := by
  unfold caller helper
  rw [along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[38] c0=shortcutStep^[43] a0 by decide +kernel,
      show shortcutSlope 38 c0*(cStep/2^38)=shortcutSlope 43 a0*(aStep/2^43) by decide +kernel]

theorem upper (z : ℕ) :
    shortcutStep^[86] (9*caller z-1)=shortcutStep^[91] (9*helper z-1) := by
  unfold caller helper
  rw [upper_chart c0 cStep z (by decide +kernel),upper_chart a0 aStep z (by decide +kernel),
      along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[86] (9*c0-1)=shortcutStep^[91] (9*a0-1) by decide +kernel,
      show shortcutSlope 86 (9*c0-1)*((9*cStep)/2^86)=
        shortcutSlope 91 (9*a0-1)*((9*aStep)/2^91) by decide +kernel]

private theorem helper_weight (z L : ℕ) : weight L (helper z)=helper z := by
  have residue : helper z%1190155742208=338618999602 :=
    chart_mod a0 aStep z _ _ (by decide +kernel) (by decide +kernel)
  let w := helper z/1190155742208
  let t := 4082501+14348907*w
  have raw := Nat.mod_add_div (helper z) 1190155742208
  rw [residue] at raw
  change 338618999602+1190155742208*w=helper z at raw
  have eq : helper z=Row314Floor127PromotionAudit.caller t := by
    rw [←raw,Row314Floor127PromotionAudit.caller_chart]
    unfold t
    omega
  have foot : Row314FootRank.Foot (Row314Floor127PromotionAudit.buyer t) := by
    refine ⟨Row314FootRank.b243_203, .of243_203, Row314FootRank.b243_203[4]'(by decide),List.getElem_mem _,?_⟩
    have hdiv : 2115832430592 % (Row314FootRank.b243_203[4]'(by decide)).form.slope = 0 := by decide +kernel
    have hres : 601989332626 % (Row314FootRank.b243_203[4]'(by decide)).form.slope =
        (Row314FootRank.b243_203[4]'(by decide)).form.constant %
        (Row314FootRank.b243_203[4]'(by decide)).form.slope := by decide +kernel
    rw [Row314Floor127PromotionAudit.buyer_chart]
    unfold t
    rw [show 65170+147456*(4082501+14348907*w)=601989332626+2115832430592*w by ring,
      Nat.add_mod, Nat.mul_mod 2115832430592 w _, hdiv, zero_mul, Nat.zero_mod, add_zero,
      Nat.mod_mod, hres]
  rw [eq]
  exact Row314Floor127PromotionAudit.old_weight foot L

private theorem phase_at (z : ℕ) : ∃ h, caller z=82+288*h ∧ h%328683126924509184=209558040538213410 := by
  have residue : caller z % 94660740554258644992=60352715675005462162 :=
    chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)
  let w := caller z/94660740554258644992
  have raw := Nat.mod_add_div (caller z) 94660740554258644992
  rw [residue] at raw
  change 60352715675005462162+94660740554258644992*w=caller z at raw
  exact ⟨209558040538213410+328683126924509184*w,by omega,by omega⟩

theorem phase_h (z : ℕ) : ∃ h, caller z=82+288*h ∧ h%2=0 ∧ h%32768=27682 := by
  obtain ⟨h,form,phase⟩ := phase_at z
  exact ⟨h,form,by omega,by omega⟩

private theorem live (z : ℕ) : Live (caller z) := by
  obtain ⟨h,form,phase⟩ := phase_at z
  have row : caller z%288=82 := by rw [form];omega
  have index : caller z/288=h := by rw [form];omega
  have off : caller z%4194304=1681042 :=
    chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)
  have even : h%2=0 := by omega
  have own : ¬ (2^6 : ℕ) ∣ 46+162*h := by
    clear * - even
    rintro ⟨k,eq⟩
    omega
  have comp : ¬ (2^7 : ℕ) ∣ 56+216*h := by
    clear * - even
    rintro ⟨k,eq⟩
    omega
  apply ThreeRow224Price.live_of_cheap ?_ (.inr row)
  exact Or.inr (Or.inr ⟨row,index.symm ▸ own,index.symm ▸ comp,off_seed off⟩)

theorem live_caller (z : ℕ) : Live (caller z) := live z

private theorem no_mod {h b a : ℕ} (phase : h%328683126924509184=209558040538213410)
    (off : a % Nat.gcd 328683126924509184 b ≠ 209558040538213410 % Nat.gcd 328683126924509184 b)
    (hit : h%b=a) : False := by
  let g := Nat.gcd 328683126924509184 b
  have left : h%g=209558040538213410%g := by
    rw [←phase, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)]
  have right : h%g=a%g := by
    rw [←hit, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right ..)]
  exact off (right.symm.trans left)

private theorem no_ray {h b a t : ℕ} (phase : h%328683126924509184=209558040538213410)
    (off : a % Nat.gcd 328683126924509184 b ≠ 209558040538213410 % Nat.gcd 328683126924509184 b)
    (hit : h=a+b*t) : False := by
  let g := Nat.gcd 328683126924509184 b
  have left : h%g=209558040538213410%g := by
    rw [←phase, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)]
  have zero : b%g=0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right ..)
  have right : h%g=a%g := by
    rw [hit, Nat.add_mod, Nat.mul_mod b t g, zero, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod]
  exact off (right.symm.trans left)

private theorem notCheap {h : ℕ} (p : h%328683126924509184=209558040538213410) :
    ¬Row314CheapOne.Cheap h := by
  rintro ⟨t,eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq

private theorem notSplice {h : ℕ} (p : h%328683126924509184=209558040538213410) :
    ¬Row314CheapOneSplice.Splice h := by
  rintro ⟨t,eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq

private theorem notInterior {h : ℕ} (p : h%328683126924509184=209558040538213410) :
    ¬Row314JointInterior.Interior h := by
  intro cell
  rcases cell with a|b|c
  · unfold Row314JointInterior.Part0 at a
    rcases a with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> exact no_mod p (by decide +kernel) eq
  · unfold Row314JointInterior.Part1 at b
    rcases b with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> exact no_mod p (by decide +kernel) eq
  · unfold Row314JointInterior.Part2 at c
    exact no_mod p (by decide +kernel) c

private theorem named_off {h : ℕ} (p : h%328683126924509184=209558040538213410) :
    h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧ ¬Checked h := by
  refine ⟨by omega,?_,?_⟩
  · rintro ⟨t,eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq
  rintro (c|s|i|⟨v,rr,_⟩)
  · exact notCheap p c
  · exact notSplice p s
  · exact notInterior p i
  omega


theorem receipt (z : ℕ) :
    ∃ h, caller z=82+288*h ∧ h%2=0 ∧ h%32768=27682 ∧ h%32768≠20871 ∧
      ¬Row314CompSixCuts.Six h ∧ ¬Checked h := by
  obtain ⟨h,form,phase⟩ := phase_at z
  have off := named_off phase
  exact ⟨h,form,by omega,by omega,off.1,off.2.1,off.2.2⟩

private theorem caller_weight_ge (z L : ℕ) : 2^30*caller z≤weight L (caller z) := by
  obtain ⟨h,shape,phase⟩ := phase_at z
  have row : caller z%288=82 := by rw [shape];omega
  have even : caller z%576=82 := by omega
  have notFive : caller z%2304≠2098 := by omega
  have notSix : caller z%4608≠946 := by omega
  have Live := live z
  rw [show weight L (caller z)=Row314MiddleRaise.price Row314MiddleFootprints.Allowed (caller z)*caller z from
    ThreeRow314Price.at_open314 Live row]
  exact Nat.mul_le_mul_right _ (price_ge even notFive notSix)

theorem weights (z L : ℕ) : weight L (helper z)=helper z ∧ 2^30*caller z≤weight L (caller z) :=
  ⟨helper_weight z L,caller_weight_ge z L⟩

theorem affordable (z L : ℕ) : weight L (helper z)<weight L (caller z) := by
  rw [helper_weight]
  have chart : (2:ℕ)^30*caller z=2^30*c0+(2^30*cStep)*z := by
    unfold caller
    rw [mul_add,←mul_assoc (2^30) cStep z]
  have lt : helper z<2^30*caller z := by
    rw [chart]
    unfold helper
    exact Nat.add_lt_add_of_lt_of_le (by decide +kernel : a0<2^30*c0)
      (Nat.mul_le_mul_right z (by decide +kernel : aStep≤2^30*cStep))
  exact lt.trans_le (caller_weight_ge z L)

theorem paid (z L : ℕ) :
    ∃ h, caller z=82+288*h ∧ ((h%2=0 ∧ h%32768=27682 ∧ h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧ ¬Checked h) ∧ Row314CommonRank.Paid (weight L) h) := by
  obtain ⟨h,form,active⟩ := receipt z
  have unit : helper z%9=1 := chart_mod a0 aStep z _ _ (by decide +kernel) (by decide +kernel)
  have pos : 0<helper z := (by decide +kernel : 0<a0).trans_le (Nat.le_add_right a0 _)
  refine ⟨h,form,?_⟩
  refine And.intro active ?_
  refine Or.inr (Or.inr (Or.inl ⟨helper z,pos,unit,?_,⟨38,43,?_⟩,⟨86,91,?_⟩⟩))
  · change _<weight L (82+288*h)
    rw [←form]
    exact affordable z L
  · change shortcutStep^[38] (82+288*h)=_
    rw [←form]
    exact lower z
  change shortcutStep^[86] (9*(82+288*h)-1)=_
  rw [←form]
  exact upper z

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (z L : ℕ) (below : TriplingAgreementBelowWith (weight L) P (caller z)) :
    Q P (caller z) := by
  obtain ⟨h,form,active⟩ := paid z L
  have receipt := active.2
  rw [form] at below ⊢
  exact Row314CommonRank.pay inv receipt below


end R108571182685


namespace R1481237522710
private def c0 : ℕ := (11*2^86*1481237522710-2003231594)/243
private def cStep : ℕ := 11*2^86*3^21
private def a0 : ℕ := (11*2^91*1481237522710-64108577674)/243
private def aStep : ℕ := 11*2^91*3^21

def caller (z : ℕ) := c0+cStep*z
def helper (z : ℕ) := a0+aStep*z

theorem coordinates (z : ℕ) :
    caller z=(11*2^86*(1481237522710+2541865828329*z)-2003231594)/243 ∧
      helper z=(11*2^91*(1481237522710+2541865828329*z)-64108577674)/243 := by
  have cAdd : (11:ℕ)*2^86*(1481237522710+2541865828329*z) =
      11*2^86*1481237522710+243*(cStep*z) := by
    rw [mul_add]
    have step : (11:ℕ)*2^86*2541865828329=243*cStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have aAdd : (11:ℕ)*2^91*(1481237522710+2541865828329*z) =
      11*2^91*1481237522710+243*(aStep*z) := by
    rw [mul_add]
    have step : (11:ℕ)*2^91*2541865828329=243*aStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have cp : 2003231594≤11*(2:ℕ)^86*1481237522710 := by decide +kernel
  have ap : 64108577674≤11*(2:ℕ)^91*1481237522710 := by decide +kernel
  constructor
  · unfold caller c0
    rw [cAdd, shifted_div _ _ _ _ cp (by decide : 0<243)]
  unfold helper a0
  rw [aAdd, shifted_div _ _ _ _ ap (by decide : 0<243)]

theorem lower (z : ℕ) :
    shortcutStep^[38] (caller z)=shortcutStep^[43] (helper z) := by
  unfold caller helper
  rw [along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[38] c0=shortcutStep^[43] a0 by decide +kernel,
      show shortcutSlope 38 c0*(cStep/2^38)=shortcutSlope 43 a0*(aStep/2^43) by decide +kernel]

theorem upper (z : ℕ) :
    shortcutStep^[86] (9*caller z-1)=shortcutStep^[91] (9*helper z-1) := by
  unfold caller helper
  rw [upper_chart c0 cStep z (by decide +kernel),upper_chart a0 aStep z (by decide +kernel),
      along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[86] (9*c0-1)=shortcutStep^[91] (9*a0-1) by decide +kernel,
      show shortcutSlope 86 (9*c0-1)*((9*cStep)/2^86)=
        shortcutSlope 91 (9*a0-1)*((9*aStep)/2^91) by decide +kernel]

private theorem helper_weight (z L : ℕ) : weight L (helper z)=helper z := by
  have residue : helper z%10711401679872=7306363146034 :=
    chart_mod a0 aStep z _ _ (by decide +kernel) (by decide +kernel)
  let w := helper z/10711401679872
  let t := 88087904+129140163*w
  have raw := Nat.mod_add_div (helper z) 10711401679872
  rw [residue] at raw
  change 7306363146034+10711401679872*w=helper z at raw
  have eq : helper z=Row314Floor127PromotionAudit.caller t := by
    rw [←raw,Row314Floor127PromotionAudit.caller_chart]
    unfold t
    omega
  have foot : Row314FootRank.Foot (Row314Floor127PromotionAudit.buyer t) := by
    refine ⟨Row314FootRank.b19683_12894, .of19683_12894, Row314FootRank.b19683_12894[7]'(by decide),List.getElem_mem _,?_⟩
    have hdiv : 19042491875328 % (Row314FootRank.b19683_12894[7]'(by decide)).form.slope = 0 := by decide +kernel
    have hres : 12989090037394 % (Row314FootRank.b19683_12894[7]'(by decide)).form.slope =
        (Row314FootRank.b19683_12894[7]'(by decide)).form.constant %
        (Row314FootRank.b19683_12894[7]'(by decide)).form.slope := by decide +kernel
    rw [Row314Floor127PromotionAudit.buyer_chart]
    unfold t
    rw [show 65170+147456*(88087904+129140163*w)=12989090037394+19042491875328*w by ring,
      Nat.add_mod, Nat.mul_mod 19042491875328 w _, hdiv, zero_mul, Nat.zero_mod, add_zero,
      Nat.mod_mod, hres]
  rw [eq]
  exact Row314Floor127PromotionAudit.old_weight foot L

private theorem phase_at (z : ℕ) : ∃ h, caller z=82+288*h ∧ h%328683126924509184=198123050889866274 := by
  have residue : caller z % 94660740554258644992=57059438656281486994 :=
    chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)
  let w := caller z/94660740554258644992
  have raw := Nat.mod_add_div (caller z) 94660740554258644992
  rw [residue] at raw
  change 57059438656281486994+94660740554258644992*w=caller z at raw
  exact ⟨198123050889866274+328683126924509184*w,by omega,by omega⟩

theorem phase_h (z : ℕ) : ∃ h, caller z=82+288*h ∧ h%2=0 ∧ h%32768=27682 := by
  obtain ⟨h,form,phase⟩ := phase_at z
  exact ⟨h,form,by omega,by omega⟩

private theorem live (z : ℕ) : Live (caller z) := by
  obtain ⟨h,form,phase⟩ := phase_at z
  have row : caller z%288=82 := by rw [form];omega
  have index : caller z/288=h := by rw [form];omega
  have off : caller z%4194304=1681042 :=
    chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)
  have even : h%2=0 := by omega
  have own : ¬ (2^6 : ℕ) ∣ 46+162*h := by
    clear * - even
    rintro ⟨k,eq⟩
    omega
  have comp : ¬ (2^7 : ℕ) ∣ 56+216*h := by
    clear * - even
    rintro ⟨k,eq⟩
    omega
  apply ThreeRow224Price.live_of_cheap ?_ (.inr row)
  exact Or.inr (Or.inr ⟨row,index.symm ▸ own,index.symm ▸ comp,off_seed off⟩)

theorem live_caller (z : ℕ) : Live (caller z) := live z

private theorem no_mod {h b a : ℕ} (phase : h%328683126924509184=198123050889866274)
    (off : a % Nat.gcd 328683126924509184 b ≠ 198123050889866274 % Nat.gcd 328683126924509184 b)
    (hit : h%b=a) : False := by
  let g := Nat.gcd 328683126924509184 b
  have left : h%g=198123050889866274%g := by
    rw [←phase, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)]
  have right : h%g=a%g := by
    rw [←hit, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right ..)]
  exact off (right.symm.trans left)

private theorem no_ray {h b a t : ℕ} (phase : h%328683126924509184=198123050889866274)
    (off : a % Nat.gcd 328683126924509184 b ≠ 198123050889866274 % Nat.gcd 328683126924509184 b)
    (hit : h=a+b*t) : False := by
  let g := Nat.gcd 328683126924509184 b
  have left : h%g=198123050889866274%g := by
    rw [←phase, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)]
  have zero : b%g=0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right ..)
  have right : h%g=a%g := by
    rw [hit, Nat.add_mod, Nat.mul_mod b t g, zero, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod]
  exact off (right.symm.trans left)

private theorem notCheap {h : ℕ} (p : h%328683126924509184=198123050889866274) :
    ¬Row314CheapOne.Cheap h := by
  rintro ⟨t,eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq

private theorem notSplice {h : ℕ} (p : h%328683126924509184=198123050889866274) :
    ¬Row314CheapOneSplice.Splice h := by
  rintro ⟨t,eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq

private theorem notInterior {h : ℕ} (p : h%328683126924509184=198123050889866274) :
    ¬Row314JointInterior.Interior h := by
  intro cell
  rcases cell with a|b|c
  · unfold Row314JointInterior.Part0 at a
    rcases a with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> exact no_mod p (by decide +kernel) eq
  · unfold Row314JointInterior.Part1 at b
    rcases b with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> exact no_mod p (by decide +kernel) eq
  · unfold Row314JointInterior.Part2 at c
    exact no_mod p (by decide +kernel) c

private theorem named_off {h : ℕ} (p : h%328683126924509184=198123050889866274) :
    h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧ ¬Checked h := by
  refine ⟨by omega,?_,?_⟩
  · rintro ⟨t,eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq
  rintro (c|s|i|⟨v,rr,_⟩)
  · exact notCheap p c
  · exact notSplice p s
  · exact notInterior p i
  omega


theorem receipt (z : ℕ) :
    ∃ h, caller z=82+288*h ∧ h%2=0 ∧ h%32768=27682 ∧ h%32768≠20871 ∧
      ¬Row314CompSixCuts.Six h ∧ ¬Checked h := by
  obtain ⟨h,form,phase⟩ := phase_at z
  have off := named_off phase
  exact ⟨h,form,by omega,by omega,off.1,off.2.1,off.2.2⟩

private theorem caller_weight_ge (z L : ℕ) : 2^30*caller z≤weight L (caller z) := by
  obtain ⟨h,shape,phase⟩ := phase_at z
  have row : caller z%288=82 := by rw [shape];omega
  have even : caller z%576=82 := by omega
  have notFive : caller z%2304≠2098 := by omega
  have notSix : caller z%4608≠946 := by omega
  have Live := live z
  rw [show weight L (caller z)=Row314MiddleRaise.price Row314MiddleFootprints.Allowed (caller z)*caller z from
    ThreeRow314Price.at_open314 Live row]
  exact Nat.mul_le_mul_right _ (price_ge even notFive notSix)

theorem weights (z L : ℕ) : weight L (helper z)=helper z ∧ 2^30*caller z≤weight L (caller z) :=
  ⟨helper_weight z L,caller_weight_ge z L⟩

theorem affordable (z L : ℕ) : weight L (helper z)<weight L (caller z) := by
  rw [helper_weight]
  have chart : (2:ℕ)^30*caller z=2^30*c0+(2^30*cStep)*z := by
    unfold caller
    rw [mul_add,←mul_assoc (2^30) cStep z]
  have lt : helper z<2^30*caller z := by
    rw [chart]
    unfold helper
    exact Nat.add_lt_add_of_lt_of_le (by decide +kernel : a0<2^30*c0)
      (Nat.mul_le_mul_right z (by decide +kernel : aStep≤2^30*cStep))
  exact lt.trans_le (caller_weight_ge z L)

theorem paid (z L : ℕ) :
    ∃ h, caller z=82+288*h ∧ ((h%2=0 ∧ h%32768=27682 ∧ h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧ ¬Checked h) ∧ Row314CommonRank.Paid (weight L) h) := by
  obtain ⟨h,form,active⟩ := receipt z
  have unit : helper z%9=1 := chart_mod a0 aStep z _ _ (by decide +kernel) (by decide +kernel)
  have pos : 0<helper z := (by decide +kernel : 0<a0).trans_le (Nat.le_add_right a0 _)
  refine ⟨h,form,?_⟩
  refine And.intro active ?_
  refine Or.inr (Or.inr (Or.inl ⟨helper z,pos,unit,?_,⟨38,43,?_⟩,⟨86,91,?_⟩⟩))
  · change _<weight L (82+288*h)
    rw [←form]
    exact affordable z L
  · change shortcutStep^[38] (82+288*h)=_
    rw [←form]
    exact lower z
  change shortcutStep^[86] (9*(82+288*h)-1)=_
  rw [←form]
  exact upper z

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (z L : ℕ) (below : TriplingAgreementBelowWith (weight L) P (caller z)) :
    Q P (caller z) := by
  obtain ⟨h,form,active⟩ := paid z L
  have receipt := active.2
  rw [form] at below ⊢
  exact Row314CommonRank.pay inv receipt below


end R1481237522710


end CollatzConjecture.Row314HeightOneCarryReceipts19b
