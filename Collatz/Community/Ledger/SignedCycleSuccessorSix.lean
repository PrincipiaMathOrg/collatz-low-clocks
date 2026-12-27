import Collatz.Community.Ledger.Row314ShieldFloorCuts
import Collatz.Community.Ledger.CofactoredEvenHelpers

namespace CollatzConjecture.SignedCycleSuccessorSix
open Function
open Row314FootRank (b729_649 b729_54 b59049_41366 b81_28 CompanionBook Foot)
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314FootOne (Ticket)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors Checked)
open Row314LocalizedFootprints (LowDonors)
open ThreeRow224Price (Live)
open Row314OwnOneFullGradeTable (grade)
open Row314MiddleFootprints (weight)
open Row314ShieldFloor (joint)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1300

private def c0 : ℕ := (2^54*906667606369-3125730718)/59049
private def cStep : ℕ := 2^54*3^16
private def a0 : ℕ := (2^61*906667606369-404559171578)/177147
private def aStep : ℕ := 2^61*3^15

def caller (z : ℕ) := c0+cStep*z
def helper (z : ℕ) := a0+aStep*z

private theorem chart_mod (x d z M r : ℕ) (initial : x%M=r) (stride : d%M=0) :
    (x+d*z)%M=r := by
  rw [Nat.add_mod, Nat.mul_mod d z M, stride, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod, initial]

private theorem shifted_div (x d y m : ℕ) (good : d ≤ x) (pm : 0 < m) :
    (x+m*y-d)/m=(x-d)/m+y := by
  rw [show x+m*y-d=x-d+m*y by omega,Nat.add_mul_div_left _ _ pm]

theorem coordinates (z : ℕ) :
    caller z=(2^54*(906667606369+2541865828329*z)-3125730718)/59049 ∧
      helper z=(2^61*(906667606369+2541865828329*z)-404559171578)/177147 := by
  have cAdd : (2:ℕ)^54*(906667606369+2541865828329*z) =
      2^54*906667606369+59049*(cStep*z) := by
    rw [mul_add]
    have step : (2:ℕ)^54*2541865828329=59049*cStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have aAdd : (2:ℕ)^61*(906667606369+2541865828329*z) =
      2^61*906667606369+177147*(aStep*z) := by
    rw [mul_add]
    have step : (2:ℕ)^61*2541865828329=177147*aStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have cp : 3125730718≤(2:ℕ)^54*906667606369 := by decide +kernel
  have ap : 404559171578≤(2:ℕ)^61*906667606369 := by decide +kernel
  constructor
  · unfold caller c0
    rw [cAdd, shifted_div _ _ _ _ cp (by decide : 0<59049)]
  unfold helper a0
  rw [aAdd, shifted_div _ _ _ _ ap (by decide : 0<177147)]

private theorem along (x a v j : ℕ) (dvd : 2^j∣a) :
    shortcutStep^[j] (x+a*v)=shortcutStep^[j] x+(shortcutSlope j x*(a/2^j))*v := by
  have form : a*v=2^j*((a/2^j)*v) := by rw [←mul_assoc,Nat.mul_div_cancel' dvd]
  rw [form,shortcutIterate_add_pow,mul_assoc]

private theorem upper_chart (a d z : ℕ) (pos : 0<a) :
    9*(a+d*z)-1=(9*a-1)+(9*d)*z := by
  rw [mul_add,←mul_assoc]
  omega

theorem lower (z : ℕ) :
    shortcutStep^[39] (caller z)=shortcutStep^[46] (helper z) := by
  unfold caller helper
  rw [along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[39] c0=shortcutStep^[46] a0 by decide +kernel,
      show shortcutSlope 39 c0*(cStep/2^39)=shortcutSlope 46 a0*(aStep/2^46) by decide +kernel]

theorem upper (z : ℕ) :
    shortcutStep^[54] (9*caller z-1)=shortcutStep^[61] (9*helper z-1) := by
  unfold caller helper
  rw [upper_chart c0 cStep z (by decide +kernel),upper_chart a0 aStep z (by decide +kernel),
      along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[54] (9*c0-1)=shortcutStep^[61] (9*a0-1) by decide +kernel,
      show shortcutSlope 54 (9*c0-1)*((9*cStep)/2^54)=
        shortcutSlope 61 (9*a0-1)*((9*aStep)/2^61) by decide +kernel]

/-- The original signed-cycle hub, with the same multiplier as both live coordinates. -/
private def w0 : ℕ := 243*2^25*906667606369-1430
private def wStep : ℕ := 243*2^25*2541865828329
def gate (z : ℕ) := w0+wStep*z

theorem gate_chart (z : ℕ) : gate z=243*2^25*(906667606369+2541865828329*z)-1430 := by
  unfold gate w0 wStep
  rw [mul_add,←mul_assoc]
  omega

theorem gate_lower (z : ℕ) : shortcutStep^[39] (caller z)=shortcutStep^[10] (gate z) := by
  unfold caller gate
  rw [along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
    show shortcutStep^[39] c0=shortcutStep^[10] w0 by decide +kernel,
    show shortcutSlope 39 c0*(cStep/2^39)=shortcutSlope 10 w0*(wStep/2^10) by decide +kernel]

theorem gate_upper (z : ℕ) :
    shortcutStep^[54] (9*caller z-1)=shortcutStep^[25] (9*gate z-1) := by
  unfold caller gate
  rw [upper_chart c0 cStep z (by decide +kernel),upper_chart w0 wStep z (by decide +kernel),
    along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
    show shortcutStep^[54] (9*c0-1)=shortcutStep^[25] (9*w0-1) by decide +kernel,
    show shortcutSlope 54 (9*c0-1)*((9*cStep)/2^54)=
      shortcutSlope 25 (9*w0-1)*((9*wStep)/2^25) by decide +kernel]

private theorem modular {b e p d r : ℕ}
    (base : Nat.powMod b e d=r) (step : Nat.powMod b p d=1) (t : ℕ) :
    b^(e+p*t)%d=r := by
  have e0 : b^e%d=r := by rw [←Nat.powMod_def,base]
  have e1 : b^p ≡ 1 [MOD d] := by
    change b^p%d=1%d
    rw [←Nat.powMod_def,step]
    rw [←step,Nat.powMod_def,Nat.mod_mod]
  have shift : b^(e+p*t) ≡ b^e [MOD d] := by
    rw [pow_add,pow_mul]
    simpa only [one_pow,Nat.mul_one] using (Nat.ModEq.refl (b^e)).mul (e1.pow t)
  exact (show b^(e+p*t)%d=b^e%d from shift).trans e0

/-- On the older ternary phase, the physical hub is precisely its sixth sibling. -/
theorem original_gate (t : ℕ) :
    ∃ z, gate z=243*2^(853+4374*(356041612+387420489*t)+6)-1430 := by
  let e := 1557326011722+1694577218886*t
  have phase : (2:ℕ)^e%2541865828329=906667606369 :=
    modular (by decide +kernel : Nat.powMod 2 1557326011722 2541865828329=906667606369)
      (by decide +kernel : Nat.powMod 2 1694577218886 2541865828329=1) t
  let z := (2:ℕ)^e/2541865828329
  have pure := Nat.mod_add_div ((2:ℕ)^e) 2541865828329
  rw [phase] at pure
  have q : 853+4374*(356041612+387420489*t)+6 = 25+e := by
    unfold e
    omega
  refine ⟨z,?_⟩
  rw [gate_chart,q,pow_add,show 906667606369+2541865828329*z=(2:ℕ)^e from pure,mul_assoc]

theorem off_old_guard (t : ℕ) :
    (356041612+387420489*t)%43046721=11667844 := by omega


private theorem shield_of_carry {n b j : ℕ} {f : Form} {gs : List Gate} {g : Gate}
    (book : CompanionBook gs)
    (registration : Row314CarrySix.Book f gs)
    (different : Row314RebookCompSix.seeds gs≠Row314RebookCompSix.seeds b81_28)
    (mem : g∈gs) (row : n%576=82) (atGate : n=value g.form j)
    (atSource : b=value f j) (cheap : CheapSix b) : Shield n := by
  have old : Row314RebookedFootprints.Shield n := by
    apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨row,gs,book,different,g,mem,?_⟩
    rw [atGate]
    unfold value
    exact Nat.add_mul_mod_self_left _ _ _
  exact .seed old (.inr ⟨b,cheap,⟨f,gs,registration,g,mem,j,atSource,atGate⟩⟩)

private def gateC : Gate := ⟨⟨11290258,5971968⟩,13,false⟩
private def gateB : Gate := ⟨⟨14031830674,13060694016⟩,13,false⟩
private def gateCheap : Gate := ⟨⟨129020338,47775744⟩,16,true⟩
private def ticketC : Ticket := ⟨⟨⟨124919218,42467328⟩,19,false⟩,0,1⟩

theorem caller_shield (z : ℕ) : Shield (caller z) := by
  have row : caller z%576=82 := chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have phase : caller z%6115295232=1128048274 :=
    chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  let w := caller z/6115295232
  let j := 187+1024*w
  let b := 6350770+3359232*j
  have raw := Nat.mod_add_div (caller z) 6115295232
  rw [phase] at raw
  change 1128048274+6115295232*w=caller z at raw
  have shape : caller z=value ⟨11290258,5971968⟩ j := by
    change _=11290258+5971968*(187+1024*w)
    omega
  have source : b=124919218+42467328*(12+81*w) := by unfold b j;omega
  have cheap : CheapSix b := by
    apply Or.inl
    exact ⟨by unfold b j;omega,_,.breplace2187_2059,ticketC,
      List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩,12+81*w,source⟩
  have mem : gateC∈b729_649 := List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩
  exact shield_of_carry .of729_649 .b729_649 (by decide +kernel) mem row shape rfl cheap

private theorem retained_helper (z L : ℕ) : joint L (helper z)=helper z := by
  let t := 142284980110064409263+398899581594900627456*z
  have shape : helper z=Row314Floor127PromotionAudit.caller t := by
    rw [Row314Floor127PromotionAudit.caller_chart]
    unfold helper a0 aStep t
    norm_num <;> ring
  let n := Row314Floor127PromotionAudit.buyer t
  have nShape : n=20980774027109657532350098+58820136703657666922151936*z := by
    unfold n t
    rw [Row314Floor127PromotionAudit.buyer_chart]
    ring
  have buyerPhase : n%1671768834048=1058887351954 := by
    rw [nShape]
    exact chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  let w := n/1671768834048
  let j := 80+128*w
  let b := 3609010+3359232*j
  have raw := Nat.mod_add_div n 1671768834048
  rw [buyerPhase] at raw
  change 1058887351954+1671768834048*w=n at raw
  have contact : n=value ⟨14031830674,13060694016⟩ j := by
    change _=14031830674+13060694016*(80+128*w)
    omega
  have row : n%576=82 := by
    rw [nShape]
    exact chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have shapeB : b=129020338+47775744*(3+9*w) := by unfold b j;omega
  have sixRow : b%4608=946 := by rw [shapeB];omega
  have memC : gateCheap∈b59049_41366 := List.mem_iff_getElem.mpr ⟨14,by decide,rfl⟩
  have edge : Row314CarrySix.Edge (734811058+272097792*(3+9*w)) b :=
    ⟨⟨734811058,272097792⟩,b59049_41366,.b59049_41366,gateCheap,memC,3+9*w,rfl,shapeB⟩
  have cheap : CheapSix b := .inr (.inl ⟨sixRow,_,edge⟩)
  have mem : gateB∈b729_54 := List.mem_iff_getElem.mpr ⟨16,by decide,rfl⟩
  have shield : Shield n := shield_of_carry .of729_54 .b729_54 (by decide +kernel)
    mem row contact rfl cheap
  have foot : Foot n := Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset shield)
  have stays : ¬Row314ShieldFloor.Removed (helper z) := by
    intro removed
    obtain ⟨i,eq,_,miss⟩ := Row314ShieldFloor.kept_removed_iff.mp removed
    have same : i=t := by
      rw [shape] at eq
      simp only [Row314Floor127PromotionAudit.caller_chart] at eq
      omega
    subst i
    exact miss (.inl shield)
  rw [Row314ShieldFloor.unchanged stays L,shape]
  exact Row314Floor127PromotionAudit.old_weight foot L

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


private theorem phase_at (z : ℕ) : ∃ h, caller z=82+288*h ∧ h%71663616=70272034 := by
  have residue : caller z%20639121408=20238345874 :=
    chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  let w := caller z/20639121408
  have raw := Nat.mod_add_div (caller z) 20639121408
  rw [residue] at raw
  change 20238345874+20639121408*w=caller z at raw
  exact ⟨70272034+71663616*w,by omega,by omega⟩

private theorem no_mod {h b a : ℕ} (phase : h%71663616=70272034)
    (off : a % Nat.gcd 71663616 b ≠ 70272034 % Nat.gcd 71663616 b)
    (hit : h%b=a) : False := by
  let g := Nat.gcd 71663616 b
  have left : h%g=70272034%g := by
    rw [←phase, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)]
  have right : h%g=a%g := by
    rw [←hit, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right ..)]
  exact off (right.symm.trans left)

private theorem no_ray {h b a t : ℕ} (phase : h%71663616=70272034)
    (off : a % Nat.gcd 71663616 b ≠ 70272034 % Nat.gcd 71663616 b)
    (hit : h=a+b*t) : False := by
  let g := Nat.gcd 71663616 b
  have left : h%g=70272034%g := by
    rw [←phase, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)]
  have zero : b%g=0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right ..)
  have right : h%g=a%g := by
    rw [hit, Nat.add_mod, Nat.mul_mod b t g, zero, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod]
  exact off (right.symm.trans left)

private theorem notCheap {h : ℕ} (p : h%71663616=70272034) :
    ¬Row314CheapOne.Cheap h := by
  rintro ⟨t,eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq

private theorem notSplice {h : ℕ} (p : h%71663616=70272034) :
    ¬Row314CheapOneSplice.Splice h := by
  rintro ⟨t,eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq

private theorem notInterior {h : ℕ} (p : h%71663616=70272034) :
    ¬Row314JointInterior.Interior h := by
  intro cell
  rcases cell with a|b|c
  · unfold Row314JointInterior.Part0 at a
    rcases a with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> exact no_mod p (by decide +kernel) eq
  · unfold Row314JointInterior.Part1 at b
    rcases b with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> exact no_mod p (by decide +kernel) eq
  · unfold Row314JointInterior.Part2 at c
    exact no_mod p (by decide +kernel) c

private theorem named_off {h : ℕ} (p : h%71663616=70272034) :
    h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧ ¬Checked h := by
  refine ⟨by omega,?_,?_⟩
  · rintro ⟨t,eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq
  rintro (c|s|i|⟨v,r,_⟩)
  · exact notCheap p c
  · exact notSplice p s
  · exact notInterior p i
  omega


theorem explicit (z : ℕ) :
    ∃ h, caller z=82+288*h ∧ Row314ShieldFloor.Explicit' h := by
  obtain ⟨h,shape,phase⟩ := phase_at z
  have off := named_off phase
  refine ⟨h,shape,Or.inl ⟨by omega,?_⟩,off.1,off.2.1,off.2.2⟩
  change Shield (82+288*h)
  rw [←shape]
  exact caller_shield z

theorem affordable (z L : ℕ) : joint L (helper z)<joint L (caller z) := by
  have one : caller z%576=82 := chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have seed : caller z%4194304=3974802 := chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have live := live_one _ one (off_seed seed (by decide) (by decide))
  have price : weight L (caller z)=2^30*caller z := price_shield one live (caller_shield z)
  have old : helper z<2^30*caller z := by unfold helper caller a0 aStep c0 cStep; omega
  rw [retained_helper]
  exact old.trans_le (price.symm.trans_le (Row314ShieldFloor.joint_mono L (caller z)))

theorem paid (z L : ℕ) :
    ∃ h, caller z=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧ Row314CommonRank.Paid (joint L) h := by
  obtain ⟨h,form,active⟩ := explicit z
  have unit : helper z%9=1 := chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have pos : 0<helper z := by unfold helper a0 aStep; omega
  refine ⟨h,form,active,Or.inr (Or.inr (Or.inl ⟨helper z,pos,unit,?_,⟨39,46,?_⟩,⟨54,61,?_⟩⟩))⟩
  · change _<joint L (82+288*h)
    rw [←form]
    exact affordable z L
  · change shortcutStep^[39] (82+288*h)=_
    rw [←form]
    exact lower z
  change shortcutStep^[54] (9*(82+288*h)-1)=_
  rw [←form]
  exact upper z

theorem paid_original_lane (t L : ℕ) :
    ∃ z h, gate z=243*2^(853+4374*(356041612+387420489*t)+6)-1430 ∧
      caller z=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧
      Row314CommonRank.Paid (joint L) h := by
  obtain ⟨z,gateEq⟩ := original_gate t
  obtain ⟨h,row,active,receipt⟩ := paid z L
  exact ⟨z,h,gateEq,row,active,receipt⟩

#print axioms original_gate
#print axioms gate_lower
#print axioms gate_upper
#print axioms caller_shield
#print axioms affordable
#print axioms paid_original_lane
end CollatzConjecture.SignedCycleSuccessorSix
