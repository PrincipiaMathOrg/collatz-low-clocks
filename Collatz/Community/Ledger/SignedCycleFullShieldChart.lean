import Collatz.Community.Ledger.Row314Floor127PromotionAudit
import Collatz.Community.Ledger.CofactoredEvenHelpers

namespace CollatzConjecture.SignedCycleFullShieldChart
open Function
open Row314FootRank (b729_132 b81_28 b729_54 CompanionBook Foot)
open ThreeHeightSixGateCertificates (Gate value)
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open Row314MiddleFootprints (weight)
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 1300

open Row314FootOne (Ticket)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors Checked)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
private def c0 : ℕ := (2^36*27873016882597-404926417486)/531441
private def cStep : ℕ := 2^36*3^17
private def a0 : ℕ := (2^35*27873016882597-202551959390)/4782969
private def aStep : ℕ := 2^35*3^15

def caller (z : ℕ) := c0+cStep*z
def helper (z : ℕ) := a0+aStep*z

private theorem chart_mod (x d z M r : ℕ) (initial : x%M=r) (stride : d%M=0) :
    (x+d*z)%M=r := by
  rw [Nat.add_mod, Nat.mul_mod d z M, stride, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod, initial]

private theorem shifted_div (x d y m : ℕ) (good : d ≤ x) (pm : 0 < m) :
    (x+m*y-d)/m=(x-d)/m+y := by
  rw [show x+m*y-d=x-d+m*y by omega,Nat.add_mul_div_left _ _ pm]

theorem coordinates (z : ℕ) :
    caller z=(2^36*(27873016882597+68630377364883*z)-404926417486)/531441 ∧
      helper z=(2^35*(27873016882597+68630377364883*z)-202551959390)/4782969 := by
  have cAdd : (2:ℕ)^36*(27873016882597+68630377364883*z) =
      2^36*27873016882597+531441*(cStep*z) := by
    rw [mul_add]
    have step : (2:ℕ)^36*68630377364883=531441*cStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have aAdd : (2:ℕ)^35*(27873016882597+68630377364883*z) =
      2^35*27873016882597+4782969*(aStep*z) := by
    rw [mul_add]
    have step : (2:ℕ)^35*68630377364883=4782969*aStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have cp : 404926417486≤(2:ℕ)^36*27873016882597 := by decide +kernel
  have ap : 202551959390≤(2:ℕ)^35*27873016882597 := by decide +kernel
  constructor
  · unfold caller c0
    rw [cAdd, shifted_div _ _ _ _ cp (by decide : 0<531441)]
  unfold helper a0
  rw [aAdd, shifted_div _ _ _ _ ap (by decide : 0<4782969)]

private theorem along (x a v j : ℕ) (dvd : 2^j∣a) :
    shortcutStep^[j] (x+a*v)=shortcutStep^[j] x+(shortcutSlope j x*(a/2^j))*v := by
  have form : a*v=2^j*((a/2^j)*v) := by rw [←mul_assoc,Nat.mul_div_cancel' dvd]
  rw [form,shortcutIterate_add_pow,mul_assoc]

private theorem upper_chart (a d z : ℕ) (pos : 0<a) :
    9*(a+d*z)-1=(9*a-1)+(9*d)*z := by
  rw [mul_add,←mul_assoc]
  omega

theorem lower (z : ℕ) :
    shortcutStep^[26] (caller z)=shortcutStep^[25] (helper z) := by
  unfold caller helper
  rw [along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[26] c0=shortcutStep^[25] a0 by decide +kernel,
      show shortcutSlope 26 c0*(cStep/2^26)=shortcutSlope 25 a0*(aStep/2^25) by decide +kernel]

theorem upper (z : ℕ) :
    shortcutStep^[30] (9*caller z-1)=shortcutStep^[29] (9*helper z-1) := by
  unfold caller helper
  rw [upper_chart c0 cStep z (by decide +kernel),upper_chart a0 aStep z (by decide +kernel),
      along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[30] (9*c0-1)=shortcutStep^[29] (9*a0-1) by decide +kernel,
      show shortcutSlope 30 (9*c0-1)*((9*cStep)/2^30)=
        shortcutSlope 29 (9*a0-1)*((9*aStep)/2^29) by decide +kernel]

/-- The original signed-cycle hub, with the same multiplier as both live coordinates. -/
private def w0 : ℕ := 243*27873016882597-1430
private def wStep : ℕ := 243*68630377364883
def gate (z : ℕ) := w0+wStep*z

theorem gate_chart (z : ℕ) : gate z=243*(27873016882597+68630377364883*z)-1430 := by
  unfold gate w0 wStep
  rw [mul_add,←mul_assoc]
  omega

theorem gate_lower (z : ℕ) : shortcutStep^[36] (caller z)=gate z := by
  unfold caller gate
  rw [along _ _ _ _ (by decide +kernel),
    show shortcutStep^[36] c0=w0 by decide +kernel,
    show shortcutSlope 36 c0*(cStep/2^36)=wStep by decide +kernel]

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

/-- On the older ternary phase, the physical hub is precisely its fifth sibling. -/
theorem original_gate (t : ℕ) :
    ∃ z, gate z=243*2^(853+4374*(6403179561+10460353203*t)+5)-1430 := by
  let e := 28007507400672+45753584909922*t
  have phase : (2:ℕ)^e%68630377364883=27873016882597 :=
    modular (by decide +kernel : Nat.powMod 2 28007507400672 68630377364883=27873016882597)
      (by decide +kernel : Nat.powMod 2 45753584909922 68630377364883=1) t
  let z := (2:ℕ)^e/68630377364883
  have pure := Nat.mod_add_div ((2:ℕ)^e) 68630377364883
  rw [phase] at pure
  have q : 853+4374*(6403179561+10460353203*t)+5 = e := by
    unfold e
    omega
  refine ⟨z,?_⟩
  rw [gate_chart,q,show 27873016882597+68630377364883*z=(2:ℕ)^e from pure]

theorem off_old_guard (t : ℕ) :
    (6403179561+10460353203*t)%43046721=32264853 := by omega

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
  have foot : Foot (Row314Floor127PromotionAudit.buyer t) := by
    refine ⟨b729_54, .of729_54, ⟨⟨14031830674,13060694016⟩,13,false⟩,List.mem_iff_getElem.mpr ⟨16,by decide,rfl⟩,?_⟩
    change Row314Floor127PromotionAudit.buyer t%13060694016=971136658
    rw [Row314Floor127PromotionAudit.buyer_chart]
    unfold t
    rw [show 65170+147456*(95159+177147*w)=(65170+147456*95159)+13060694016*(2*w) by ring,
      Nat.add_mul_mod_self_left]
  rw [eq]
  exact Row314Floor127PromotionAudit.old_weight foot L


private def gateC : Gate := ⟨⟨89189074,75497472⟩,23,false⟩
private def ticket : Ticket := ⟨⟨⟨1977778,1327104⟩,14,false⟩,0,1⟩

private theorem gate_mem : gateC∈b729_132 := List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩

theorem shield (z : ℕ) : Shield (caller z) := by
  have phase : caller z%2415919104=1297148626 :=
    chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)
  let y := caller z/2415919104
  let j := 16+32*y
  let b := 3968434+3359232*j
  have raw := Nat.mod_add_div (caller z) 2415919104
  rw [phase] at raw
  change 1297148626+2415919104*y=caller z at raw
  have cShape : caller z=89189074+75497472*j := by unfold j;omega
  have bShape : b=1977778+1327104*(42+81*y) := by unfold b j;omega
  have old : Row314RebookedFootprints.Shield (caller z) := by
    apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    have different : Row314RebookCompSix.seeds b729_132 ≠ Row314RebookCompSix.seeds b81_28 := by decide +kernel
    refine ⟨by rw [cShape];omega,b729_132,.of729_132,different,gateC,gate_mem,?_⟩
    change caller z%75497472=13691602
    rw [cShape]
    omega
  have cheap : CheapSix b := by
    apply Or.inl
    refine ⟨by unfold b;omega,_,.breplace243_119,ticket,List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩,42+81*y,bShape⟩
  refine .seed old (.inr ⟨b,cheap,?_⟩)
  exact ⟨⟨3968434,3359232⟩,b729_132,.b729_132,gateC,gate_mem,j,rfl,cShape⟩

private theorem phase_at (z : ℕ) : ∃ h, caller z=82+288*h ∧ h%884736=211380 := by
  have residue : caller z % 254803968=60877522 :=
    chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)
  let w := caller z/254803968
  have raw := Nat.mod_add_div (caller z) 254803968
  rw [residue] at raw
  change 60877522+254803968*w=caller z at raw
  exact ⟨211380+884736*w,by omega,by omega⟩

private theorem off_seed {n : ℕ} (phase : n%4194304=1108690) :
    ¬ (2^22 : ℕ) ∣ 3*n-278 := by
  rintro ⟨k,hk⟩
  have raw := Nat.mod_add_div n 4194304
  rw [phase] at raw
  change 3*n-278=4194304*k at hk
  omega

private theorem even_phase {h : ℕ} (phase : h%884736=211380) : h%2=0 := by
  have h2 : (2:ℕ)∣884736 := by decide +kernel
  rw [←Nat.mod_mod_of_dvd h h2,phase]

private theorem even_row {h : ℕ} (even : h%2=0) : (82+288*h)%576=82 := by omega

private theorem live (z : ℕ) : Live (caller z) := by
  obtain ⟨h,form,phase⟩ := phase_at z
  have row : caller z%288=82 := by rw [form];omega
  have index : caller z/288=h := by rw [form];omega
  have off : caller z%4194304=1108690 :=
    chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)
  have even := even_phase phase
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

private theorem no_mod {h b a : ℕ} (phase : h%884736=211380)
    (off : a % Nat.gcd 884736 b ≠ 211380 % Nat.gcd 884736 b)
    (hit : h%b=a) : False := by
  let g := Nat.gcd 884736 b
  have left : h%g=211380%g := by
    rw [←phase, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)]
  have right : h%g=a%g := by
    rw [←hit, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right ..)]
  exact off (right.symm.trans left)

private theorem no_ray {h b a t : ℕ} (phase : h%884736=211380)
    (off : a % Nat.gcd 884736 b ≠ 211380 % Nat.gcd 884736 b)
    (hit : h=a+b*t) : False := by
  let g := Nat.gcd 884736 b
  have left : h%g=211380%g := by
    rw [←phase, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)]
  have zero : b%g=0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right ..)
  have right : h%g=a%g := by
    rw [hit, Nat.add_mod, Nat.mul_mod b t g, zero, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod]
  exact off (right.symm.trans left)

private theorem notCheap {h : ℕ} (p : h%884736=211380) :
    ¬Row314CheapOne.Cheap h := by
  rintro ⟨t,eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq

private theorem notSplice {h : ℕ} (p : h%884736=211380) :
    ¬Row314CheapOneSplice.Splice h := by
  rintro ⟨t,eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq

private theorem notInterior {h : ℕ} (p : h%884736=211380) :
    ¬Row314JointInterior.Interior h := by
  intro cell
  rcases cell with a|b|c
  · unfold Row314JointInterior.Part0 at a
    rcases a with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> exact no_mod p (by decide +kernel) eq
  · unfold Row314JointInterior.Part1 at b
    rcases b with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> exact no_mod p (by decide +kernel) eq
  · unfold Row314JointInterior.Part2 at c
    exact no_mod p (by decide +kernel) c

private theorem named_off {h : ℕ} (p : h%884736=211380) :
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
  refine ⟨h,form,Or.inl ⟨even_phase phase,?_⟩,off.1,off.2.1,off.2.2⟩
  change Shield (82+288*h)
  rw [←form]
  exact shield z

private theorem caller_weight (z L : ℕ) : weight L (caller z)=2^30*caller z := by
  obtain ⟨h,shape,phase⟩ := phase_at z
  have row : caller z%288=82 := by rw [shape];omega
  have even : caller z%576=82 := shape.symm ▸ even_row (even_phase phase)
  have notFive : caller z%2304≠2098 := by clear * - even;omega
  have notSix : caller z%4608≠946 := by clear * - even;omega
  have Live := live z
  rw [show weight L (caller z)=Row314MiddleRaise.price Row314MiddleFootprints.Allowed (caller z)*caller z from
    ThreeRow314Price.at_open314 Live row]
  rw [Row314MiddleRaise.non_five notFive]
  change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (caller z)*caller z=_
  rw [Row314TwoFamilyPrice.off_six grade notSix,Row314FlexiblePrice.at_low grade even (shield z)] <;> rfl

theorem affordable (z L : ℕ) : weight L (helper z)<weight L (caller z) := by
  rw [helper_weight,caller_weight]
  have chart : (2:ℕ)^30*caller z=2^30*c0+(2^30*cStep)*z := by
    unfold caller
    rw [mul_add,←mul_assoc (2^30) cStep z]
  rw [chart]
  exact Nat.add_lt_add_of_lt_of_le (by decide +kernel : a0<2^30*c0)
    (Nat.mul_le_mul_right z (by decide +kernel : aStep≤2^30*cStep))

theorem paid (z L : ℕ) :
    ∃ h, caller z=82+288*h ∧ Row314MiddleFootprints.Explicit h ∧ Row314CommonRank.Paid (weight L) h := by
  obtain ⟨h,form,active⟩ := explicit z
  have unit : helper z%9=1 := chart_mod a0 aStep z _ _ (by decide +kernel) (by decide +kernel)
  have pos : 0<helper z := (by decide +kernel : 0<a0).trans_le (Nat.le_add_right a0 _)
  refine ⟨h,form,active,Or.inr (Or.inr (Or.inl ⟨helper z,pos,unit,?_,⟨26,25,?_⟩,⟨30,29,?_⟩⟩))⟩
  · change _<weight L (82+288*h)
    rw [←form]
    exact affordable z L
  · change shortcutStep^[26] (82+288*h)=_
    rw [←form]
    exact lower z
  change shortcutStep^[30] (9*(82+288*h)-1)=_
  rw [←form]
  exact upper z

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (z L : ℕ) (below : TriplingAgreementBelowWith (weight L) P (caller z)) :
    Q P (caller z) := by
  obtain ⟨h,form,_,receipt⟩ := paid z L
  rw [form] at below ⊢
  exact Row314CommonRank.pay inv receipt below

/-- Each old gate in this phase has a physical Shield caller with a current-rank payment. -/
theorem paid_original_lane (t L : ℕ) :
    ∃ z h, gate z=243*2^(853+4374*(6403179561+10460353203*t)+5)-1430 ∧
      caller z=82+288*h ∧ Row314MiddleFootprints.Explicit h ∧
      Row314CommonRank.Paid (weight L) h := by
  obtain ⟨z,gateEq⟩ := original_gate t
  obtain ⟨h,row,explicitHit,receipt⟩ := paid z L
  exact ⟨z,h,gateEq,row,explicitHit,receipt⟩

#print axioms gate_lower
#print axioms original_gate
#print axioms off_old_guard
#print axioms paid_original_lane
#print axioms coordinates
#print axioms lower
#print axioms upper
#print axioms shield
#print axioms explicit
#print axioms affordable
#print axioms paid
#print axioms pay
end CollatzConjecture.SignedCycleFullShieldChart
