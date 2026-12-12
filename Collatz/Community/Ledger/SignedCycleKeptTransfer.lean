import Collatz.Community.Ledger.Row314Floor127PromotionAudit
import Collatz.Community.Ledger.CofactoredEvenHelpers

namespace CollatzConjecture.SignedCycleKeptTransfer
open Function
open Row314FootOne (Ticket)
open Row314TwoFamilyIndependentFootprints (CheapSix)
open Row314FootRank (b243_24 b729_54 CompanionBook Foot)
open ThreeHeightSixGateCertificates (Gate value)
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open Row314MiddleFootprints (weight Kept)
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 1300

private def c0 : ℕ := (2^97*841547410954-809370914702)/6561
private def cStep : ℕ := 2^97*3^18
private def a0 : ℕ := (2^98*841547410954-1618775618554)/177147
private def aStep : ℕ := 2^98*3^15

def caller (z : ℕ) := c0+cStep*z
def helper (z : ℕ) := a0+aStep*z

private theorem chart_mod (x d z M r : ℕ) (initial : x%M=r) (stride : d%M=0) :
    (x+d*z)%M=r := by
  rw [Nat.add_mod, Nat.mul_mod d z M, stride, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod, initial]

private theorem shifted_div (x d y m : ℕ) (good : d ≤ x) (pm : 0 < m) :
    (x+m*y-d)/m=(x-d)/m+y := by
  rw [show x+m*y-d=x-d+m*y by omega,Nat.add_mul_div_left _ _ pm]

theorem coordinates (z : ℕ) :
    caller z=(2^97*(841547410954+2541865828329*z)-809370914702)/6561 ∧
      helper z=(2^98*(841547410954+2541865828329*z)-1618775618554)/177147 := by
  have cAdd : (2:ℕ)^97*(841547410954+2541865828329*z) =
      2^97*841547410954+6561*(cStep*z) := by
    rw [mul_add]
    have step : (2:ℕ)^97*2541865828329=6561*cStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have aAdd : (2:ℕ)^98*(841547410954+2541865828329*z) =
      2^98*841547410954+177147*(aStep*z) := by
    rw [mul_add]
    have step : (2:ℕ)^98*2541865828329=177147*aStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have cp : 809370914702≤(2:ℕ)^97*841547410954 := by decide +kernel
  have ap : 1618775618554≤(2:ℕ)^98*841547410954 := by decide +kernel
  constructor
  · unfold caller c0
    rw [cAdd, shifted_div _ _ _ _ cp (by decide : 0<6561)]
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
    shortcutStep^[37] (caller z)=shortcutStep^[38] (helper z) := by
  unfold caller helper
  rw [along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[37] c0=shortcutStep^[38] a0 by decide +kernel,
      show shortcutSlope 37 c0*(cStep/2^37)=shortcutSlope 38 a0*(aStep/2^38) by decide +kernel]

theorem upper (z : ℕ) :
    shortcutStep^[52] (9*caller z-1)=shortcutStep^[53] (9*helper z-1) := by
  unfold caller helper
  rw [upper_chart c0 cStep z (by decide +kernel),upper_chart a0 aStep z (by decide +kernel),
      along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[52] (9*c0-1)=shortcutStep^[53] (9*a0-1) by decide +kernel,
      show shortcutSlope 52 (9*c0-1)*((9*cStep)/2^52)=
        shortcutSlope 53 (9*a0-1)*((9*aStep)/2^53) by decide +kernel]

/-- The original signed-cycle hub, with the same multiplier as both live coordinates. -/
private def w0 : ℕ := 243*2^60*841547410954-1430
private def wStep : ℕ := 243*2^60*2541865828329
def gate (z : ℕ) := w0+wStep*z

theorem gate_chart (z : ℕ) : gate z=243*2^60*(841547410954+2541865828329*z)-1430 := by
  unfold gate w0 wStep
  rw [mul_add,←mul_assoc]
  omega

theorem gate_lower (z : ℕ) : shortcutStep^[37] (caller z)=gate z := by
  unfold caller gate
  rw [along _ _ _ _ (by decide +kernel),
    show shortcutStep^[37] c0=w0 by decide +kernel,
    show shortcutSlope 37 c0*(cStep/2^37)=wStep by decide +kernel]

theorem gate_upper (z : ℕ) :
    shortcutStep^[52] (9*caller z-1)=shortcutStep^[15] (9*gate z-1) := by
  unfold caller gate
  rw [upper_chart c0 cStep z (by decide +kernel),upper_chart w0 wStep z (by decide +kernel),
    along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
    show shortcutStep^[52] (9*c0-1)=shortcutStep^[15] (9*w0-1) by decide +kernel,
    show shortcutSlope 52 (9*c0-1)*((9*cStep)/2^52)=
      shortcutSlope 15 (9*w0-1)*((9*wStep)/2^15) by decide +kernel]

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

/-- On the older ternary phase, the physical hub is precisely its ninth sibling. -/
theorem original_gate (t : ℕ) :
    ∃ z, gate z=243*2^(853+4374*(366402609+387420489*t)+9)-1430 := by
  let e := 1602645012568+1694577218886*t
  have phase : (2:ℕ)^e%2541865828329=841547410954 :=
    modular (by decide +kernel : Nat.powMod 2 1602645012568 2541865828329=841547410954)
      (by decide +kernel : Nat.powMod 2 1694577218886 2541865828329=1) t
  let z := (2:ℕ)^e/2541865828329
  have pure := Nat.mod_add_div ((2:ℕ)^e) 2541865828329
  rw [phase] at pure
  have q : 853+4374*(366402609+387420489*t)+9 = 60+e := by
    unfold e
    omega
  refine ⟨z,?_⟩
  rw [gate_chart,q,pow_add,show 841547410954+2541865828329*z=(2:ℕ)^e from pure,mul_assoc]

theorem off_old_guard (t : ℕ) :
    (366402609+387420489*t)%43046721=22028841 := by omega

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

private def gateC : Gate := ⟨⟨560369458,509607936⟩,21,true⟩
private def ticket : Ticket := ⟨⟨⟨1977778,1327104⟩,14,false⟩,0,1⟩

private theorem gate_mem : gateC∈b243_24 := List.mem_iff_getElem.mpr ⟨16,by decide,rfl⟩

private theorem actual_foot (z : ℕ) : Foot (caller z) := by
  refine ⟨b243_24,.of243_24,gateC,gate_mem,?_⟩
  change caller z%509607936=50761522
  exact chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)

private theorem actual_six (z : ℕ) : Row314MiddleFootprints.SixDonor (caller z) := by
  have phase : caller z%16307453952=11771744050 :=
    chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)
  let w := caller z/16307453952
  let j := 22+32*w
  let b := 1231282+1119744*j
  have raw := Nat.mod_add_div (caller z) 16307453952
  rw [phase] at raw
  change 11771744050+16307453952*w=caller z at raw
  have cShape : caller z=560369458+509607936*j := by unfold j;omega
  have bShape : b=1977778+1327104*(18+27*w) := by unfold b j;omega
  have cheap : CheapSix b := by
    apply Or.inl
    refine ⟨by unfold b;omega,_,.breplace243_119,ticket,List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩,
      18+27*w,bShape⟩
  refine ⟨b,Or.inl cheap,?_⟩
  exact ⟨⟨1231282,1119744⟩,b243_24,.b243_24,gateC,gate_mem,j,rfl,cShape⟩

theorem kept (z : ℕ) : Kept (caller z) := by
  refine ⟨(Row314TwoFamilyIndependentFootprints.protected_five_iff _).mpr (.inr (.inl (actual_foot z))),?_⟩
  intro h
  exact h.2.2.2.2 (.inl (actual_six z))

private theorem phase_at (z : ℕ) : ∃ v, caller z=2098+2304*v ∧ v%4096=1551 := by
  have residue : caller z%9437184=3575602 :=
    chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)
  let w := caller z/9437184
  have raw := Nat.mod_add_div (caller z) 9437184
  rw [residue] at raw
  change 3575602+9437184*w=caller z at raw
  exact ⟨1551+4096*w,by omega,by omega⟩

private theorem live (z : ℕ) : Live (caller z) := by
  obtain ⟨v,form,_⟩ := phase_at z
  have row : caller z%288=82 := by rw [form]; omega
  have index : caller z/288=7+8*v := by rw [form];omega
  have off : caller z%4194304=2527026 :=
    chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)
  apply ThreeRow224Price.live_of_cheap ?_ (.inr row)
  exact Or.inr (Or.inr ⟨row,by rw [index];omega,by rw [index];omega,by omega⟩)

private theorem named_off {v : ℕ} (phase : v%4096=1551) :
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

theorem explicit (z : ℕ) :
    ∃ h, caller z=82+288*h ∧ Row314MiddleFootprints.Explicit h := by
  obtain ⟨v,form,phase⟩ := phase_at z
  have atRow : caller z=82+288*(7+8*v) := by rw [form];omega
  have off := named_off phase
  refine ⟨7+8*v,atRow,Or.inr ⟨by omega,?_⟩,off.1,off.2.1,off.2.2⟩
  change Kept (82+288*(7+8*v))
  rw [←atRow]
  exact kept z

theorem affordable (z L : ℕ) : weight L (helper z)<weight L (caller z) := by
  have strict : helper z<caller z := Nat.add_lt_add_of_lt_of_le
    (by decide +kernel : a0<c0)
    (Nat.mul_le_mul_right z (by decide +kernel : aStep≤cStep))
  have row : caller z%288=82 := by obtain ⟨v,form,_⟩ := phase_at z;rw [form];omega
  have price : 0<Row314MiddleRaise.price Row314MiddleFootprints.Allowed (caller z) :=
    Row314MiddleRaise.positive _ _
  have atCaller : weight L (caller z)=Row314MiddleRaise.price Row314MiddleFootprints.Allowed (caller z)*caller z :=
    ThreeRow314Price.at_open314 (live z) row
  rw [helper_weight,atCaller]
  exact strict.trans_le (Nat.le_mul_of_pos_left _ price)

theorem paid (z L : ℕ) :
    ∃ h, caller z=82+288*h ∧ Row314MiddleFootprints.Explicit h ∧ Row314CommonRank.Paid (weight L) h := by
  obtain ⟨h,form,active⟩ := explicit z
  have unit : helper z%9=1 := chart_mod a0 aStep z _ _ (by decide +kernel) (by decide +kernel)
  have pos : 0<helper z := (by decide +kernel : 0<a0).trans_le (Nat.le_add_right a0 _)
  refine ⟨h,form,active,Or.inr (Or.inr (Or.inl ⟨helper z,pos,unit,?_,⟨37,38,?_⟩,⟨52,53,?_⟩⟩))⟩
  · change _<weight L (82+288*h)
    rw [←form]
    exact affordable z L
  · change shortcutStep^[37] (82+288*h)=_
    rw [←form]
    exact lower z
  change shortcutStep^[52] (9*(82+288*h)-1)=_
  rw [←form]
  exact upper z

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (z L : ℕ) (below : TriplingAgreementBelowWith (weight L) P (caller z)) :
    Q P (caller z) := by
  obtain ⟨h,form,_,receipt⟩ := paid z L
  rw [form] at below ⊢
  exact Row314CommonRank.pay inv receipt below

/-- Each old gate in this phase has a physical Kept caller with a current-rank payment. -/
theorem paid_original_lane (t L : ℕ) :
    ∃ z h, gate z=243*2^(853+4374*(366402609+387420489*t)+9)-1430 ∧
      caller z=82+288*h ∧ Row314MiddleFootprints.Explicit h ∧
      Row314CommonRank.Paid (weight L) h := by
  obtain ⟨z,gateEq⟩ := original_gate t
  obtain ⟨h,row,explicitHit,receipt⟩ := paid z L
  exact ⟨z,h,gateEq,row,explicitHit,receipt⟩

#print axioms gate_lower
#print axioms gate_upper
#print axioms original_gate
#print axioms off_old_guard
#print axioms paid_original_lane
#print axioms coordinates
#print axioms lower
#print axioms upper
#print axioms kept
#print axioms explicit
#print axioms affordable
#print axioms paid
#print axioms pay
end CollatzConjecture.SignedCycleKeptTransfer
