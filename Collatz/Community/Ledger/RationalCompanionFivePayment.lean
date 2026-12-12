import Collatz.Community.Ledger.Row314Floor127PromotionAudit
import Collatz.Community.Ledger.CofactoredEvenHelpers

namespace CollatzConjecture.RationalCompanionFivePayment
open Function
open Row314SixWithoutFive
open Row314FootRank (b81_52 b729_54 CompanionBook Foot)
open ThreeHeightSixGateCertificates (Gate value)
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open Row314MiddleFootprints (weight Kept)
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 1300

private def c0 : ℕ := (11*2^1136*326453812-2009551754)/243
private def cStep : ℕ := 11*2^1136*3^14
private def a0 : ℕ := (11*2^1132*326453812-125423918)/81
private def aStep : ℕ := 11*2^1132*3^15

def caller (z : ℕ) := c0+cStep*z
def helper (z : ℕ) := a0+aStep*z

private theorem chart_mod (x d z M r : ℕ) (initial : x%M=r) (stride : d%M=0) :
    (x+d*z)%M=r := by
  rw [Nat.add_mod, Nat.mul_mod d z M, stride, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod, initial]

private theorem shifted_div (x d y m : ℕ) (good : d ≤ x) (pm : 0 < m) :
    (x+m*y-d)/m=(x-d)/m+y := by
  rw [show x+m*y-d=x-d+m*y by omega,Nat.add_mul_div_left _ _ pm]

theorem coordinates (z : ℕ) :
    caller z=(11*2^1136*(326453812+1162261467*z)-2009551754)/243 ∧
      helper z=(11*2^1132*(326453812+1162261467*z)-125423918)/81 := by
  have cAdd : (11:ℕ)*2^1136*(326453812+1162261467*z) =
      11*2^1136*326453812+243*(cStep*z) := by
    rw [mul_add]
    have step : (11:ℕ)*2^1136*1162261467=243*cStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have aAdd : (11:ℕ)*2^1132*(326453812+1162261467*z) =
      11*2^1132*326453812+81*(aStep*z) := by
    rw [mul_add]
    have step : (11:ℕ)*2^1132*1162261467=81*aStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have cp : 2009551754≤11*(2:ℕ)^1136*326453812 := by decide +kernel
  have ap : 125423918≤11*(2:ℕ)^1132*326453812 := by decide +kernel
  constructor
  · unfold caller c0
    rw [cAdd, shifted_div _ _ _ _ cp (by decide : 0<243)]
  unfold helper a0
  rw [aAdd, shifted_div _ _ _ _ ap (by decide : 0<81)]

private theorem along (x a v j : ℕ) (dvd : 2^j∣a) :
    shortcutStep^[j] (x+a*v)=shortcutStep^[j] x+(shortcutSlope j x*(a/2^j))*v := by
  have form : a*v=2^j*((a/2^j)*v) := by rw [←mul_assoc,Nat.mul_div_cancel' dvd]
  rw [form,shortcutIterate_add_pow,mul_assoc]

private theorem upper_chart (a d z : ℕ) (pos : 0<a) :
    9*(a+d*z)-1=(9*a-1)+(9*d)*z := by
  rw [mul_add,←mul_assoc]
  omega

theorem lower (z : ℕ) :
    shortcutStep^[38] (caller z)=shortcutStep^[34] (helper z) := by
  unfold caller helper
  rw [along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[38] c0=shortcutStep^[34] a0 by decide +kernel,
      show shortcutSlope 38 c0*(cStep/2^38)=shortcutSlope 34 a0*(aStep/2^34) by decide +kernel]

theorem upper (z : ℕ) :
    shortcutStep^[86] (9*caller z-1)=shortcutStep^[82] (9*helper z-1) := by
  unfold caller helper
  rw [upper_chart c0 cStep z (by decide +kernel),upper_chart a0 aStep z (by decide +kernel),
      along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[86] (9*c0-1)=shortcutStep^[82] (9*a0-1) by decide +kernel,
      show shortcutSlope 86 (9*c0-1)*((9*cStep)/2^86)=
        shortcutSlope 82 (9*a0-1)*((9*aStep)/2^82) by decide +kernel]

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

private theorem noPart0 {v : ℕ} (off : v%81=52) (hit : Part0 v) : False := by
  cases hit <;> omega

private theorem noPart1 {v : ℕ} (off : v%81=52) (hit : Part1 v) : False := by
  cases hit <;> omega

private theorem noPart2 {v : ℕ} (off : v%81=52) (hit : Part2 v) : False := by
  cases hit <;> omega

private theorem noPart3 {v : ℕ} (off : v%81=52) (hit : Part3 v) : False := by
  cases hit <;> omega

private theorem noPart4 {v : ℕ} (off : v%81=52) (hit : Part4 v) : False := by
  cases hit <;> omega

private theorem noPart5 {v : ℕ} (off : v%81=52) (hit : Part5 v) : False := by
  cases hit <;> omega

private theorem noPart6 {v : ℕ} (off : v%81=52) (hit : Part6 v) : False := by
  cases hit <;> omega

private theorem noPart7 {v : ℕ} (off : v%81=52) (hit : Part7 v) : False := by
  cases hit <;> omega

private theorem noPart8 {v : ℕ} (off : v%81=52) (hit : Part8 v) : False := by
  cases hit <;> omega

private theorem noPart9 {v : ℕ} (off : v%81=52) (hit : Part9 v) : False := by
  cases hit <;> omega

private theorem noPart10 {v : ℕ} (off : v%81=52) (hit : Part10 v) : False := by
  cases hit <;> omega

private theorem noPart11 {v : ℕ} (off : v%81=52) (hit : Part11 v) : False := by
  cases hit <;> omega

private theorem noPart12 {v : ℕ} (off : v%81=52) (hit : Part12 v) : False := by
  cases hit <;> omega

private theorem noPart13 {v : ℕ} (off : v%81=52) (hit : Part13 v) : False := by
  cases hit <;> omega

private theorem noPart14 {v : ℕ} (off : v%81=52) (hit : Part14 v) : False := by
  cases hit <;> omega

private theorem noPart15 {v : ℕ} (off : v%81=52) (hit : Part15 v) : False := by
  cases hit <;> omega

private theorem noPart16 {v : ℕ} (off : v%81=52) (hit : Part16 v) : False := by
  cases hit <;> omega

private theorem noPart17 {v : ℕ} (off : v%81=52) (hit : Part17 v) : False := by
  cases hit <;> omega

private theorem noPart18 {v : ℕ} (off : v%81=52) (hit : Part18 v) : False := by
  cases hit <;> omega

private theorem noPart19 {v : ℕ} (off : v%81=52) (hit : Part19 v) : False := by
  cases hit <;> omega

private theorem noPart20 {v : ℕ} (off : v%81=52) (hit : Part20 v) : False := by
  cases hit <;> omega

private theorem noPart21 {v : ℕ} (off : v%81=52) (hit : Part21 v) : False := by
  cases hit <;> omega

private theorem noPart22 {v : ℕ} (off : v%81=52) (hit : Part22 v) : False := by
  cases hit <;> omega

private theorem noPart23 {v : ℕ} (off : v%81=52) (hit : Part23 v) : False := by
  cases hit <;> omega

private theorem noPart24 {v : ℕ} (off : v%81=52) (hit : Part24 v) : False := by
  cases hit <;> omega

private theorem noPart25 {v : ℕ} (off : v%81=52) (hit : Part25 v) : False := by
  cases hit <;> omega

private theorem noPart26 {v : ℕ} (off : v%81=52) (hit : Part26 v) : False := by
  cases hit <;> omega

private theorem noPart27 {v : ℕ} (off : v%81=52) (hit : Part27 v) : False := by
  cases hit <;> omega

private theorem noPart28 {v : ℕ} (off : v%81=52) (hit : Part28 v) : False := by
  cases hit <;> omega

private theorem noPart29 {v : ℕ} (off : v%81=52) (hit : Part29 v) : False := by
  cases hit <;> omega

private theorem noPart30 {v : ℕ} (off : v%81=52) (hit : Part30 v) : False := by
  cases hit <;> omega

private theorem noPart31 {v : ℕ} (off : v%81=52) (hit : Part31 v) : False := by
  cases hit <;> omega

private theorem noPart32 {v : ℕ} (off : v%81=52) (hit : Part32 v) : False := by
  cases hit <;> omega

private theorem noPart33 {v : ℕ} (off : v%81=52) (hit : Part33 v) : False := by
  cases hit <;> omega

private theorem noPart34 {v : ℕ} (off : v%81=52) (hit : Part34 v) : False := by
  cases hit <;> omega

private theorem noPart35 {v : ℕ} (off : v%81=52) (hit : Part35 v) : False := by
  cases hit <;> omega

theorem noSelected {v : ℕ} (off : v%81=52) : ¬Selected v := by
  intro hit
  cases hit with
  | of0 m => exact noPart0 off m
  | of1 m => exact noPart1 off m
  | of2 m => exact noPart2 off m
  | of3 m => exact noPart3 off m
  | of4 m => exact noPart4 off m
  | of5 m => exact noPart5 off m
  | of6 m => exact noPart6 off m
  | of7 m => exact noPart7 off m
  | of8 m => exact noPart8 off m
  | of9 m => exact noPart9 off m
  | of10 m => exact noPart10 off m
  | of11 m => exact noPart11 off m
  | of12 m => exact noPart12 off m
  | of13 m => exact noPart13 off m
  | of14 m => exact noPart14 off m
  | of15 m => exact noPart15 off m
  | of16 m => exact noPart16 off m
  | of17 m => exact noPart17 off m
  | of18 m => exact noPart18 off m
  | of19 m => exact noPart19 off m
  | of20 m => exact noPart20 off m
  | of21 m => exact noPart21 off m
  | of22 m => exact noPart22 off m
  | of23 m => exact noPart23 off m
  | of24 m => exact noPart24 off m
  | of25 m => exact noPart25 off m
  | of26 m => exact noPart26 off m
  | of27 m => exact noPart27 off m
  | of28 m => exact noPart28 off m
  | of29 m => exact noPart29 off m
  | of30 m => exact noPart30 off m
  | of31 m => exact noPart31 off m
  | of32 m => exact noPart32 off m
  | of33 m => exact noPart33 off m
  | of34 m => exact noPart34 off m
  | of35 m => exact noPart35 off m


private def gateC : Gate := ⟨⟨15519538,9437184⟩,20,false⟩

private theorem gate_mem : gateC∈b81_52 := List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩

private theorem actual_foot (z : ℕ) : Foot (caller z) := by
  refine ⟨b81_52,.of81_52,gateC,gate_mem,?_⟩
  change caller z%9437184=6082354
  exact chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)

private theorem actual_six (z : ℕ) : Row314MiddleFootprints.SixDonor (caller z) := by
  have phase : caller z%9437184=6082354 :=
    chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)
  let v := caller z/9437184
  let j := v-1
  let b := 613810+373248*j
  have raw := Nat.mod_add_div (caller z) 9437184
  rw [phase] at raw
  change 6082354+9437184*v=caller z at raw
  have positive : 15519538≤caller z :=
    (by decide +kernel : 15519538≤c0).trans (Nat.le_add_right c0 _)
  have form : caller z=15519538+9437184*j := by
    dsimp [j]
    omega
  have index : (b-946)/4608=133+81*j := by
    unfold b
    have eq : 613810+373248*j-946=4608*(133+81*j) := by omega
    rw [eq,Nat.mul_div_cancel_left _ (by decide : 0<4608)]
  refine ⟨b,Or.inr (noSelected (by rw [index];omega)),?_⟩
  exact ⟨⟨613810,373248⟩,b81_52,.b81_52,gateC,gate_mem,j,rfl,form⟩

theorem kept (z : ℕ) : Kept (caller z) := by
  refine ⟨(Row314TwoFamilyIndependentFootprints.protected_five_iff _).mpr (.inr (.inl (actual_foot z))),?_⟩
  intro h
  exact h.2.2.2.2 (.inl (actual_six z))

private theorem phase_at (z : ℕ) : ∃ v, caller z=2098+2304*v ∧ v%8388608=7629391 := by
  have residue : caller z%19327352832=17578118962 :=
    chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)
  let w := caller z/19327352832
  have raw := Nat.mod_add_div (caller z) 19327352832
  rw [residue] at raw
  change 17578118962+19327352832*w=caller z at raw
  exact ⟨7629391+8388608*w,by omega,by omega⟩

private theorem live (z : ℕ) : Live (caller z) := by
  obtain ⟨v,form,_⟩ := phase_at z
  have row : caller z%288=82 := by rw [form]; omega
  have index : caller z/288=7+8*v := by rw [form];omega
  have off : caller z%4194304=3985202 :=
    chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)
  apply ThreeRow224Price.live_of_cheap ?_ (.inr row)
  exact Or.inr (Or.inr ⟨row,by rw [index];omega,by rw [index];omega,by omega⟩)

private theorem named_off {v : ℕ} (phase : v%8388608=7629391) :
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
  refine ⟨h,form,active,Or.inr (Or.inr (Or.inl ⟨helper z,pos,unit,?_,⟨38,34,?_⟩,⟨86,82,?_⟩⟩))⟩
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
  obtain ⟨h,form,_,receipt⟩ := paid z L
  rw [form] at below ⊢
  exact Row314CommonRank.pay inv receipt below

#print axioms coordinates
#print axioms lower
#print axioms upper
#print axioms noSelected
#print axioms kept
#print axioms explicit
#print axioms affordable
#print axioms paid
#print axioms pay
end CollatzConjecture.RationalCompanionFivePayment
