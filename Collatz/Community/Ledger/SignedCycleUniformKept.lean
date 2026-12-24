import Collatz.Community.Ledger.Row314Floor127PromotionAudit
import Collatz.Community.Ledger.CofactoredEvenHelpers

namespace CollatzConjecture.SignedCycleUniformKept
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

private def c0 : ℕ := (2^37*1411243324270-809370914702)/6561
private def cStep : ℕ := 2^37*3^18
private def a0 : ℕ := (2^38*1411243324270-1618775618554)/177147
private def aStep : ℕ := 2^38*3^15

def caller (z : ℕ) := c0+cStep*z
def helper (z : ℕ) := a0+aStep*z

private theorem chart_mod (x d z M r : ℕ) (initial : x%M=r) (stride : d%M=0) :
    (x+d*z)%M=r := by
  rw [Nat.add_mod, Nat.mul_mod d z M, stride, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod, initial]

private theorem shifted_div (x d y m : ℕ) (good : d ≤ x) (pm : 0 < m) :
    (x+m*y-d)/m=(x-d)/m+y := by
  rw [show x+m*y-d=x-d+m*y by omega,Nat.add_mul_div_left _ _ pm]

theorem coordinates (z : ℕ) :
    caller z=(2^37*(1411243324270+2541865828329*z)-809370914702)/6561 ∧
      helper z=(2^38*(1411243324270+2541865828329*z)-1618775618554)/177147 := by
  have cAdd : (2:ℕ)^37*(1411243324270+2541865828329*z) =
      2^37*1411243324270+6561*(cStep*z) := by
    rw [mul_add]
    have step : (2:ℕ)^37*2541865828329=6561*cStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have aAdd : (2:ℕ)^38*(1411243324270+2541865828329*z) =
      2^38*1411243324270+177147*(aStep*z) := by
    rw [mul_add]
    have step : (2:ℕ)^38*2541865828329=177147*aStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have cp : 809370914702≤(2:ℕ)^37*1411243324270 := by decide +kernel
  have ap : 1618775618554≤(2:ℕ)^38*1411243324270 := by decide +kernel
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
    shortcutStep^[20] (caller z)=shortcutStep^[21] (helper z) := by
  unfold caller helper
  rw [along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
    show shortcutStep^[20] c0=shortcutStep^[21] a0 by decide +kernel,
    show shortcutSlope 20 c0*(cStep/2^20)=shortcutSlope 21 a0*(aStep/2^21) by decide +kernel]

private def n0 : ℕ := 59049*1411243324270-347734
private def nStep : ℕ := 59049*2541865828329
def upperSeed (z : ℕ) := n0+nStep*z

theorem seed_chart (z : ℕ) :
    upperSeed z=59049*(1411243324270+2541865828329*z)-347734 := by
  unfold upperSeed n0 nStep
  rw [mul_add,←mul_assoc]
  omega

theorem upper_prefix_caller (z : ℕ) :
    shortcutStep^[37] (9*caller z-1)=upperSeed z := by
  unfold caller upperSeed
  rw [upper_chart c0 cStep z (by decide +kernel),along _ _ _ _ (by decide +kernel),
    show shortcutStep^[37] (9*c0-1)=n0 by decide +kernel,
    show shortcutSlope 37 (9*c0-1)*((9*cStep)/2^37)=nStep by decide +kernel]

theorem upper_prefix_helper (z : ℕ) :
    shortcutStep^[38] (9*helper z-1)=3*upperSeed z+2 := by
  unfold helper upperSeed
  rw [upper_chart a0 aStep z (by decide +kernel),along _ _ _ _ (by decide +kernel),
    show shortcutStep^[38] (9*a0-1)=3*n0+2 by decide +kernel,
    show shortcutSlope 38 (9*a0-1)*((9*aStep)/2^38)=3*nStep by decide +kernel]
  ring

private theorem pair_iterate (k n m : ℕ) (form : n+1=2^k*m) :
    shortcutStep^[k] n+1=3^k*m ∧
    shortcutStep^[k] (3*n+2)=3*shortcutStep^[k] n+2 := by
  induction k generalizing n m with
  | zero => simpa using form
  | succ k ih =>
      have doubled : n+1=2*(2^k*m) := by rw [form,pow_succ]; ring
      have odd : ¬Even n := by rw [Nat.even_iff]; omega
      have oddOther : ¬Even (3*n+2) := by simp only [Nat.even_iff] at odd ⊢; omega
      have shift : shortcutStep n+1=2^k*(3*m) := by
        simp [shortcutStep,odd]
        rw [show 2^k*(3*m)=3*(2^k*m) by ring]
        omega
      have partner : shortcutStep (3*n+2)=3*shortcutStep n+2 := by
        simp [shortcutStep,odd,oddOther]
        simp only [Nat.even_iff] at odd
        omega
      obtain ⟨first,second⟩ := ih (shortcutStep n) (3*m) shift
      rw [iterate_succ_apply,iterate_succ_apply,partner]
      exact ⟨by rw [first,pow_succ]; ring,second⟩

private theorem pair_even (n : ℕ) (phase : n%4=2) :
    shortcutStep^[2] n=shortcutStep^[2] (3*n+2) := by
  let v := n/4
  have shape : n=4*v+2 := by unfold v; omega
  have start0 : shortcutStep (4*v+2)=2*v+1 := by
    simp [shortcutStep,Nat.even_iff,show (4*v+2)%2=0 by omega] <;> omega
  have start1 : shortcutStep (3*(4*v+2)+2)=6*v+4 := by
    simp [shortcutStep,Nat.even_iff,show (3*(4*v+2)+2)%2=0 by omega] <;> omega
  have end0 : shortcutStep (2*v+1)=3*v+2 := by
    simp [shortcutStep,Nat.even_iff,show (2*v+1)%2≠0 by omega] <;> omega
  have end1 : shortcutStep (6*v+4)=3*v+2 := by
    simp [shortcutStep,Nat.even_iff,show (6*v+4)%2=0 by omega] <;> omega
  change shortcutStep (shortcutStep n)=shortcutStep (shortcutStep (3*n+2))
  rw [shape,start0,start1,end0,end1]

/-- The additional terminal phases with whole affine mergers. Each pair stores
the residue and its binary depth, which is also the terminal clock. -/
def extraPhases : List (ℕ × ℕ) := [
  (184,8), (120,9), (236,9), (472,10), (760,10), (876,10), (264,11), (504,11), (1452,11),
  (1644,11), (1752,11), (1756,11), (776,12), (1996,12), (2148,12), (2156,12), (2904,12), (2940,12),
  (2988,12), (3064,12), (3288,12), (3292,12), (420,13), (1124,13), (1132,13), (2040,13), (3080,13),
  (3756,13), (3848,13), (3992,13), (4012,13), (4060,13), (4296,13), (4312,13), (4316,13), (5068,13),
  (5976,13), (7196,13), (8060,13), (840,14), (1032,14), (2248,14), (2264,14), (2268,14), (2660,14),
  (3128,14), (3172,14), (3180,14), (4684,14), (5804,14), (7512,14), (7516,14), (7584,14), (8024,14),
  (8572,14), (8932,14), (9244,14), (10136,14), (10156,14), (10660,14), (12280,14), (13448,14), (14056,14),
  (14088,14), (14204,14), (14236,14), (14300,14), (14796,14), (15308,14), (15404,14), (1680,15), (1708,15),
  (1916,15), (3116,15), (4104,15), (4860,15), (5128,15), (5320,15), (5324,15), (6344,15), (6360,15),
  (6364,15), (6564,15), (6628,15), (6756,15), (8184,15), (8780,15), (9352,15), (9368,15), (10204,15),
  (10268,15), (11608,15), (11612,15), (12600,15), (15416,15), (15460,15), (15468,15), (16652,15), (17864,15),
  (18764,15), (18892,15), (20312,15), (20832,15), (20860,15), (21320,15), (21532,15), (23212,15), (23528,15),
  (23928,15), (24188,15), (25372,15), (25956,15), (26344,15), (26376,15), (26524,15), (27596,15), (28064,15),
  (28068,15), (29412,15), (29592,15), (30616,15), (30636,15), (30808,15), (31036,15), (31212,15), (31708,15)]

private def mergeCert (b : ℕ × ℕ) : Bool :=
  decide (shortcutStep^[b.2] b.1=shortcutStep^[b.2] (3*b.1+2) ∧
    shortcutSlope b.2 b.1=3*shortcutSlope b.2 (3*b.1+2))

private theorem extra_certified : extraPhases.all mergeCert=true := by decide +kernel

private theorem pair_extra (n r j : ℕ) (entry : (r,j)∈extraPhases) (phase : n%2^j=r) :
    shortcutStep^[j] n=shortcutStep^[j] (3*n+2) := by
  have check : mergeCert (r,j)=true := List.all_eq_true.mp extra_certified _ entry
  have verified :
      shortcutStep^[j] r=shortcutStep^[j] (3*r+2) ∧
        shortcutSlope j r=3*shortcutSlope j (3*r+2) := of_decide_eq_true check
  let v := n/2^j
  have shape : n=r+2^j*v := by
    have div := Nat.mod_add_div n (2^j)
    rw [phase] at div
    exact div.symm
  have axis : 2^j ∣ 3*2^j := by exact dvd_mul_left _ _
  have scale : 3*2^j/2^j=3 := by
    rw [Nat.mul_comm 3, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0<(2:ℕ)))]
  rw [shape,show 3*(r+2^j*v)+2=(3*r+2)+(3*2^j)*v by ring,
    along _ _ _ _ (dvd_refl _),along _ _ _ _ axis,
    Nat.div_self (Nat.pow_pos (by decide : 0<(2:ℕ))),scale,verified.1,verified.2]
  simp [Nat.mul_comm 3]

theorem pair_meets (n k m : ℕ) (form : n+1=2^k*m) (phase : (3^k*m)%4=3) :
    shortcutStep^[k+2] n=shortcutStep^[k+2] (3*n+2) := by
  obtain ⟨shift,partner⟩ := pair_iterate k n m form
  have finish : (shortcutStep^[k] n)%4=2 := by omega
  conv_lhs => rw [show k+2=2+k by omega,iterate_add_apply]
  conv_rhs => rw [show k+2=2+k by omega,iterate_add_apply,partner]
  exact pair_even _ finish

theorem pair_meets_extra (n k m r j : ℕ) (form : n+1=2^k*m)
    (entry : (r,j)∈extraPhases) (phase : (shortcutStep^[k] n)%2^j=r) :
    shortcutStep^[k+j] n=shortcutStep^[k+j] (3*n+2) := by
  obtain ⟨_,partner⟩ := pair_iterate k n m form
  conv_lhs => rw [Nat.add_comm k j,iterate_add_apply]
  conv_rhs => rw [Nat.add_comm k j,iterate_add_apply,partner]
  exact pair_extra _ _ _ entry phase

private theorem upper_at (z j : ℕ)
    (meet : shortcutStep^[j] (upperSeed z)=shortcutStep^[j] (3*upperSeed z+2)) :
    shortcutStep^[j+37] (9*caller z-1)=shortcutStep^[j+38] (9*helper z-1) := by
  conv_lhs => rw [iterate_add_apply,upper_prefix_caller]
  conv_rhs => rw [iterate_add_apply,upper_prefix_helper]
  exact meet

theorem upper (z k m : ℕ) (form : upperSeed z+1=2^k*m) (phase : (3^k*m)%4=3) :
    shortcutStep^[39+k] (9*caller z-1)=shortcutStep^[40+k] (9*helper z-1) := by
  rw [show 39+k=k+2+37 by omega,show 40+k=k+2+38 by omega]
  exact upper_at z (k+2) (pair_meets _ _ _ form phase)

theorem upper_extra (z k m r j : ℕ) (form : upperSeed z+1=2^k*m)
    (entry : (r,j)∈extraPhases) (phase : (shortcutStep^[k] (upperSeed z))%2^j=r) :
    shortcutStep^[k+j+37] (9*caller z-1)=shortcutStep^[k+j+38] (9*helper z-1) :=
  upper_at z (k+j) (pair_meets_extra _ _ _ _ _ form entry phase)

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

private theorem paid_at (z L i j : ℕ)
    (upperContact : shortcutStep^[i] (9*caller z-1)=shortcutStep^[j] (9*helper z-1)) :
    ∃ h, caller z=82+288*h ∧ Row314MiddleFootprints.Explicit h ∧
      Row314CommonRank.Paid (weight L) h := by
  obtain ⟨h,atRow,active⟩ := explicit z
  have unit : helper z%9=1 := chart_mod a0 aStep z _ _ (by decide +kernel) (by decide +kernel)
  have pos : 0<helper z := (by decide +kernel : 0<a0).trans_le (Nat.le_add_right a0 _)
  refine ⟨h,atRow,active,Or.inr (Or.inr (Or.inl ⟨helper z,pos,unit,?_,⟨20,21,?_⟩,⟨i,j,?_⟩⟩))⟩
  · change _<weight L (82+288*h)
    rw [←atRow]
    exact affordable z L
  · change shortcutStep^[20] (82+288*h)=_
    rw [←atRow]
    exact lower z
  change shortcutStep^[i] (9*(82+288*h)-1)=_
  rw [←atRow]
  exact upperContact

theorem paid (z L k m : ℕ) (form : upperSeed z+1=2^k*m) (phase : (3^k*m)%4=3) :
    ∃ h, caller z=82+288*h ∧ Row314MiddleFootprints.Explicit h ∧
      Row314CommonRank.Paid (weight L) h :=
  paid_at z L _ _ (upper z k m form phase)

theorem paid_extra (z L k m r j : ℕ) (form : upperSeed z+1=2^k*m)
    (entry : (r,j)∈extraPhases) (phase : (shortcutStep^[k] (upperSeed z))%2^j=r) :
    ∃ h, caller z=82+288*h ∧ Row314MiddleFootprints.Explicit h ∧
      Row314CommonRank.Paid (weight L) h :=
  paid_at z L _ _ (upper_extra z k m r j form entry phase)

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (z L k m : ℕ) (form : upperSeed z+1=2^k*m) (phase : (3^k*m)%4=3)
    (below : TriplingAgreementBelowWith (weight L) P (caller z)) : Q P (caller z) := by
  obtain ⟨h,row,_,receipt⟩ := paid z L k m form phase
  rw [row] at below ⊢
  exact Row314CommonRank.pay inv receipt below

#print axioms coordinates
#print axioms lower
#print axioms upper_prefix_caller
#print axioms upper_prefix_helper
#print axioms pair_meets
#print axioms pair_meets_extra
#print axioms upper
#print axioms kept
#print axioms explicit
#print axioms affordable
#print axioms paid
#print axioms paid_extra
#print axioms pay
end CollatzConjecture.SignedCycleUniformKept
