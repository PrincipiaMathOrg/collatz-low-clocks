import Collatz.Community.Ledger.Row314ShieldFloorCuts
import Collatz.Community.Ledger.CofactoredEvenHelpers
import Collatz.Community.Ledger.RationalCompanionFivePayment

namespace CollatzConjecture.SignedCycleSeventhNoFloor
open ThreeHeightSixGateCertificates (Gate value Avoids)
open Row314FootInterior (Receipt)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxHeartbeats 16000000
set_option maxRecDepth 22000

abbrev modulus : ℕ := 28311552
abbrev residue : ℕ := 21814066

private def gateAvoid (g : Gate) : Bool :=
  decide (Avoids g.form.constant g.form.slope modulus residue)

private theorem called_avoid {f gs} (book : Row314FootCallerCheap.Paired f gs) :
    gs.all gateAvoid=true := by
  cases book <;> decide +kernel

private theorem not_called {n : ℕ} (phase : n%modulus=residue) :
    ¬Row314FootCallerCheap.Called n := by
  rintro ⟨f,gs,book,g,mem,t,_,rfl⟩
  have hit : gateAvoid g=true := List.all_eq_true.mp (called_avoid book) _ mem
  have avoid : Avoids g.form.constant g.form.slope modulus residue := of_decide_eq_true hit
  exact (avoids_at avoid t) phase

private theorem interior_avoid {rs} (book : Row314JointInterior.PathData rs) :
    rs.all (fun r : Receipt => gateAvoid r.gate)=true := by
  cases book <;> decide +kernel

private theorem not_interior {n : ℕ} (phase : n%modulus=residue) :
    ¬Row314JointInterior.Donors n := by
  rintro ⟨rs,book,r,mem,hit⟩
  have checked : gateAvoid r.gate=true := List.all_eq_true.mp (interior_avoid book) _ mem
  have avoid : Avoids r.gate.form.constant r.gate.form.slope modulus residue :=
    of_decide_eq_true checked
  let k := Nat.gcd r.gate.form.slope modulus
  have left : n%k=residue%k := by
    rw [←phase,Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right ..)]
  have right : n%k=r.gate.form.constant%k := by
    have same := congrArg (fun x : ℕ => x%k) hit
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..),Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)] at same
    exact same
  exact avoid (right.symm.trans left)

private def virtualAvoid (a d : ℕ) (g : Gate) : Bool :=
  decide (Avoids (g.form.constant+g.form.slope*a) (g.form.slope*d) modulus residue)

private theorem virtual_avoid {gs a d} (use : Row314VirtualLocalRays.Used gs a d) :
    gs.all (virtualAvoid a d)=true := by
  cases use <;> decide +kernel

private theorem not_virtual {n : ℕ} (phase : n%modulus=residue) :
    ¬Row314VirtualLocalRays.Donors n := by
  rintro ⟨gs,a,d,use,g,mem,t,rfl⟩
  have checked : virtualAvoid a d g=true := List.all_eq_true.mp (virtual_avoid use) _ mem
  have avoid : Avoids (g.form.constant+g.form.slope*a) (g.form.slope*d) modulus residue :=
    of_decide_eq_true checked
  have form : value g.form (a+d*t)=g.form.constant+g.form.slope*a+g.form.slope*d*t := by
    unfold value
    ring
  rw [form] at phase
  exact (avoids_at avoid t) phase

private theorem not_direct {n : ℕ} (phase : n%modulus=residue) :
    ¬Row314DirectSupport.Donors n := by
  intro hit
  cases hit <;> exact (avoids_at (by decide +kernel) _) phase

theorem not_low {n : ℕ} (phase : n%modulus=residue) :
    ¬LowDonors n := by
  rintro (called|interior|direct|virtual)
  · exact not_called phase called
  · exact not_interior phase interior
  · exact not_direct phase direct
  · exact not_virtual phase virtual

/-- This complete modular slice is disjoint from the two exceptional Floor
charts as well as the finite low-donor books. -/
theorem not_floor {n : ℕ} (phase : n%modulus=residue) : ¬Floor LowDonors n := by
  rintro (low|⟨t,row,_⟩|⟨t,row,_⟩)
  · exact not_low phase low
  · change n=82+288*(127+288*t) at row
    have form : n=36658+82944*t := by rw [row]; ring
    rw [form] at phase
    exact (avoids_at (by decide +kernel) t) phase
  · change n=82+288*(1007+1728*t) at row
    have form : n=290098+497664*t := by rw [row]; ring
    rw [form] at phase
    exact (avoids_at (by decide +kernel) t) phase

#print axioms not_low
#print axioms not_floor
end CollatzConjecture.SignedCycleSeventhNoFloor

namespace CollatzConjecture.SignedCycleSeventhWholeTransfer
open Function
open Row314SixWithoutFive
open Row314TwoFamilyIndependentFootprints (CheapSix Checked)
open Row314FootRank (b243_112 Foot)
open ThreeHeightSixGateCertificates (Gate value)
open ThreeRow224Price (Live)
open Row314MiddleFootprints (Allowed SixDonor)
open Row314ShieldFloor (joint Kept')
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)
open Row314OwnOneFullGradeTable (grade)
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1300

private theorem noPart0 {v : ℕ} (off : v%81=31) (hit : Part0 v) : False := by
  cases hit <;> omega

private theorem noPart1 {v : ℕ} (off : v%81=31) (hit : Part1 v) : False := by
  cases hit <;> omega

private theorem noPart2 {v : ℕ} (off : v%81=31) (hit : Part2 v) : False := by
  cases hit <;> omega

private theorem noPart3 {v : ℕ} (off : v%81=31) (hit : Part3 v) : False := by
  cases hit <;> omega

private theorem noPart4 {v : ℕ} (off : v%81=31) (hit : Part4 v) : False := by
  cases hit <;> omega

private theorem noPart5 {v : ℕ} (off : v%81=31) (hit : Part5 v) : False := by
  cases hit <;> omega

private theorem noPart6 {v : ℕ} (off : v%81=31) (hit : Part6 v) : False := by
  cases hit <;> omega

private theorem noPart7 {v : ℕ} (off : v%81=31) (hit : Part7 v) : False := by
  cases hit <;> omega

private theorem noPart8 {v : ℕ} (off : v%81=31) (hit : Part8 v) : False := by
  cases hit <;> omega

private theorem noPart9 {v : ℕ} (off : v%81=31) (hit : Part9 v) : False := by
  cases hit <;> omega

private theorem noPart10 {v : ℕ} (off : v%81=31) (hit : Part10 v) : False := by
  cases hit <;> omega

private theorem noPart11 {v : ℕ} (off : v%81=31) (hit : Part11 v) : False := by
  cases hit <;> omega

private theorem noPart12 {v : ℕ} (off : v%81=31) (hit : Part12 v) : False := by
  cases hit <;> omega

private theorem noPart13 {v : ℕ} (off : v%81=31) (hit : Part13 v) : False := by
  cases hit <;> omega

private theorem noPart14 {v : ℕ} (off : v%81=31) (hit : Part14 v) : False := by
  cases hit <;> omega

private theorem noPart15 {v : ℕ} (off : v%81=31) (hit : Part15 v) : False := by
  cases hit <;> omega

private theorem noPart16 {v : ℕ} (off : v%81=31) (hit : Part16 v) : False := by
  cases hit <;> omega

private theorem noPart17 {v : ℕ} (off : v%81=31) (hit : Part17 v) : False := by
  cases hit <;> omega

private theorem noPart18 {v : ℕ} (off : v%81=31) (hit : Part18 v) : False := by
  cases hit <;> omega

private theorem noPart19 {v : ℕ} (off : v%81=31) (hit : Part19 v) : False := by
  cases hit <;> omega

private theorem noPart20 {v : ℕ} (off : v%81=31) (hit : Part20 v) : False := by
  cases hit <;> omega

private theorem noPart21 {v : ℕ} (off : v%81=31) (hit : Part21 v) : False := by
  cases hit <;> omega

private theorem noPart22 {v : ℕ} (off : v%81=31) (hit : Part22 v) : False := by
  cases hit <;> omega

private theorem noPart23 {v : ℕ} (off : v%81=31) (hit : Part23 v) : False := by
  cases hit <;> omega

private theorem noPart24 {v : ℕ} (off : v%81=31) (hit : Part24 v) : False := by
  cases hit <;> omega

private theorem noPart25 {v : ℕ} (off : v%81=31) (hit : Part25 v) : False := by
  cases hit <;> omega

private theorem noPart26 {v : ℕ} (off : v%81=31) (hit : Part26 v) : False := by
  cases hit <;> omega

private theorem noPart27 {v : ℕ} (off : v%81=31) (hit : Part27 v) : False := by
  cases hit <;> omega

private theorem noPart28 {v : ℕ} (off : v%81=31) (hit : Part28 v) : False := by
  cases hit <;> omega

private theorem noPart29 {v : ℕ} (off : v%81=31) (hit : Part29 v) : False := by
  cases hit <;> omega

private theorem noPart30 {v : ℕ} (off : v%81=31) (hit : Part30 v) : False := by
  cases hit <;> omega

private theorem noPart31 {v : ℕ} (off : v%81=31) (hit : Part31 v) : False := by
  cases hit <;> omega

private theorem noPart32 {v : ℕ} (off : v%81=31) (hit : Part32 v) : False := by
  cases hit <;> omega

private theorem noPart33 {v : ℕ} (off : v%81=31) (hit : Part33 v) : False := by
  cases hit <;> omega

private theorem noPart34 {v : ℕ} (off : v%81=31) (hit : Part34 v) : False := by
  cases hit <;> omega

private theorem noPart35 {v : ℕ} (off : v%81=31) (hit : Part35 v) : False := by
  cases hit <;> omega

theorem noSelected {v : ℕ} (off : v%81=31) : ¬Selected v := by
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


private theorem named_off {v : ℕ} (phase : v%4096=1275) :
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

private theorem off_seed {n r : ℕ} (phase : n%4194304=r) (large : 278≤3*r)
    (outside : (3*r-278)%4194304≠0) : ¬ (2^22 : ℕ)∣3*n-278 := by
  rintro ⟨k,hk⟩
  have raw := Nat.mod_add_div n 4194304
  rw [phase] at raw
  change 3*n-278=4194304*k at hk
  exact outside (by omega)

def caller (z : ℕ) := 111893768643529202482+140079962809731907584*z
def helper (z : ℕ) := 74595845762352801586+93386641873154605056*z
def source (z : ℕ) := 737580994476388786+923378661099307008*z
private abbrev slot (z : ℕ) := 658705020500+824633720832*z
private abbrev cGate : Gate := ⟨⟨248306482,169869312⟩,21,true⟩
private abbrev aGate : Gate := ⟨⟨165537586,113246208⟩,22,false⟩

private theorem cShape (z : ℕ) : caller z=248306482+169869312*slot z := by unfold caller slot; omega
private theorem aShape (z : ℕ) : helper z=165537586+113246208*slot z := by unfold helper slot; omega
private theorem sourceShape (z : ℕ) : source z=1636786+1119744*slot z := by unfold source slot; omega
private theorem cMem : cGate∈b243_112 := List.mem_iff_getElem.mpr ⟨22,by decide,rfl⟩
private theorem aMem : aGate∈b243_112 := List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩

private theorem cFoot (z : ℕ) : Foot (caller z) := by
  refine ⟨_,.of243_112,cGate,cMem,?_⟩
  change caller z%169869312=248306482%169869312
  rw [cShape]
  exact Nat.add_mul_mod_self_left _ _ _

private theorem aFoot (z : ℕ) : Foot (helper z) := by
  refine ⟨_,.of243_112,aGate,aMem,?_⟩
  change helper z%113246208=165537586%113246208
  rw [aShape]
  exact Nat.add_mul_mod_self_left _ _ _

private theorem earlier (z : ℕ) : Row314ChooseSix.Earlier CheapSix (source z) := by
  have phase : (source z-946)/4608%81=31 := by unfold source; omega
  exact Or.inr (noSelected phase)

theorem shared_donor (z : ℕ) : SixDonor (caller z) ∧ SixDonor (helper z) := by
  refine ⟨⟨source z,earlier z,?_⟩,⟨source z,earlier z,?_⟩⟩
  · exact ⟨⟨1636786,1119744⟩,b243_112,.b243_112,cGate,cMem,slot z,sourceShape z,cShape z⟩
  · exact ⟨⟨1636786,1119744⟩,b243_112,.b243_112,aGate,aMem,slot z,sourceShape z,aShape z⟩

private theorem kept {n : ℕ} (foot : Foot n) (six : SixDonor n) : Kept' n :=
  ⟨(Row314TwoFamilyIndependentFootprints.protected_five_iff n).mpr (.inr (.inl foot)),
    fun promoted => promoted.2.2.2.2 (.inl six)⟩

private theorem fiveLive {n : ℕ} (five : n%2304=2098) (off : ¬ (2^22:ℕ)∣3*n-278) : Live n := by
  have row : n%288=82 := by omega
  have cls : (n/288)%8=7 := by omega
  exact ThreeRow224Price.live_of_cheap (.inr (.inr ⟨row,by omega,by omega,off⟩)) (.inr row)

private theorem caller_weight (z L : ℕ) : joint L (caller z)=2^65*caller z := by
  have five : caller z%2304=2098 := by unfold caller; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (caller z) := by
    unfold Row314OwnThreeFourFive.Raised caller
    omega
  have off : ¬(2^22:ℕ)∣3*caller z-278 := off_seed
    (chart_mod _ _ _ _ 842546 (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
  have noFloor : ¬Floor LowDonors (caller z) := SignedCycleSeventhNoFloor.not_floor
    (chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel))
  have bare : Row314MiddleRaise.Promoted (fun _ => True) (caller z) :=
    ⟨five,nr,.inl (cFoot z),noFloor,trivial⟩
  rw [show joint L (caller z)=Row314ShieldFloor.price' Allowed (caller z)*caller z from
    ThreeRow314Price.at_open314 (fiveLive five off) (by omega),
    Row314ShieldFloor.off (kept (cFoot z) (shared_donor z).1).2,Row314MiddleRaise.old_middle bare] <;> rfl

private theorem helper_weight (z L : ℕ) : joint L (helper z)≤2^65*helper z := by
  have five : helper z%2304=2098 := by unfold helper; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (helper z) := by
    unfold Row314OwnThreeFourFive.Raised helper
    omega
  have off : ¬(2^22:ℕ)∣3*helper z-278 := off_seed
    (chart_mod _ _ _ _ 1959730 (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
  have active := kept (aFoot z) (shared_donor z).2
  rw [show joint L (helper z)=Row314ShieldFloor.price' Allowed (helper z)*helper z from
    ThreeRow314Price.at_open314 (fiveLive five off) (by omega),Row314ShieldFloor.off active.2,
    Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega : helper z%4608≠946),
    Row314FlexiblePrice.at_not_one grade (by omega : helper z%576≠82)]
  exact Nat.mul_le_mul_right _ (Row314StratifiedPrice.at_middle grade five nr active.1 (.inl (aFoot z)))

theorem lower (z : ℕ) : shortcutStep^[43] (caller z)=shortcutStep^[44] (helper z) := by
  unfold caller helper
  rw [along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
    show shortcutStep^[43] 111893768643529202482=shortcutStep^[44] 74595845762352801586 by decide +kernel,
    show shortcutSlope 43 111893768643529202482*(140079962809731907584/2^43)=
      shortcutSlope 44 74595845762352801586*(93386641873154605056/2^44) by decide +kernel]

theorem upper (z : ℕ) : shortcutStep^[57] (9*caller z-1)=shortcutStep^[58] (9*helper z-1) := by
  unfold caller helper
  rw [upper_chart _ _ _ (by decide +kernel),upper_chart _ _ _ (by decide +kernel),
    along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
    show shortcutStep^[57] (9*111893768643529202482-1)=
      shortcutStep^[58] (9*74595845762352801586-1) by decide +kernel,
    show shortcutSlope 57 (9*111893768643529202482-1)*((9*140079962809731907584)/2^57)=
      shortcutSlope 58 (9*74595845762352801586-1)*((9*93386641873154605056)/2^58) by decide +kernel]

theorem paid_joint (z L : ℕ) :
    ∃ h, caller z=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧ Row314CommonRank.Paid (joint L) h := by
  let v := (caller z-2098)/2304
  have form : caller z=82+288*(7+8*v) := by unfold v caller; omega
  have phase : v%4096=1275 := by unfold v caller; omega
  have off := named_off phase
  have protectedC := kept (cFoot z) (shared_donor z).1
  have pos : 0<helper z := by unfold helper; omega
  have unit : helper z%9=1 := by unfold helper; omega
  have size : helper z<caller z := by unfold helper caller; omega
  refine ⟨7+8*v,form,⟨Or.inr ⟨by omega,?_⟩,off.1,off.2.1,off.2.2⟩,?_⟩
  · change Kept' (82+288*(7+8*v))
    rwa [←form]
  refine Or.inr (Or.inr (Or.inl ⟨helper z,pos,unit,?_,⟨43,44,?_⟩,⟨57,58,?_⟩⟩))
  · change _<joint L (82+288*(7+8*v))
    rw [←form,caller_weight]
    exact (helper_weight z L).trans_lt (Nat.mul_lt_mul_of_pos_left size (by decide))
  · change shortcutStep^[43] (82+288*(7+8*v))=_
    rw [←form]
    exact lower z
  change shortcutStep^[57] (9*(82+288*(7+8*v))-1)=_
  rw [←form]
  exact upper z

private theorem shifted_div (x d y m : ℕ) (good : d ≤ x) (pm : 0 < m) :
    (x+m*y-d)/m=(x-d)/m+y := by
  rw [show x+m*y-d=x-d+m*y by omega,Nat.add_mul_div_left _ _ pm]

theorem coordinates (z : ℕ) :
    caller z=(2^59*(103155221+129140163*z)-106064994286)/531441 ∧
      helper z=(2^60*(103155221+129140163*z)-212239465418)/1594323 := by
  have c : (2:ℕ)^59*129140163=531441*140079962809731907584 := by decide +kernel
  have a : (2:ℕ)^60*129140163=1594323*93386641873154605056 := by decide +kernel
  constructor
  · conv_rhs => rw [mul_add,←mul_assoc,c,mul_assoc]
    rw [shifted_div _ _ _ _ (by decide +kernel) (by decide)]
    rfl
  · conv_rhs => rw [mul_add,←mul_assoc,a,mul_assoc]
    rw [shifted_div _ _ _ _ (by decide +kernel) (by decide)]
    rfl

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

theorem literal_multiplier (t : ℕ) :
    ∃ z : ℕ, 2^(853+4374*(17999+19683*t)+7)=2^25*(103155221+129140163*z) := by
  let e := 78728461+86093442*t
  have remainder : (2:ℕ)^e%129140163=103155221 :=
    modular (by decide +kernel : Nat.powMod 2 78728461 129140163=103155221)
      (by decide +kernel : Nat.powMod 2 86093442 129140163=1) t
  let z := (2:ℕ)^e/129140163
  have raw := Nat.mod_add_div ((2:ℕ)^e) 129140163
  rw [remainder] at raw
  have power : 853+4374*(17999+19683*t)+7=25+e := by unfold e; omega
  refine ⟨z,?_⟩
  rw [power,pow_add,show 103155221+129140163*z=(2:ℕ)^e from raw]

#print axioms literal_multiplier
#print axioms coordinates

#print axioms noSelected
#print axioms shared_donor
#print axioms paid_joint
end CollatzConjecture.SignedCycleSeventhWholeTransfer
