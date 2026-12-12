import Collatz.Community.Ledger.Row314ShieldFloorCuts
import Collatz.Community.Ledger.CofactoredEvenHelpers

namespace CollatzConjecture.Middle39551NoFloor
open ThreeHeightSixGateCertificates (Gate value Avoids)
open Row314FootInterior (Receipt)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxHeartbeats 16000000
set_option maxRecDepth 22000

abbrev modulus : ℕ := 21233664
abbrev residue : ℕ := 20827954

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
end CollatzConjecture.Middle39551NoFloor


namespace CollatzConjecture.Middle39551TierTransfer
open Function
open Row314FootRank (b6561_4974 b729_637 b81_28 Foot)
open ThreeHeightSixGateCertificates (Gate value)
open Row314FootOne (Ticket)
open ThreeRow224Price (Live)
open Row314MiddleFootprints (weight Kept)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors Checked)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 1300

def caller (z : ℕ) := 38941587289655856946+126214320739011526656*z
def helper (z : ℕ) := 1540170200420959186+4991874990165983232*z

theorem coordinates (z : ℕ) :
    (caller z=11390770+18874368*(2063199535457+6687075336192*z)) ∧
      (helper z=450514+746496*(2063199535457+6687075336192*z)) := by
  unfold caller helper
  constructor <;> ring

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


theorem lower (z : ℕ) : shortcutStep^[11] (caller z)=helper z := by
  unfold caller helper
  rw [along _ _ _ _ (by decide +kernel),
    show shortcutStep^[11] 38941587289655856946=1540170200420959186 by decide +kernel,
    show shortcutSlope 11 38941587289655856946*(126214320739011526656/2^11)=
      4991874990165983232 by decide +kernel]

theorem upper (z : ℕ) : shortcutStep^[20] (9*caller z-1)=shortcutStep^[9] (9*helper z-1) := by
  unfold caller helper
  rw [upper_chart _ _ _ (by decide +kernel),upper_chart _ _ _ (by decide +kernel),
    along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
    show shortcutStep^[20] (9*38941587289655856946-1)=
      shortcutStep^[9] (9*1540170200420959186-1) by decide +kernel,
    show shortcutSlope 20 (9*38941587289655856946-1)*((9*126214320739011526656)/2^20)=
      shortcutSlope 9 (9*1540170200420959186-1)*((9*4991874990165983232)/2^9) by decide +kernel]

private def gateC : Gate := ⟨⟨51665909554,29386561536⟩,11,false⟩
private def gateA : Gate := ⟨⟨565953490,301989888⟩,25,false⟩
private def ticketC : Ticket := ⟨⟨⟨2169263026,1207959552⟩,27,false⟩,0,1⟩
private def ticketA : Ticket := ⟨⟨⟨243681202,143327232⟩,16,true⟩,0,1⟩

private theorem gateC_mem : gateC∈b6561_4974 :=
  List.mem_iff_getElem.mpr ⟨14,by decide,rfl⟩
private theorem gateA_mem : gateA∈b729_637 :=
  List.mem_iff_getElem.mpr ⟨3,by decide,rfl⟩

private theorem has_foot (z : ℕ) : Foot (caller z) := by
  refine ⟨b6561_4974,.of6561_4974,gateC,gateC_mem,?_⟩
  exact chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem carried (z : ℕ) : Row314MiddleFootprints.SixDonor (caller z) := by
  have phase : caller z%7703510787293184=340259888811826 :=
    chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  let w := caller z/7703510787293184
  let j := 11577+262144*w
  let b := 53154226+30233088*j
  have raw := Nat.mod_add_div (caller z) 7703510787293184
  rw [phase] at raw
  change 340259888811826+7703510787293184*w=caller z at raw
  have form : caller z=51665909554+29386561536*j := by unfold j; omega
  have source : b=2169263026+1207959552*(288+6561*w) := by unfold b j; omega
  have cheap : CheapSix b := by
    apply Or.inl
    exact ⟨by unfold b j; omega,_,.breplace729_580,ticketC,
      List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩,288+6561*w,source⟩
  exact ⟨b,.inl cheap,⟨⟨53154226,30233088⟩,b6561_4974,.b6561_4974,gateC,gateC_mem,j,rfl,form⟩⟩

private theorem helper_shield (z : ℕ) : Shield (helper z) := by
  have phase : helper z%38654705664=9021670354 :=
    chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  let w := helper z/38654705664
  let j := 28+128*w
  let b := 6295474+3359232*j
  have raw := Nat.mod_add_div (helper z) 38654705664
  rw [phase] at raw
  change 9021670354+38654705664*w=helper z at raw
  have form : helper z=565953490+301989888*j := by unfold j; omega
  have large : 38654705664≤helper z := by unfold helper; omega
  have positive : 1≤w := by unfold w; omega
  have source : b=243681202+143327232*(3*w-1) := by unfold b j; omega
  have old : Row314RebookedFootprints.Shield (helper z) := by
    apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    have distinct : Row314RebookCompSix.seeds b729_637≠Row314RebookCompSix.seeds b81_28 := by decide +kernel
    refine ⟨by rw [form]; omega,b729_637,.of729_637,distinct,gateA,gateA_mem,?_⟩
    change helper z%301989888=263963602
    rw [form]
    omega
  have cheap : CheapSix b := by
    apply Or.inl
    exact ⟨by unfold b j; omega,_,.breplace243_170,ticketA,
      List.mem_iff_getElem.mpr ⟨7,by decide,rfl⟩,3*w-1,source⟩
  exact .seed old (.inr ⟨b,cheap,⟨⟨6295474,3359232⟩,b729_637,.b729_637,gateA,gateA_mem,j,rfl,form⟩⟩)

private theorem no_promotion (z : ℕ) : ¬Row314MiddleFootprints.Promoted (caller z) :=
  fun hit => hit.2.2.2.2 (.inl (carried z))

theorem kept (z : ℕ) : Kept (caller z) :=
  ⟨(Row314TwoFamilyIndependentFootprints.protected_five_iff _).mpr (.inr (.inl (has_foot z))),
    no_promotion z⟩

private theorem phase_at (z : ℕ) : ∃ v, caller z=2098+2304*v ∧ v%4096=847 := by
  have phase : caller z%9437184=1953586 :=
    chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  let w := caller z/9437184
  have raw := Nat.mod_add_div (caller z) 9437184
  rw [phase] at raw
  change 1953586+9437184*w=caller z at raw
  exact ⟨847+4096*w,by omega,by omega⟩

private theorem named_off {v : ℕ} (phase : v%4096=847) :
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


theorem explicit (z : ℕ) :
    ∃ h, caller z=82+288*h ∧ Row314MiddleFootprints.Explicit h := by
  obtain ⟨v,row,phase⟩ := phase_at z
  have form : caller z=82+288*(7+8*v) := by omega
  have off := named_off phase
  refine ⟨7+8*v,form,Or.inr ⟨by omega,?_⟩,off.1,off.2.1,off.2.2⟩
  change Kept (82+288*(7+8*v))
  rw [←form]
  exact kept z

private theorem caller_weight (z L : ℕ) : weight L (caller z)=2^65*caller z := by
  obtain ⟨v,form,phase⟩ := phase_at z
  have row : caller z%288=82 := by rw [form]; omega
  have atIndex : caller z/288=7+8*v := by rw [form];omega
  have five : caller z%2304=2098 := by rw [form];omega
  have seed : caller z%4194304=905010 :=
    chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have live : Live (caller z) := by
    apply ThreeRow224Price.live_of_cheap ?_ (.inr row)
    exact Or.inr (Or.inr ⟨row,by rw [atIndex];omega,by rw [atIndex];omega,
      off_seed seed (by decide) (by decide)⟩)
  have location : caller z%9437184=1953586 :=
    chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have ordinary : ¬Row314OwnThreeFourFive.Raised (caller z) := by
    unfold Row314OwnThreeFourFive.Raised
    omega
  have floorPhase : caller z%Middle39551NoFloor.modulus=Middle39551NoFloor.residue :=
    chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have noFloor := Middle39551NoFloor.not_floor floorPhase
  have bare : Row314MiddleRaise.Promoted (fun _ => True) (caller z) :=
    ⟨five,ordinary,.inl (has_foot z),noFloor,trivial⟩
  rw [show weight L (caller z)=Row314MiddleRaise.price Row314MiddleFootprints.Allowed (caller z)*caller z from
    ThreeRow314Price.at_open314 live row,
    Row314MiddleRaise.off (no_promotion z),Row314MiddleRaise.old_middle bare] <;> rfl

theorem affordable (z L : ℕ) : weight L (helper z)<weight L (caller z) := by
  have one : helper z%576=82 := chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have seed : helper z%4194304=3916754 := chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have live := live_one _ one (off_seed seed (by decide) (by decide))
  rw [price_shield one live (helper_shield z),caller_weight]
  have size : helper z<caller z := by unfold helper caller; omega
  exact (Nat.mul_lt_mul_of_pos_left size (by decide : 0<(2:ℕ)^30)).trans_le
    (Nat.mul_le_mul_right _ (by decide : (2:ℕ)^30≤2^65))

theorem paid (z L : ℕ) :
    ∃ h, caller z=82+288*h ∧ Row314MiddleFootprints.Explicit h ∧ Row314CommonRank.Paid (weight L) h := by
  obtain ⟨h,form,active⟩ := explicit z
  have unit : helper z%9=1 := chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have pos : 0<helper z := by unfold helper; omega
  refine ⟨h,form,active,Or.inr (Or.inr (Or.inl ⟨helper z,pos,unit,?_,⟨11,0,?_⟩,⟨20,9,?_⟩⟩))⟩
  · change _<weight L (82+288*h)
    rw [←form]
    exact affordable z L
  · change shortcutStep^[11] (82+288*h)=helper z
    rw [←form]
    exact lower z
  change shortcutStep^[20] (9*(82+288*h)-1)=_
  rw [←form]
  exact upper z

private theorem caller_unchanged (z L : ℕ) :
    Row314ShieldFloor.joint L (caller z)=weight L (caller z) := by
  refine Row314ShieldFloor.unchanged ?_ L
  intro removed
  obtain ⟨t,shape,foot,_⟩ := Row314ShieldFloor.kept_removed_iff.mp removed
  have phase : caller z%Middle39551NoFloor.modulus=Middle39551NoFloor.residue :=
    chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  apply Middle39551NoFloor.not_floor phase
  rw [shape]
  exact Row314Floor127PromotionAudit.previous_floor foot

private theorem helper_unchanged (z L : ℕ) :
    Row314ShieldFloor.joint L (helper z)=weight L (helper z) := by
  refine Row314ShieldFloor.unchanged ?_ L
  intro removed
  obtain ⟨t,shape,_,_⟩ := Row314ShieldFloor.kept_removed_iff.mp removed
  have feeClass : helper z%576=82 := chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  rw [shape,(Row314Floor127PromotionAudit.caller_residues t).2.1] at feeClass
  omega

theorem paid_successor (z L : ℕ) :
    ∃ h, caller z=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧
      Row314CommonRank.Paid (Row314ShieldFloor.joint L) h := by
  obtain ⟨v,row,phase⟩ := phase_at z
  have form : caller z=82+288*(7+8*v) := by omega
  have off := named_off phase
  have current : Row314ShieldFloor.Kept' (caller z) := by
    by_contra absent
    have hit : Row314ShieldFloor.Removed (caller z) := ⟨kept z,absent⟩
    obtain ⟨t,same,foot,_⟩ := Row314ShieldFloor.kept_removed_iff.mp hit
    have residue : caller z%Middle39551NoFloor.modulus=Middle39551NoFloor.residue :=
      chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    apply Middle39551NoFloor.not_floor residue
    rw [same]
    exact Row314Floor127PromotionAudit.previous_floor foot
  have unit : helper z%9=1 := chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have pos : 0<helper z := by unfold helper; omega
  refine ⟨7+8*v,form,⟨Or.inr ⟨by omega,?_⟩,off.1,off.2.1,off.2.2⟩,?_⟩
  · change Row314ShieldFloor.Kept' (82+288*(7+8*v))
    rw [←form]
    exact current
  refine Or.inr (Or.inr (Or.inl ⟨helper z,pos,unit,?_,⟨11,0,?_⟩,⟨20,9,?_⟩⟩))
  · change _<Row314ShieldFloor.joint L (82+288*(7+8*v))
    rw [←form,helper_unchanged,caller_unchanged]
    exact affordable z L
  · change shortcutStep^[11] (82+288*(7+8*v))=helper z
    rw [←form]
    exact lower z
  change shortcutStep^[20] (9*(82+288*(7+8*v))-1)=_
  rw [←form]
  exact upper z

#print axioms lower
#print axioms upper
#print axioms explicit
#print axioms affordable
#print axioms paid
#print axioms paid_successor
end CollatzConjecture.Middle39551TierTransfer
