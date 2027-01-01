import Collatz.Community.Ledger.Middle39551TierTransfer

namespace CollatzConjecture.Middle39551WholePhase
open Function
open ThreeRow224Price (Live)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314ShieldFloor (joint)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314StratifiedPrice (Floor)
open private along live_one named_off from Collatz.Community.Ledger.Middle39551TierTransfer
set_option exponentiation.threshold 1300
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

abbrev height (u : ℕ) := 39551+65536*(5+9*u)
abbrev caller (u : ℕ) := 11390770+18874368*(5+9*u)
abbrev helper (u : ℕ) := 450514+746496*(5+9*u)

private theorem phase_form (u : ℕ) : caller u=82+288*height u := by
  unfold caller height
  ring

private theorem lower (u : ℕ) : shortcutStep^[11] (caller u)=helper u := by
  have c : caller u=105762610+169869312*u := by unfold caller; ring
  have a : helper u=4182994+6718464*u := by unfold helper; ring
  rw [c,a]
  rw [along _ _ _ _ (by decide +kernel),
    show shortcutStep^[11] 105762610=4182994 by decide +kernel,
    show shortcutSlope 11 105762610*(169869312/2^11)=6718464 by decide +kernel]

private theorem upper (u : ℕ) :
    shortcutStep^[20] (9*caller u-1)=shortcutStep^[9] (9*helper u-1) := by
  have c : 9*caller u-1=951863489+1528823808*u := by unfold caller; omega
  have a : 9*helper u-1=37646945+60466176*u := by unfold helper; omega
  rw [c,a,along _ _ _ _ (by decide +kernel),
    along _ _ _ _ (by decide +kernel),
    show shortcutStep^[20] 951863489=shortcutStep^[9] 37646945 by decide +kernel,
    show shortcutSlope 20 951863489*(1528823808/2^20)=
      shortcutSlope 9 37646945*(60466176/2^9) by decide +kernel]

private theorem real (u : ℕ) : Live (caller u) ∧ Live (helper u) := by
  have cOff : ¬ (2^22 : ℕ) ∣ 3*caller u-278 := by
    rintro ⟨k,eq⟩
    unfold caller at eq
    norm_num at eq
    omega
  have aOff : ¬ (2^22 : ℕ) ∣ 3*helper u-278 := by
    rintro ⟨k,eq⟩
    unfold helper at eq
    norm_num at eq
    omega
  have cAt : caller u/288=height u := by rw [phase_form]; omega
  have cRow : caller u%288=82 := by rw [phase_form]; omega
  have aRow : helper u%576=82 := by unfold helper; omega
  refine ⟨ThreeRow224Price.live_of_cheap (.inr (.inr ⟨cRow,?_,?_,cOff⟩)) (.inr cRow),
    live_one _ aRow aOff⟩
  · rw [cAt]
    unfold height
    omega
  · rw [cAt]
    unfold height
    omega

/-- Both ordinary contacts apply to the entire ternary phase. Only the actual
Shield membership of the helper is needed to obtain the strict comparison. -/
theorem paid_of_shield (u L : ℕ) (held : Shield (helper u)) :
    Row314CommonRank.Paid (joint L) (height u) := by
  have cRow : caller u%288=82 := by rw [phase_form]; omega
  have cFive : caller u%2304=2098 := by rw [phase_form]; unfold height; omega
  have cOrd : ¬Row314OwnThreeFourFive.Raised (caller u) := by
    unfold Row314OwnThreeFourFive.Raised caller
    omega
  have cFloor : ¬Floor LowDonors (caller u) := Middle39551NoFloor.not_floor (by
    unfold caller Middle39551NoFloor.modulus Middle39551NoFloor.residue
    omega)
  have cLive := (real u).1
  have cWeight : 2^65*caller u≤joint L (caller u) := by
    rw [show joint L (caller u) = Row314ShieldFloor.price' Row314MiddleFootprints.Allowed (caller u)*caller u from
      ThreeRow314Price.at_open314 cLive cRow]
    apply Nat.mul_le_mul_right
    calc
      2^65 ≤ Row314StratifiedPrice.price LowDonors Row314TwoFamilyIndependentFootprints.Donors grade (caller u) :=
        Row314RebookedCrossedCells1533Fees.stratified_ge grade cFive cOrd cFloor
      _ = Row314MiddleRaise.old (caller u) := by
        rw [Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega : caller u%4608≠946),
          Row314FlexiblePrice.at_not_one grade (by omega : caller u%576≠82)]
      _ ≤ _ := Row314ShieldFloor.old_le Row314MiddleFootprints.Allowed (caller u)
  have aRow : helper u%576=82 := by unfold helper; omega
  have aLive := (real u).2
  have aWeight : joint L (helper u)=2^30*helper u := by
    have row : helper u%288=82 := by omega
    rw [show joint L (helper u) = Row314ShieldFloor.price' Row314MiddleFootprints.Allowed (helper u)*helper u from
      ThreeRow314Price.at_open314 aLive row]
    rw [Row314ShieldFloor.non_five (by omega : helper u%2304≠2098),Row314MiddleRaise.old,
      Row314TwoFamilyPrice.off_six grade (by omega : helper u%4608≠946),
      Row314FlexiblePrice.at_low grade aRow held] <;> rfl
  have unit : helper u%9=1 := by unfold helper; omega
  have pos : 0<helper u := by unfold helper; omega
  have strict : (2:ℕ)^30*helper u<2^65*caller u := by
    have phys : helper u<caller u := by unfold helper caller; omega
    exact (Nat.mul_lt_mul_of_pos_left phys (by decide : 0<(2:ℕ)^30)).trans_le
      (Nat.mul_le_mul_right _ (by decide : (2:ℕ)^30≤2^65))
  refine Or.inr (Or.inr (Or.inl ⟨helper u,pos,unit,?_,⟨11,0,?_⟩,⟨20,9,?_⟩⟩))
  · change _<joint L (82+288*height u)
    rw [←phase_form,aWeight]
    exact strict.trans_le cWeight
  · change shortcutStep^[11] (82+288*height u)=helper u
    rw [←phase_form]
    exact lower u
  change shortcutStep^[20] (9*(82+288*height u)-1)=_
  rw [←phase_form]
  exact upper u

open Row314TwoFamilyIndependentFootprints (CheapSix)
open Row314FootRank (b6561_4974 b729_637 b81_28)
open ThreeHeightSixGateCertificates (Gate)
open Row314FootOne (Ticket)

abbrev protectedPhase (w : ℕ) := 2003068+45349632*w
abbrev shieldPhase (w : ℕ) := 2859029884+5804752896*w
abbrev carryBuyer (w : ℕ) := 213666426690994+433811768034816*w

private def callerGate : Gate := ⟨⟨51665909554,29386561536⟩,11,false⟩
private def callerTicket : Ticket := ⟨⟨⟨2169263026,1207959552⟩,27,false⟩,0,1⟩
private def helperGate : Gate := ⟨⟨565953490,301989888⟩,25,false⟩

private theorem phase_kept (w : ℕ) : Row314ShieldFloor.Kept' (caller (protectedPhase w)) := by
  let j := 11577+262144*w
  let b := 53154226+30233088*j
  have form : caller (protectedPhase w)=51665909554+29386561536*j := by
    unfold caller protectedPhase j
    omega
  have mem : callerGate ∈ b6561_4974 := List.mem_iff_getElem.mpr ⟨14,by decide,rfl⟩
  have foot : Row314FootRank.Foot (caller (protectedPhase w)) := by
    refine ⟨_,.of6561_4974,callerGate,mem,?_⟩
    change caller (protectedPhase w)%29386561536=51665909554%29386561536
    rw [form]
    exact Nat.add_mul_mod_self_left _ _ _
  have cheap : CheapSix b := by
    apply Or.inl
    refine ⟨by unfold b j; omega,_,.breplace729_580,callerTicket,
      List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩,288+6561*w,?_⟩
    change b=2169263026+1207959552*(288+6561*w)
    unfold b j
    omega
  have protectedSix : Row314MiddleFootprints.SixDonor (caller (protectedPhase w)) :=
    ⟨b,.inl cheap,⟨⟨53154226,30233088⟩,b6561_4974,.b6561_4974,callerGate,mem,j,rfl,form⟩⟩
  have noFloor : ¬Floor LowDonors (caller (protectedPhase w)) := Middle39551NoFloor.not_floor (by
    unfold caller protectedPhase Middle39551NoFloor.modulus Middle39551NoFloor.residue
    omega)
  have old : Row314MiddleFootprints.Kept (caller (protectedPhase w)) :=
    ⟨(Row314TwoFamilyIndependentFootprints.protected_five_iff _).mpr (.inr (.inl foot)),
      fun hit => hit.2.2.2.2 (.inl protectedSix)⟩
  by_contra absent
  obtain ⟨t,same,right,_⟩ := Row314ShieldFloor.kept_removed_iff.mp ⟨old,absent⟩
  apply noFloor
  rw [same]
  exact Row314Floor127PromotionAudit.previous_floor right

private theorem shield_from_carry (w : ℕ) (cheap : CheapSix (carryBuyer w)) :
    Shield (helper (shieldPhase w)) := by
  let j := 63605735+129140163*w
  have form : helper (shieldPhase w)=565953490+301989888*j := by unfold helper shieldPhase j; omega
  have mem : helperGate ∈ b729_637 := List.mem_iff_getElem.mpr ⟨3,by decide,rfl⟩
  have old : Row314RebookedFootprints.Shield (helper (shieldPhase w)) := by
    apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    have distinct : Row314RebookCompSix.seeds b729_637≠Row314RebookCompSix.seeds b81_28 := by decide +kernel
    refine ⟨by rw [form]; omega,_,.of729_637,distinct,helperGate,mem,?_⟩
    change helper (shieldPhase w)%301989888=565953490%301989888
    rw [form]
    exact Nat.add_mul_mod_self_left _ _ _
  have buyer : carryBuyer w=6295474+3359232*j := by unfold carryBuyer j; omega
  exact .seed old (.inr ⟨carryBuyer w,cheap,
    ⟨⟨6295474,3359232⟩,b729_637,.b729_637,helperGate,mem,j,buyer,form⟩⟩)

theorem active_and_paid_of_cheap (w L : ℕ) (cheap : CheapSix (carryBuyer w)) :
    Row314ShieldFloor.Explicit' (height (shieldPhase w)) ∧
      Row314CommonRank.Paid (joint L) (height (shieldPhase w)) := by
  have phase : shieldPhase w=protectedPhase (63+128*w) := by unfold shieldPhase protectedPhase; omega
  have active := phase_kept (63+128*w)
  rw [←phase,phase_form] at active
  let v := 4943+8192*(5+9*shieldPhase w)
  have hv : height (shieldPhase w)=7+8*v := by unfold height v; omega
  have residue : v%4096=847 := by unfold v; omega
  have off := named_off residue
  refine ⟨?_,paid_of_shield _ L (shield_from_carry w cheap)⟩
  rw [hv] at active ⊢
  exact ⟨Or.inr ⟨by omega,active⟩,off.1,off.2.1,off.2.2⟩

#print axioms active_and_paid_of_cheap

#print axioms paid_of_shield
end CollatzConjecture.Middle39551WholePhase
