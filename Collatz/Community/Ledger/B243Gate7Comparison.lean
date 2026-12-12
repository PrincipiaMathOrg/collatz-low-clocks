import Collatz.Community.Ledger.SignedCycleSeventhWholeTransfer

/-! # The b243_193 gate-seven / gate-six companion-five progression (n-eb6f6aa76f)

Caller `C = 16861385728306+9393093476352j` (gate 7 of `Row314FootRank.b243_193`) and helper
`A = 26020656946+14495514624j` (gate 6) share the companion-six source `B = 2010034+1119744j`,
whose ordinal is `31 mod 81`, so outside `Selected`. Both are Foot and SixDonor, hence Kept'.
At `j = 22+64z`, i.e. `C = 223509442208050+601157982486528z`, `A = 344921978674+927712935936z`,
the caller has `v ≡ 2961 mod 4096` and `C ≡ 8498 mod 262144`; every low-donor gate and both
inherited Floor charts avoid that slice (or the progression itself), so `joint L C = 2^65 C`,
while the helper costs at most `2^65 A` and `A < C`. The straight contacts
`T^27 C = T^24 A`, `T^38 (9C-1) = T^35 (9A-1)` hold for all `z` (literal affine certificate),
giving `Row314CommonRank.Paid (joint L) h` with `Explicit' h`, at every `L`.
Template: `B243Gate4Comparisons`.
-/

namespace CollatzConjecture.B243Gate7Comparison
open Function
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates (Gate value Avoids)
open Row314FootInterior (Receipt)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314FootRank (b243_193 Foot)
open Row314MiddleFootprints (Allowed SixDonor)
open Row314TwoFamilyIndependentFootprints (CheapSix)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314ShieldFloor (joint Kept')
open Row314StratifiedPrice (Floor)
open private along upper_chart kept fiveLive from Collatz.Community.Ledger.SignedCycleSeventhWholeTransfer
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1300

abbrev caller (j : ℕ) := 16861385728306+9393093476352*j
abbrev helper (j : ℕ) := 26020656946+14495514624*j
abbrev source (j : ℕ) := 2010034+1119744*j

/-! ## Off the old Floor on the caller progression -/

abbrev modulus : ℕ := 262144
abbrev residue : ℕ := 8498
/-- The caller progression `j = 22+64z` itself. -/
abbrev pMod : ℕ := 601157982486528
abbrev pRes : ℕ := 223509442208050

private def good (a s : ℕ) : Bool :=
  decide (Avoids a s modulus residue) || decide (Avoids a s pMod pRes)

private def gateGood (g : Gate) : Bool := good g.form.constant g.form.slope

private theorem pick {a s n : ℕ} (ok : good a s=true) (phase : n%modulus=residue)
    (cell : n%pMod=pRes) : ∃ M r, Avoids a s M r ∧ n%M=r := by
  rcases Bool.or_eq_true_iff.mp ok with h|h
  · exact ⟨_,_,of_decide_eq_true h,phase⟩
  · exact ⟨_,_,of_decide_eq_true h,cell⟩

private theorem contra {a s t n : ℕ} (ok : good a s=true) (e : n=a+s*t) (phase : n%modulus=residue)
    (cell : n%pMod=pRes) : False := by
  obtain ⟨M,r,avoid,eq⟩ := pick ok phase cell
  subst e
  exact (avoids_at avoid t) eq

private theorem called_good {f gs} (book : Row314FootCallerCheap.Paired f gs) :
    gs.all gateGood=true := by
  cases book <;> decide +kernel

private theorem not_called {n : ℕ} (phase : n%modulus=residue) (cell : n%pMod=pRes) :
    ¬Row314FootCallerCheap.Called n := by
  rintro ⟨f,gs,book,g,gm,t,_,rfl⟩
  have hit : gateGood g=true := List.all_eq_true.mp (called_good book) _ gm
  obtain ⟨M,r,avoid,eq⟩ := pick hit phase cell
  exact (avoids_at avoid t) eq

private theorem interior_good {rs} (book : Row314JointInterior.PathData rs) :
    rs.all (fun r : Receipt => gateGood r.gate)=true := by
  cases book <;> decide +kernel

private theorem not_interior {n : ℕ} (phase : n%modulus=residue) (cell : n%pMod=pRes) :
    ¬Row314JointInterior.Donors n := by
  rintro ⟨rs,book,r,rm,hit⟩
  have checked : gateGood r.gate=true := List.all_eq_true.mp (interior_good book) _ rm
  obtain ⟨M,res,avoid,eq⟩ := pick checked phase cell
  let k := Nat.gcd r.gate.form.slope M
  have left : n%k=res%k := by
    rw [←eq,Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right ..)]
  have right : n%k=r.gate.form.constant%k := by
    have same := congrArg (fun x : ℕ => x%k) hit
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..),Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)] at same
    exact same
  exact avoid (right.symm.trans left)

private def virtualGood (a d : ℕ) (g : Gate) : Bool :=
  good (g.form.constant+g.form.slope*a) (g.form.slope*d)

private theorem virtual_good {gs a d} (use : Row314VirtualLocalRays.Used gs a d) :
    gs.all (virtualGood a d)=true := by
  cases use <;> decide +kernel

private theorem not_virtual {n : ℕ} (phase : n%modulus=residue) (cell : n%pMod=pRes) :
    ¬Row314VirtualLocalRays.Donors n := by
  rintro ⟨gs,a,d,use,g,gm,t,rfl⟩
  have checked : virtualGood a d g=true := List.all_eq_true.mp (virtual_good use) _ gm
  have form : value g.form (a+d*t)=g.form.constant+g.form.slope*a+g.form.slope*d*t := by
    unfold value
    ring
  rw [form] at phase cell
  exact contra (t:=t) checked (by ring) phase cell

private theorem not_direct {n : ℕ} (phase : n%modulus=residue) (cell : n%pMod=pRes) :
    ¬Row314DirectSupport.Donors n := by
  intro hit
  cases hit <;> exact contra (by decide +kernel) rfl phase cell

theorem not_low {n : ℕ} (phase : n%modulus=residue) (cell : n%pMod=pRes) : ¬LowDonors n := by
  rintro (called|interior|direct|virtual)
  · exact not_called phase cell called
  · exact not_interior phase cell interior
  · exact not_direct phase cell direct
  · exact not_virtual phase cell virtual

theorem not_floor {n : ℕ} (phase : n%modulus=residue) (cell : n%pMod=pRes) :
    ¬Floor LowDonors n := by
  rintro (low|⟨t,row,_⟩|⟨t,row,_⟩)
  · exact not_low phase cell low
  · change n=82+288*(127+288*t) at row
    exact contra (a:=36658) (s:=82944) (by decide +kernel) (by rw [row]; ring) phase cell
  · change n=82+288*(1007+1728*t) at row
    exact contra (a:=290098) (s:=497664) (by decide +kernel) (by rw [row]; ring) phase cell

/-! ## The two gates and their prices -/

private abbrev cGate : Gate := ⟨⟨16861385728306,9393093476352⟩,32,false⟩
private theorem cMem : cGate∈b243_193 := List.mem_iff_getElem.mpr ⟨7,by decide,rfl⟩
private abbrev aGate : Gate := ⟨⟨26020656946,14495514624⟩,29,true⟩
private theorem aMem : aGate∈b243_193 := List.mem_iff_getElem.mpr ⟨6,by decide,rfl⟩

private theorem cFoot (j : ℕ) : Foot (caller j) := by
  refine ⟨_,.of243_193,cGate,cMem,?_⟩
  change caller j%9393093476352=16861385728306%9393093476352
  exact Nat.add_mul_mod_self_left _ _ _

private theorem aFoot (j : ℕ) : Foot (helper j) := by
  refine ⟨_,.of243_193,aGate,aMem,?_⟩
  change helper j%14495514624=26020656946%14495514624
  exact Nat.add_mul_mod_self_left _ _ _

private theorem earlier (j : ℕ) : Row314ChooseSix.Earlier CheapSix (source j) := by
  have phase : (source j-946)/4608%81=31 := by unfold source; omega
  exact .inr (SignedCycleSeventhWholeTransfer.noSelected phase)

/-- Both gates are images of the same Earlier companion-six source, outside `Selected`. -/
theorem both_donors (j : ℕ) : SixDonor (caller j) ∧ SixDonor (helper j) :=
  ⟨⟨source j,earlier j,⟨⟨2010034,1119744⟩,b243_193,.b243_193,cGate,cMem,j,rfl,rfl⟩⟩,
    ⟨source j,earlier j,⟨⟨2010034,1119744⟩,b243_193,.b243_193,aGate,aMem,j,rfl,rfl⟩⟩⟩

private theorem named_off {v : ℕ} (phase : v%4096=2961) :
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

/-- The caller costs exactly `2^65 C` on the progression: it is live, unraised, Kept' and
misses every old Floor rule. -/
theorem caller_charged (z L : ℕ) : joint L (caller (22+64*z))=2^65*caller (22+64*z) := by
  have five : caller (22+64*z)%2304=2098 := by unfold caller; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (caller (22+64*z)) := by
    unfold Row314OwnThreeFourFive.Raised caller
    omega
  have off : ¬(2^22:ℕ)∣3*caller (22+64*z)-278 := by
    rintro ⟨k,eq⟩
    unfold caller at eq
    norm_num at eq
    omega
  have noFloor : ¬Floor LowDonors (caller (22+64*z)) :=
    not_floor (by unfold caller modulus residue; omega) (by unfold caller pMod pRes; omega)
  have bare : Row314MiddleRaise.Promoted (fun _ => True) (caller (22+64*z)) :=
    ⟨five,nr,.inl (cFoot _),noFloor,trivial⟩
  rw [show joint L (caller (22+64*z))=Row314ShieldFloor.price' Allowed (caller (22+64*z))*caller (22+64*z) from
    ThreeRow314Price.at_open314 (fiveLive five off) (by omega),
    Row314ShieldFloor.off (kept (cFoot _) (both_donors _).1).2,Row314MiddleRaise.old_middle bare] <;> rfl

/-- The helper costs at most `2^65 A` (ordinary companion-five, Middle price). -/
theorem helper_bounded (j L : ℕ) : joint L (helper j)≤2^65*helper j := by
  have five : helper j%2304=2098 := by unfold helper; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (helper j) := by
    unfold Row314OwnThreeFourFive.Raised helper
    omega
  have off : ¬(2^22:ℕ)∣3*helper j-278 := by
    rintro ⟨k,eq⟩
    unfold helper at eq
    norm_num at eq
    omega
  have active := kept (aFoot j) (both_donors j).2
  rw [show joint L (helper j)=Row314ShieldFloor.price' Allowed (helper j)*helper j from
    ThreeRow314Price.at_open314 (fiveLive five off) (by omega),Row314ShieldFloor.off active.2,
    Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega : helper j%4608≠946),
    Row314FlexiblePrice.at_not_one grade (by omega : helper j%576≠82)]
  exact Nat.mul_le_mul_right _ (Row314StratifiedPrice.at_middle grade five nr active.1 (.inl (aFoot j)))

/-- The current-rank comparison at every progression index where both straight contacts hold. -/
theorem paid_of_contacts (z L : ℕ)
    (left : Row314SmallerTransfers.Meets (caller (22+64*z)) (helper (22+64*z)))
    (right : Row314SmallerTransfers.Meets (9*caller (22+64*z)-1) (9*helper (22+64*z)-1)) :
    ∃ h, caller (22+64*z)=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧
      Row314CommonRank.Paid (joint L) h := by
  let v := (caller (22+64*z)-2098)/2304
  have form : caller (22+64*z)=82+288*(7+8*v) := by unfold v caller; omega
  have phase : v%4096=2961 := by unfold v caller; omega
  have off := named_off phase
  have protectedC := kept (cFoot (22+64*z)) (both_donors (22+64*z)).1
  have pos : 0<helper (22+64*z) := by unfold helper; omega
  have unit : helper (22+64*z)%9=1 := by unfold helper; omega
  have size : helper (22+64*z)<caller (22+64*z) := by unfold helper caller; omega
  refine ⟨7+8*v,form,⟨Or.inr ⟨by omega,?_⟩,off.1,off.2.1,off.2.2⟩,?_⟩
  · change Kept' (82+288*(7+8*v))
    rwa [←form]
  rw [form] at left right
  refine Or.inr (Or.inr (Or.inl ⟨helper (22+64*z),pos,unit,?_,left,right⟩))
  change _<joint L (82+288*(7+8*v))
  rw [←form,caller_charged z L]
  exact (helper_bounded _ L).trans_lt (Nat.mul_lt_mul_of_pos_left size (by decide))

/-! ## The literal affine contact certificate on `j = 22+64z`, clocks (27,24;38,35) -/

private def correct : Prop :=
  2^27∣9393093476352*64 ∧ 2^24∣14495514624*64 ∧
  2^38∣9*9393093476352*64 ∧ 2^35∣9*14495514624*64 ∧
  shortcutStep^[27] (caller 22)=shortcutStep^[24] (helper 22) ∧
  shortcutSlope 27 (caller 22)*((9393093476352*64)/2^27)=
    shortcutSlope 24 (helper 22)*((14495514624*64)/2^24) ∧
  shortcutStep^[38] (9*caller 22-1)=shortcutStep^[35] (9*helper 22-1) ∧
  shortcutSlope 38 (9*caller 22-1)*((9*9393093476352*64)/2^38)=
    shortcutSlope 35 (9*helper 22-1)*((9*14495514624*64)/2^35)

private instance : Decidable correct := by unfold correct; infer_instance

private theorem verified : correct := of_decide_eq_true (by decide +kernel)

/-- Both straight contacts on the whole progression:
`T^27 C = T^24 A` and `T^38 (9C-1) = T^35 (9A-1)` for every `z`. -/
theorem contacts (z : ℕ) :
    shortcutStep^[27] (caller (22+64*z))=shortcutStep^[24] (helper (22+64*z)) ∧
    shortcutStep^[38] (9*caller (22+64*z)-1)=shortcutStep^[35] (9*helper (22+64*z)-1) := by
  obtain ⟨lc,la,uc,ua,left,ls,right,rs⟩ := verified
  have cc : caller (22+64*z)=caller 22+(9393093476352*64)*z := by unfold caller; ring
  have aa : helper (22+64*z)=helper 22+(14495514624*64)*z := by unfold helper; ring
  have cPos : 0<caller 22 := by unfold caller; omega
  have aPos : 0<helper 22 := by unfold helper; omega
  have cu : 9*caller (22+64*z)-1=(9*caller 22-1)+(9*9393093476352*64)*z := by
    rw [cc]
    simpa only [Nat.mul_assoc] using upper_chart (caller 22) (9393093476352*64) z cPos
  have au : 9*helper (22+64*z)-1=(9*helper 22-1)+(9*14495514624*64)*z := by
    rw [aa]
    simpa only [Nat.mul_assoc] using upper_chart (helper 22) (14495514624*64) z aPos
  constructor
  · rw [cc,aa,along _ _ _ _ lc,along _ _ _ _ la,left,ls]
  · rw [cu,au,along _ _ _ _ uc,along _ _ _ _ ua,right,rs]

/-- The strongest b243_193 shared-source companion-five progression: for every `z`, the caller
`C = 223509442208050+601157982486528z` (gate 7 at `j = 22+64z`) is `82+288h` with
`Explicit' h` and `Row314CommonRank.Paid (joint L) h`, at every `L`, using the smaller gate-6
helper `A = 344921978674+927712935936z`. -/
theorem paid (z L : ℕ) :
    ∃ h, 223509442208050+601157982486528*z=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧
      Row314CommonRank.Paid (joint L) h := by
  have e : 223509442208050+601157982486528*z=caller (22+64*z) := by unfold caller; ring
  rw [e]
  exact paid_of_contacts z L ⟨27,24,(contacts z).1⟩ ⟨38,35,(contacts z).2⟩

#print axioms both_donors
#print axioms contacts
#print axioms paid
end CollatzConjecture.B243Gate7Comparison
