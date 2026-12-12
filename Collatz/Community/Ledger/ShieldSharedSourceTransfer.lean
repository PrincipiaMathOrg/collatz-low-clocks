import Collatz.Community.Ledger.EvenWordCurrentTransfer
import Collatz.Community.Ledger.SignedCycleSuccessorSix

namespace CollatzConjecture.ShieldSharedSourceTransfer
open Function
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Checked)
open Row314FootRank (b81_69 b81_28)
open ThreeHeightSixGateCertificates (Gate value)
open Row314FootOne (Ticket)
open Row314MiddleFootprints (weight)
open Row314ShieldFloor (joint)
open private along upper_chart chart_mod shield_of_carry from Collatz.Community.Ledger.SignedCycleSuccessorSix
open private off_seed live_one price_shield from Collatz.Community.Ledger.EvenWordCurrentTransfer
set_option maxRecDepth 18000
set_option maxHeartbeats 11000000
set_option exponentiation.threshold 1300

private theorem no_mod {h b a : ℕ} (phase : h%1296=730)
    (off : a % Nat.gcd 1296 b ≠ 730 % Nat.gcd 1296 b)
    (hit : h%b=a) : False := by
  let g := Nat.gcd 1296 b
  have left : h%g=730%g := by
    rw [←phase, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)]
  have right : h%g=a%g := by
    rw [←hit, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right ..)]
  exact off (right.symm.trans left)

private theorem no_ray {h b a t : ℕ} (phase : h%1296=730)
    (off : a % Nat.gcd 1296 b ≠ 730 % Nat.gcd 1296 b)
    (hit : h=a+b*t) : False := by
  let g := Nat.gcd 1296 b
  have left : h%g=730%g := by
    rw [←phase, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)]
  have zero : b%g=0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right ..)
  have right : h%g=a%g := by
    rw [hit, Nat.add_mod, Nat.mul_mod b t g, zero, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod]
  exact off (right.symm.trans left)

private theorem notCheap {h : ℕ} (p : h%1296=730) :
    ¬Row314CheapOne.Cheap h := by
  rintro ⟨t,eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq

private theorem notSplice {h : ℕ} (p : h%1296=730) :
    ¬Row314CheapOneSplice.Splice h := by
  rintro ⟨t,eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq

private theorem notInterior {h : ℕ} (p : h%1296=730) :
    ¬Row314JointInterior.Interior h := by
  intro cell
  rcases cell with a|b|c
  · unfold Row314JointInterior.Part0 at a
    rcases a with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> exact no_mod p (by decide +kernel) eq
  · unfold Row314JointInterior.Part1 at b
    rcases b with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> exact no_mod p (by decide +kernel) eq
  · unfold Row314JointInterior.Part2 at c
    exact no_mod p (by decide +kernel) c

private theorem named_off {h : ℕ} (p : h%1296=730) :
    h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧ ¬Checked h := by
  refine ⟨by omega,?_,?_⟩
  · rintro ⟨t,eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq
  rintro (c|s|i|⟨v,r,_⟩)
  · exact notCheap p c
  · exact notSplice p s
  · exact notInterior p i
  omega


def caller (z : ℕ) := 866355101074+3131031158784*z
def helper (z : ℕ) := 24065419474+86973087744*z
private def buyer (z : ℕ) := 3304882+11943936*z
private abbrev idx (z : ℕ) := 7+32*z
private abbrev cGate : Gate := ⟨⟨181442035090,97844723712⟩,27,false⟩
private abbrev aGate : Gate := ⟨⟨5040056530,2717908992⟩,25,true⟩
private abbrev ticket : Ticket := ⟨⟨⟨1977778,1327104⟩,14,false⟩,0,1⟩

private theorem genuine_buyer (z : ℕ) : CheapSix (buyer z) := by
  apply Or.inl
  refine ⟨by unfold buyer; omega,_,.breplace243_119,ticket,
    List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩,1+9*z,?_⟩
  change buyer z=1977778+1327104*(1+9*z)
  unfold buyer
  omega

private theorem rows (z : ℕ) : caller z%576=82 ∧ helper z%576=82 := by
  unfold caller helper
  omega

theorem both_shield (z : ℕ) : Shield (caller z) ∧ Shield (helper z) := by
  have src : buyer z=value ⟨692146,373248⟩ (idx z) := by
    change buyer z=692146+373248*(7+32*z)
    unfold buyer
    omega
  have lc : caller z=value ⟨181442035090,97844723712⟩ (idx z) := by
    change caller z=181442035090+97844723712*(7+32*z)
    unfold caller
    omega
  have la : helper z=value ⟨5040056530,2717908992⟩ (idx z) := by
    change helper z=5040056530+2717908992*(7+32*z)
    unfold helper
    omega
  have cm : cGate∈b81_69 := List.mem_iff_getElem.mpr ⟨3,by decide,rfl⟩
  have am : aGate∈b81_69 := List.mem_iff_getElem.mpr ⟨4,by decide,rfl⟩
  have distinct : Row314RebookCompSix.seeds b81_69≠Row314RebookCompSix.seeds b81_28 := by decide +kernel
  exact ⟨shield_of_carry .of81_69 .b81_69 distinct cm (rows z).1 lc src (genuine_buyer z),
    shield_of_carry .of81_69 .b81_69 distinct am (rows z).2 la src (genuine_buyer z)⟩

private theorem unchanged_height_one {n : ℕ} (one : n%576=82) (L : ℕ) : joint L n=weight L n := by
  apply Row314ShieldFloor.unchanged _ L
  intro removed
  obtain ⟨t,form,_,_⟩ := Row314ShieldFloor.kept_removed_iff.mp removed
  rw [form,(Row314Floor127PromotionAudit.caller_residues t).2.1] at one
  omega

theorem affordable (z L : ℕ) : joint L (helper z)<joint L (caller z) := by
  have cSeed : caller z%4194304=638354 := chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have aSeed : helper z%4194304=2697426 := chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have cLive := live_one _ (rows z).1 (off_seed cSeed (by decide) (by decide))
  have aLive := live_one _ (rows z).2 (off_seed aSeed (by decide) (by decide))
  rw [unchanged_height_one (rows z).1,unchanged_height_one (rows z).2,
    price_shield (rows z).1 cLive (both_shield z).1,price_shield (rows z).2 aLive (both_shield z).2]
  exact Nat.mul_lt_mul_of_pos_left (by unfold caller helper; omega) (by decide)

theorem lower (z : ℕ) : shortcutStep^[31] (caller z)=shortcutStep^[29] (helper z) := by
  unfold caller helper
  rw [along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
    show shortcutStep^[31] 866355101074=shortcutStep^[29] 24065419474 by decide +kernel,
    show shortcutSlope 31 866355101074*(3131031158784/2^31)=
      shortcutSlope 29 24065419474*(86973087744/2^29) by decide +kernel]

theorem upper (z : ℕ) : shortcutStep^[24] (9*caller z-1)=shortcutStep^[22] (9*helper z-1) := by
  unfold caller helper
  rw [upper_chart _ _ _ (by decide +kernel),upper_chart _ _ _ (by decide +kernel),
    along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
    show shortcutStep^[24] (9*866355101074-1)=shortcutStep^[22] (9*24065419474-1) by decide +kernel,
    show shortcutSlope 24 (9*866355101074-1)*((9*3131031158784)/2^24)=
      shortcutSlope 22 (9*24065419474-1)*((9*86973087744)/2^22) by decide +kernel]

theorem paid_joint (z L : ℕ) :
    ∃ h, caller z=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧ Row314CommonRank.Paid (joint L) h := by
  let h := 3008177434+10871635968*z
  have form : caller z=82+288*h := by unfold h caller; omega
  have phase : h%1296=730 := by unfold h; omega
  have off := named_off phase
  have one : Shield (82+288*h) := by rw [←form]; exact (both_shield z).1
  have pos : 0<helper z := by unfold helper; omega
  have unit : helper z%9=1 := by unfold helper; omega
  refine ⟨h,form,⟨Or.inl ⟨by omega,one⟩,off.1,off.2.1,off.2.2⟩,
    Or.inr (Or.inr (Or.inl ⟨helper z,pos,unit,?_,⟨31,29,?_⟩,⟨24,22,?_⟩⟩))⟩
  · change _<joint L (82+288*h)
    rw [←form]
    exact affordable z L
  · change shortcutStep^[31] (82+288*h)=_
    rw [←form]
    exact lower z
  change shortcutStep^[24] (9*(82+288*h)-1)=_
  rw [←form]
  exact upper z

#print axioms both_shield
#print axioms affordable
#print axioms paid_joint
end CollatzConjecture.ShieldSharedSourceTransfer
