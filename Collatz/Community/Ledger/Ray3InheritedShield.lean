import Collatz.Community.Ledger.ShieldSharedSourceTransfer

/-! Two inherited Shield purchases from direct ray 3 (n-f01ea1d4a3).

For `q = 7986+24576z` (tag 1) or `q = 16178+24576z` (tag 2) put
`B = 386091154+254803968q` (`DirectImages.ray3 q`), `C = 217176274+143327232q`,
`A = 48261394+31850496q` and `D = 1696690+1119744q`.

* `C` is in the current Shield by `Shield.next` from the direct seed `B`, through the registered
  interior transition `b41472_13490` (tag 1) or `b41472_41138` (tag 2), receipt 0, at index
  `170398+524288z` or `345161+524288z`.
* `A` is in the current Shield through gate 1 of `b243_125` at index `q`, carried from the genuine
  CheapSix source `D`, a SixDonor through `tickets729_681[0]` at `235+729z` or `478+729z`.
* `h = (C-82)/288` satisfies `h ≡ 7588 mod 31104` for every `q`, which excludes all named cuts.
  Both points are Live (`C ≡ 1562834`, `A ≡ 813330 mod 2^22`) with Shield fee `2^30`, and `A<C`.
* The contacts are `T^23 C = T^24 A` and `T^20 (9C-1) = T^21 (9A-1)`.

Hence `∃ h, C = 82+288h ∧ Explicit' h ∧ Row314CommonRank.Paid (joint L) h` for all `z, L`. -/

namespace CollatzConjecture.Ray3InheritedShield
open Function
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Checked)
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314MiddleFootprints (weight)
open Row314ShieldFloor (joint)
open private along upper_chart chart_mod shield_of_carry from Collatz.Community.Ledger.SignedCycleSuccessorSix
open private off_seed live_one price_shield from Collatz.Community.Ledger.EvenWordCurrentTransfer
set_option maxRecDepth 18000
set_option maxHeartbeats 11000000
set_option exponentiation.threshold 1300

private theorem no_mod {h b a : ℕ} (phase : h%31104=7588)
    (off : a % Nat.gcd 31104 b ≠ 7588 % Nat.gcd 31104 b)
    (hit : h%b=a) : False := by
  let g := Nat.gcd 31104 b
  have left : h%g=7588%g := by
    rw [←phase, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)]
  have right : h%g=a%g := by
    rw [←hit, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right ..)]
  exact off (right.symm.trans left)

private theorem no_ray {h b a t : ℕ} (phase : h%31104=7588)
    (off : a % Nat.gcd 31104 b ≠ 7588 % Nat.gcd 31104 b)
    (hit : h=a+b*t) : False := by
  let g := Nat.gcd 31104 b
  have left : h%g=7588%g := by
    rw [←phase, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)]
  have zero : b%g=0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right ..)
  have right : h%g=a%g := by
    rw [hit, Nat.add_mod, Nat.mul_mod b t g, zero, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod]
  exact off (right.symm.trans left)

private theorem notCheap {h : ℕ} (p : h%31104=7588) :
    ¬Row314CheapOne.Cheap h := by
  rintro ⟨t,eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq

private theorem notSplice {h : ℕ} (p : h%31104=7588) :
    ¬Row314CheapOneSplice.Splice h := by
  rintro ⟨t,eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq

private theorem notInterior {h : ℕ} (p : h%31104=7588) :
    ¬Row314JointInterior.Interior h := by
  intro cell
  rcases cell with a|b|c
  · unfold Row314JointInterior.Part0 at a
    rcases a with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> exact no_mod p (by decide +kernel) eq
  · unfold Row314JointInterior.Part1 at b
    rcases b with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> exact no_mod p (by decide +kernel) eq
  · unfold Row314JointInterior.Part2 at c
    exact no_mod p (by decide +kernel) c

private theorem named_off {h : ℕ} (p : h%31104=7588) :
    h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧ ¬Checked h := by
  refine ⟨by omega,?_,?_⟩
  · rintro ⟨t,eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq
  rintro (c|s|i|⟨v,r,_⟩)
  · exact notCheap p c
  · exact notSplice p s
  · exact notInterior p i
  omega



private theorem unchanged_height_one {n : ℕ} (one : n%576=82) (L : ℕ) : joint L n=weight L n := by
  apply Row314ShieldFloor.unchanged _ L
  intro removed
  obtain ⟨t,form,_,_⟩ := Row314ShieldFloor.kept_removed_iff.mp removed
  rw [form,(Row314Floor127PromotionAudit.caller_residues t).2.1] at one
  omega

/-- One comparison for both tags: two current Shield points, both Live at fee `2^30`, `a<c`,
the helper a companion unit, and the two exact contacts at clocks `(23,24;20,21)`. -/
theorem assemble (L : ℕ) {c a : ℕ} (hc : Shield c) (ha : Shield a)
    (cRow : c%576=82) (aRow : a%576=82) (cSeed : c%4194304=1562834) (aSeed : a%4194304=813330)
    (phase : c%8957952=2185426) (lt : a<c) (unit : a%9=1)
    (lo : shortcutStep^[23] c=shortcutStep^[24] a)
    (up : shortcutStep^[20] (9*c-1)=shortcutStep^[21] (9*a-1)) :
    ∃ h, c=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧ Row314CommonRank.Paid (joint L) h := by
  let h := (c-82)/288
  have form : c=82+288*h := by unfold h; omega
  have ph : h%31104=7588 := by unfold h; omega
  have off := named_off ph
  have one : Shield (82+288*h) := by rw [←form]; exact hc
  have cLive := live_one _ cRow (off_seed cSeed (by decide) (by decide))
  have aLive := live_one _ aRow (off_seed aSeed (by decide) (by decide))
  have afford : joint L a<joint L c := by
    rw [unchanged_height_one cRow,unchanged_height_one aRow,
      price_shield cRow cLive hc,price_shield aRow aLive ha]
    exact Nat.mul_lt_mul_of_pos_left lt (by decide)
  have pos : 0<a := by omega
  refine ⟨h,form,⟨Or.inl ⟨by omega,one⟩,off.1,off.2.1,off.2.2⟩,
    Or.inr (Or.inr (Or.inl ⟨a,pos,unit,?_,⟨23,24,?_⟩,⟨20,21,?_⟩⟩))⟩
  · change _<joint L (82+288*h)
    rw [←form]
    exact afford
  · change shortcutStep^[23] (82+288*h)=_
    rw [←form]
    exact lo
  change shortcutStep^[20] (9*(82+288*h)-1)=_
  rw [←form]
  exact up

def C (q : ℕ) := 217176274+143327232*q
def A (q : ℕ) := 48261394+31850496*q
def D (q : ℕ) := 1696690+1119744*q

private theorem gate1_mem : (Row314FootRank.b243_125[1]'(by decide +kernel)) ∈ Row314FootRank.b243_125 :=
  List.getElem_mem _
private theorem gate1_form : (Row314FootRank.b243_125[1]'(by decide +kernel)).form = ⟨48261394,31850496⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314JointOwnOne.tickets729_681[0]'(by decide +kernel)) ∈ Row314JointOwnOne.tickets729_681 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314JointOwnOne.tickets729_681[0]'(by decide +kernel)).gate.form = ⟨73019314,37748736⟩ := by
  decide +kernel

/-- `A q` is in the current Shield whenever `D q` lies on the `tickets729_681[0]` ray. -/
theorem helper_shield (q t : ℕ) (hit : D q=73019314+37748736*t) : Shield (A q) := by
  have cheap : CheapSix (D q) := by
    apply Or.inl
    refine ⟨by unfold D; omega,_,.btickets729_681,_,ticket_mem,t,?_⟩
    rw [ticket_form]; unfold value; exact hit
  exact shield_of_carry .of243_125 .b243_125 (by decide +kernel) gate1_mem
    (by unfold A; omega) (by rw [gate1_form]; unfold A value; ring) (by unfold D value; ring) cheap

private theorem receipt1_mem :
    (Row314JointInterior.b41472_13490[0]'(by decide +kernel)) ∈ Row314JointInterior.b41472_13490 :=
  List.getElem_mem _
private theorem receipt1_form :
    (Row314JointInterior.b41472_13490[0]'(by decide +kernel)).gate.form = ⟨15622354,6718464⟩ := by
  decide +kernel
private theorem receipt2_mem :
    (Row314JointInterior.b41472_41138[0]'(by decide +kernel)) ∈ Row314JointInterior.b41472_41138 :=
  List.getElem_mem _
private theorem receipt2_form :
    (Row314JointInterior.b41472_41138[0]'(by decide +kernel)).gate.form = ⟨13382866,6718464⟩ := by
  decide +kernel

/-! Tag 1: `q = 7986+24576z`. -/
def c1 (z : ℕ) := 1144828451026+3522410053632*z
def a1 (z : ℕ) := 254406322450+782757789696*z

theorem caller_shield1 (z : ℕ) : Shield (c1 z) := by
  have tr : Row314ConditionalInterior.Transition (386091154+254803968*(7986+24576*z)) (c1 z) := by
    refine ⟨by unfold c1; omega,_,_,.p41472_13490,_,receipt1_mem,170398+524288*z,?_,?_⟩
    · unfold value; ring
    · rw [receipt1_form]; unfold c1 value; ring
  exact .next (Row314CarrySixShield.direct (.ray3 _)) tr

theorem helper_shield1 (z : ℕ) : Shield (a1 z) := by
  have e : a1 z=A (7986+24576*z) := by unfold a1 A; ring
  rw [e]
  exact helper_shield _ (235+729*z) (by unfold D; ring)

theorem lower1 (z : ℕ) : shortcutStep^[23] (c1 z)=shortcutStep^[24] (a1 z) := by
  unfold c1 a1
  rw [along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
    show shortcutStep^[23] 1144828451026=shortcutStep^[24] 254406322450 by decide +kernel,
    show shortcutSlope 23 1144828451026*(3522410053632/2^23)=
      shortcutSlope 24 254406322450*(782757789696/2^24) by decide +kernel]

theorem upper1 (z : ℕ) : shortcutStep^[20] (9*c1 z-1)=shortcutStep^[21] (9*a1 z-1) := by
  unfold c1 a1
  rw [upper_chart _ _ _ (by decide +kernel),upper_chart _ _ _ (by decide +kernel),
    along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
    show shortcutStep^[20] (9*1144828451026-1)=shortcutStep^[21] (9*254406322450-1) by decide +kernel,
    show shortcutSlope 20 (9*1144828451026-1)*((9*3522410053632)/2^20)=
      shortcutSlope 21 (9*254406322450-1)*((9*782757789696)/2^21) by decide +kernel]

theorem paid1 (z L : ℕ) :
    ∃ h, C (7986+24576*z)=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧
      Row314CommonRank.Paid (joint L) h := by
  have e : C (7986+24576*z)=c1 z := by unfold C c1; ring
  rw [e]
  exact assemble L (caller_shield1 z) (helper_shield1 z) (by unfold c1; omega) (by unfold a1; omega)
    (by unfold c1; omega) (by unfold a1; omega) (by unfold c1; omega) (by unfold a1 c1; omega)
    (by unfold a1; omega) (lower1 z) (upper1 z)

/-! Tag 2: `q = 16178+24576z`. -/
def c2 (z : ℕ) := 2318965135570+3522410053632*z
def a2 (z : ℕ) := 515325585682+782757789696*z

theorem caller_shield2 (z : ℕ) : Shield (c2 z) := by
  have tr : Row314ConditionalInterior.Transition (386091154+254803968*(16178+24576*z)) (c2 z) := by
    refine ⟨by unfold c2; omega,_,_,.p41472_41138,_,receipt2_mem,345161+524288*z,?_,?_⟩
    · unfold value; ring
    · rw [receipt2_form]; unfold c2 value; ring
  exact .next (Row314CarrySixShield.direct (.ray3 _)) tr

theorem helper_shield2 (z : ℕ) : Shield (a2 z) := by
  have e : a2 z=A (16178+24576*z) := by unfold a2 A; ring
  rw [e]
  exact helper_shield _ (478+729*z) (by unfold D; ring)

theorem lower2 (z : ℕ) : shortcutStep^[23] (c2 z)=shortcutStep^[24] (a2 z) := by
  unfold c2 a2
  rw [along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
    show shortcutStep^[23] 2318965135570=shortcutStep^[24] 515325585682 by decide +kernel,
    show shortcutSlope 23 2318965135570*(3522410053632/2^23)=
      shortcutSlope 24 515325585682*(782757789696/2^24) by decide +kernel]

theorem upper2 (z : ℕ) : shortcutStep^[20] (9*c2 z-1)=shortcutStep^[21] (9*a2 z-1) := by
  unfold c2 a2
  rw [upper_chart _ _ _ (by decide +kernel),upper_chart _ _ _ (by decide +kernel),
    along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
    show shortcutStep^[20] (9*2318965135570-1)=shortcutStep^[21] (9*515325585682-1) by decide +kernel,
    show shortcutSlope 20 (9*2318965135570-1)*((9*3522410053632)/2^20)=
      shortcutSlope 21 (9*515325585682-1)*((9*782757789696)/2^21) by decide +kernel]

theorem paid2 (z L : ℕ) :
    ∃ h, C (16178+24576*z)=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧
      Row314CommonRank.Paid (joint L) h := by
  have e : C (16178+24576*z)=c2 z := by unfold C c2; ring
  rw [e]
  exact assemble L (caller_shield2 z) (helper_shield2 z) (by unfold c2; omega) (by unfold a2; omega)
    (by unfold c2; omega) (by unfold a2; omega) (by unfold c2; omega) (by unfold a2 c2; omega)
    (by unfold a2; omega) (lower2 z) (upper2 z)

/-- Both tags in one statement. -/
theorem paid (tag : Bool) (z L : ℕ) :
    let q := (if tag then 16178 else 7986)+24576*z
    ∃ h, C q=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧ Row314CommonRank.Paid (joint L) h := by
  cases tag
  · exact paid1 z L
  · exact paid2 z L

#print axioms assemble
#print axioms caller_shield1
#print axioms helper_shield1
#print axioms paid1
#print axioms caller_shield2
#print axioms helper_shield2
#print axioms paid2
#print axioms paid
end CollatzConjecture.Ray3InheritedShield
