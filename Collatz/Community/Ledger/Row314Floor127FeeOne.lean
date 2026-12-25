import Collatz.Community.Ledger.Row314MiddleFootprints
import Collatz.Community.Ledger.Row314Floor127TwoClasses

/-!
# The two Floor127 subclasses of the multiplied fourth-word contact (n-b123434f14)

Put `X u = 2^1110 (1+81u)` and `C u = 33·2^22·X u − 361024718`.
On `u ≡ 62082 mod 1594323` and on `u ≡ 863022 mod 4782969` we prove, uniformly in the cofactor:

* `C u = parent (127+288 t)`, with `t` affine in `u`, and `Foot (parent (226+512 t))` through
  the companion gate `b6561_858[12] = ⟨6230707858,5509980288⟩`, resp. `b2187_674[6] = ⟨21625767442,16529940864⟩`.
  Hence `Row314StratifiedPrice.Floor A (C u)` for every `A` (the 127 branch);
* `h = (C u − 82)/288 ≡ 13471 mod 32768` (nonspecial companion-five index), `C u % 2304 = 2098`,
  `¬ Row314OwnThreeFourFive.Raised (C u)`;
* `Keep LowDonors Donors (C u)`, `Row314MiddleFootprints.Kept (C u)` (not Promoted), and fee one:
  `Row314StratifiedPrice.price LowDonors Donors G (C u) = 1` for every `G`.

These are the semantic links that `Row314Floor127TwoClasses.explicit_of_interfaces` (@ryansandford) takes as
interface hypotheses (`floor1`, `floor2`, `kept_of_floor`), now proved at the landed definitions; `same_caller`
identifies the two callers. The Six and Checked exclusions are proved too, giving `Row314MiddleFootprints.Explicit`;
no Paid exclusion and no unpaid-callback claim is made here.
-/

namespace CollatzConjecture.Row314Floor127FeeOne
open ThreeHeightSixGateCertificates (Gate)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (Donors)
open Row314StratifiedPrice (Floor Keep)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048


/-- The multiplied fourth-word scale. -/
def X (u : ℕ) : ℕ := 2^1110*(1+81*u)
/-- The fourth-word caller. -/
def C (u : ℕ) : ℕ := 33*2^22*X u - 361024718

/-- The caller is literally the one of `Row314Floor127TwoClasses`. -/
theorem same_caller : Row314Floor127TwoClasses.C = C := rfl

private theorem pow1110 : (2:ℕ)^1110 = 13908976937465711096600078626398891812899776992581064189424841418012806069803436530898321493204542046513744141264739720678439654956272568290463281503027843811211021823392143699745652883624633068305241252378852532749105598230661075510635812896975954309914377965895883760737161220166774910038167424447676066270684312523561526010025345024 := by norm_num
private theorem pow22 : (2:ℕ)^22 = 4194304 := by norm_num

/-- Class 1 time parameter. -/
def t₁ (v : ℕ) : ℕ := 116717200065609158247210613725865821335651139284892182612304923466077204128960692126531494339178685210089571013576080494034868002512748684004990918376794628012522896583570703000146810605470467075264421911961243724648549163741895221874434998698373331156017825706002556491804915743295598185939196415172484556590002708054565172146016816067735206617+2997404715621366915555065840205468847841229898083176693986593127034815378979628659623101859407222325020220454164928838237429736318124148926547384654806267551516696036293382470671222464096294926839264730825283613150474344016694372394657107546670686270697904075230387248362708385401481017227648121599483265913491109607225639049154945266094320910336*v
/-- Class 2 time parameter. -/
def t₂ (v : ℕ) : ℕ := 1622523321491303711574657081006440848472532859344591215544541301644943738476106018787770906474373779931607965064755235344016316558820570776033307806121957893368277359956940939808753924968925337075032783471822487096751266804227035702051076569089328903930655894663814971356062443360636755491148044630929346246944823737928250328811361204516992596697+8992214146864100746665197520616406543523689694249530081959779381104446136938885978869305578221666975060661362494786514712289208954372446779642153964418802654550088108880147412013667392288884780517794192475850839451423032050083117183971322640012058812093712225691161745088125156204443051682944364798449797740473328821676917147464835798282962731008*v

theorem class1_form (v : ℕ) : C (62082+1594323*v) = 82+288*(127+288*t₁ v) := by
  unfold C X t₁
  rw [pow1110,pow22]
  omega

theorem class2_form (v : ℕ) : C (863022+4782969*v) = 82+288*(127+288*t₂ v) := by
  unfold C X t₂
  rw [pow1110,pow22]
  omega

private def gate1 : Gate := ⟨⟨6230707858,5509980288⟩,7,false⟩
private def gate2 : Gate := ⟨⟨21625767442,16529940864⟩,7,false⟩

private theorem gate1_mem : gate1 ∈ Row314FootRank.b6561_858 :=
  List.mem_iff_getElem.mpr ⟨12,by decide,rfl⟩
private theorem gate2_mem : gate2 ∈ Row314FootRank.b2187_674 :=
  List.mem_iff_getElem.mpr ⟨6,by decide,rfl⟩

/-- The paired 226 source of class 1 is a Foot through `b6561_858[12]`. -/
theorem class1_foot (v : ℕ) : Row314FootRank.Foot (82+288*(226+512*t₁ v)) := by
  refine ⟨_,.of6561_858,gate1,gate1_mem,?_⟩
  change (82+288*(226+512*t₁ v))%5509980288 = 6230707858%5509980288
  unfold t₁
  omega

/-- The paired 226 source of class 2 is a Foot through `b2187_674[6]`. -/
theorem class2_foot (v : ℕ) : Row314FootRank.Foot (82+288*(226+512*t₂ v)) := by
  refine ⟨_,.of2187_674,gate2,gate2_mem,?_⟩
  change (82+288*(226+512*t₂ v))%16529940864 = 21625767442%16529940864
  unfold t₂
  omega

theorem class1_floor_param (A : ℕ → Prop) (v : ℕ) : Floor A (C (62082+1594323*v)) :=
  Or.inr (Or.inl ⟨t₁ v,class1_form v,class1_foot v⟩)

theorem class2_floor_param (A : ℕ → Prop) (v : ℕ) : Floor A (C (863022+4782969*v)) :=
  Or.inr (Or.inl ⟨t₂ v,class2_form v,class2_foot v⟩)

/-- The two subclasses. -/
def Class1 (u : ℕ) : Prop := u%1594323=62082
def Class2 (u : ℕ) : Prop := u%4782969=863022
def Classes (u : ℕ) : Prop := Class1 u ∨ Class2 u

theorem classes_disjoint (u : ℕ) : ¬(Class1 u ∧ Class2 u) := by
  rintro ⟨a,b⟩
  unfold Class1 at a
  unfold Class2 at b
  omega

private theorem param1 {u : ℕ} (h : Class1 u) : u = 62082+1594323*(u/1594323) := by
  unfold Class1 at h; omega
private theorem param2 {u : ℕ} (h : Class2 u) : u = 863022+4782969*(u/4782969) := by
  unfold Class2 at h; omega

/-- The Floor127 form: `C u = parent (127+288t)` with the 226 source on the floor, on either class. -/
theorem floor127 {u : ℕ} (hu : Classes u) :
    ∃ t, C u = 82+288*(127+288*t) ∧ Row314FootRank.Foot (82+288*(226+512*t)) := by
  rcases hu with h|h
  · rw [param1 h]; exact ⟨_,class1_form _,class1_foot _⟩
  · rw [param2 h]; exact ⟨_,class2_form _,class2_foot _⟩

theorem floor (A : ℕ → Prop) {u : ℕ} (hu : Classes u) : Floor A (C u) :=
  Or.inr (Or.inl (floor127 hu))

/-- `h = (C−82)/288 ≡ 13471 mod 32768`: nonspecial in the companion-five callback. -/
theorem h_mod {u : ℕ} (hu : Classes u) : ((C u-82)/288)%32768 = 13471 ∧ (C u-82)%288 = 0 := by
  rcases hu with h|h
  · rw [param1 h,class1_form]; unfold t₁; omega
  · rw [param2 h,class2_form]; unfold t₂; omega

theorem nonspecial {u : ℕ} (hu : Classes u) : ((C u-82)/288)%32768 ≠ 20871 := by
  rw [(h_mod hu).1]; decide

theorem five {u : ℕ} (hu : Classes u) : C u%2304 = 2098 := by
  rcases hu with h|h
  · rw [param1 h,class1_form]; unfold t₁; omega
  · rw [param2 h,class2_form]; unfold t₂; omega

theorem not_raised {u : ℕ} (hu : Classes u) : ¬Row314OwnThreeFourFive.Raised (C u) := by
  unfold Row314OwnThreeFourFive.Raised
  rcases hu with h|h
  · rw [param1 h,class1_form]; unfold t₁; omega
  · rw [param2 h,class2_form]; unfold t₂; omega

theorem keep {u : ℕ} (hu : Classes u) : Keep LowDonors Donors (C u) :=
  (Row314TwoFamilyIndependentFootprints.protected_five_iff _).2 (Or.inl (floor LowDonors hu))

/-- Kept in the current companion-five callback of `Row314MiddleFootprints` (never promoted). -/
theorem kept {u : ℕ} (hu : Classes u) : Row314MiddleFootprints.Kept (C u) :=
  ⟨keep hu,fun p => p.2.2.2.1 (floor LowDonors hu)⟩

/-- Fee one at the stratified companion-five tariff. -/
theorem fee_one (G : ℕ → ℕ) {u : ℕ} (hu : Classes u) :
    Row314StratifiedPrice.price LowDonors Donors G (C u) = 1 :=
  Row314StratifiedPrice.at_floor G (five hu) (not_raised hu) (keep hu) (floor LowDonors hu)


/-! ## Explicit membership in the Row314MiddleFootprints callback

`Row314MiddleFootprints.Explicit h` for `h = (C u − 82)/288`: Tight through `h % 8 = 7` and `Kept (parent h)`,
`h % 32768 ≠ 20871`, `¬ Row314CompSixCuts.Six h`, `¬ Row314TwoFamilyIndependentFootprints.Checked h`.
Whether these callers are `Paid` is not decided here. -/

open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion


private theorem off_of {h : ℕ} (r32 : h%32768=13471) (r288 : h%288=127) :
    h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h := by
  refine ⟨by omega,?_⟩
  rintro ⟨t,eq|eq|eq|eq|eq|eq⟩ <;> omega

private theorem not_checked1 (v : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Checked (127+288*t₁ v) := by
  intro hit
  rcases hit with cheap|splice|inside|⟨w,hw,o⟩
  · have c := cheap_even cheap
    unfold t₁ at c; omega
  · have c := splice_even splice
    unfold t₁ at c; omega
  · have c := interior_even inside
    unfold t₁ at c; omega
  unfold t₁ at hw
  rcases o with d|remote
  · rcases d with old|more
    · cases old <;> omega
    · cases more <;> omega
  · cases remote <;> omega

private theorem not_checked2 (v : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Checked (127+288*t₂ v) := by
  intro hit
  rcases hit with cheap|splice|inside|⟨w,hw,o⟩
  · have c := cheap_even cheap
    unfold t₂ at c; omega
  · have c := splice_even splice
    unfold t₂ at c; omega
  · have c := interior_even inside
    unfold t₂ at c; omega
  unfold t₂ at hw
  rcases o with d|remote
  · rcases d with old|more
    · cases old <;> omega
    · cases more <;> omega
  · cases remote <;> omega

theorem explicit1 (v : ℕ) : Row314MiddleFootprints.Explicit (127+288*t₁ v) := by
  have r32 : (127+288*t₁ v)%32768=13471 := by unfold t₁; omega
  have r288 : (127+288*t₁ v)%288=127 := by omega
  obtain ⟨n,s⟩ := off_of r32 r288
  refine ⟨Or.inr ⟨by omega,?_⟩,n,s,not_checked1 v⟩
  change Row314MiddleFootprints.Kept (82+288*(127+288*t₁ v))
  rw [← class1_form]
  exact kept (Or.inl (by unfold Class1; omega))

theorem explicit2 (v : ℕ) : Row314MiddleFootprints.Explicit (127+288*t₂ v) := by
  have r32 : (127+288*t₂ v)%32768=13471 := by unfold t₂; omega
  have r288 : (127+288*t₂ v)%288=127 := by omega
  obtain ⟨n,s⟩ := off_of r32 r288
  refine ⟨Or.inr ⟨by omega,?_⟩,n,s,not_checked2 v⟩
  change Row314MiddleFootprints.Kept (82+288*(127+288*t₂ v))
  rw [← class2_form]
  exact kept (Or.inr (by unfold Class2; omega))

/-- Every caller of the two Floor127 subclasses is an Explicit member of the companion-five callback. -/
theorem explicit {u : ℕ} (hu : Classes u) : ∃ h, C u = 82+288*h ∧ Row314MiddleFootprints.Explicit h := by
  rcases hu with h|h
  · unfold Class1 at h
    obtain ⟨v,rfl⟩ : ∃ v, u = 62082+1594323*v := ⟨u/1594323,by omega⟩
    exact ⟨_,class1_form v,explicit1 v⟩
  · unfold Class2 at h
    obtain ⟨v,rfl⟩ : ∃ v, u = 863022+4782969*v := ⟨u/4782969,by omega⟩
    exact ⟨_,class2_form v,explicit2 v⟩

#print axioms explicit
#print axioms floor127
#print axioms h_mod
#print axioms kept
#print axioms fee_one
end CollatzConjecture.Row314Floor127FeeOne
