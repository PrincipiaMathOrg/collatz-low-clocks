import Collatz.Community.Ledger.Row314BatchSeedCriterion
import Collatz.Community.Ledger.Row314Cell28ThreeGates

namespace CollatzConjecture.Row314BatchSiblingCircuits

open AffineHelperChain (Chain Hop)
open ThreeHeightSixGateCertificates (Form value)
open Row314BatchPointed (Residual Discounted weight)
open Row314CommonRank (parent Below Guard)
open Row314OwnTwoLift (OwnOne)
open ThreeLowPairRank (Q)
open ThreeRow224Closed (scale)
open private empty_promotion from Collatz.Community.Ledger.Row314BatchPointed
open private live_of_guard from Collatz.Community.Ledger.Row314OwnTwoLift
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048

noncomputable abbrev stock := Row314TwoFamilyIndependentFootprints.weight scale

private theorem oneLower (b : ℕ) (one : b%576=82) : 2^30*b ≤ stock b := by
  have bound := Row314Cell28ThreeGates.one_lower (fun _ => False) scale b one
  rw [empty_promotion] at bound
  exact bound

theorem fiveUpper {h : ℕ} (gd : Guard h) (res : Residual h) (five : h%8=7) :
    stock (parent h) ≤ 2^65*parent h := by
  have keep : Row314TwoFamilyIndependentPointed.Keep (parent h) := by
    rcases res.1 with ⟨one,_⟩ | ⟨_,k⟩
    · omega
    · exact k
  have phase : parent h % 2304=2098 := by unfold parent; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (parent h) := by
    have ns := res.2.1
    unfold Row314OwnThreeFourFive.Raised parent
    omega
  change ThreeRow314Price.weight scale _ _ _ ≤ _
  rw [ThreeRow314Price.at_open314 (live_of_guard gd) (by omega),
    Row314TwoFamilyPrice.off_six _ (by omega),Row314FlexiblePrice.at_not_one _ (by omega)]
  apply Nat.mul_le_mul_right
  rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff _).mp keep with floor | middle
  · rw [Row314StratifiedPrice.at_floor _ phase nr keep floor]; decide
  exact Row314StratifiedPrice.at_middle _ phase nr keep middle

theorem sibling_unit {h d : ℕ} (gd : Guard h) (res : Residual h) (five : h%8=7)
    (own : OwnOne d) (used : Row314CostedPointed.terminal h d)
    (large : 2^35*parent h ≤ d) : weight d = d := by
  classical
  have expensive : stock (parent h) ≤ stock d := calc
    _ ≤ 2^65*parent h := fiveUpper gd res five
    _ = 2^30*(2^35*parent h) := by rw [←Nat.mul_assoc]; rfl
    _ ≤ 2^30*d := Nat.mul_le_mul_left _ large
    _ ≤ _ := oneLower d own.1
  have discount : Discounted d := ⟨own,h,gd,res,five,used,expensive⟩
  exact Row314CostlyTerminalLift.at_discount discount

private theorem lower {b : ℕ} (one : b%576=82) : b ≤ weight b := by
  classical
  by_cases hit : Discounted b
  · rw [show weight b=b from Row314CostlyTerminalLift.at_discount hit]
  rw [show weight b=Row314CostedPointed.K*stock b from Row314CostlyTerminalLift.at_retained hit]
  exact (Nat.le_mul_of_pos_left b (by decide : 0<2^30)).trans
    ((oneLower b one).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

/-- Each unremoved comparison in this circuit uses the same original companion-five owner. -/
theorem pay {C : Chain} {h z : ℕ} {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (valid : C.Valid) (small : C.Small)
    (gd : Guard h) (res : Residual h) (five : h%8=7)
    (one : value C.caller z%576=82)
    (siblings : ∀ g ∈ C.hops, OwnOne (value g.form z) ∧
      Row314CostedPointed.terminal h (value g.form z) ∧ 2^35*parent h ≤ value g.form z)
    (below : Below weight P (value C.caller z)) : Q P (value C.caller z) := by
  apply C.pay inv valid z _ below
  intro g mem
  obtain ⟨pos,lt,mod⟩ := C.small_values small z g mem
  obtain ⟨own,used,large⟩ := siblings g mem
  refine ⟨pos,mod,?_⟩
  rw [sibling_unit gd res five own used large]
  exact lt.trans_le (lower one)

#print axioms fiveUpper
#print axioms sibling_unit
#print axioms pay

open Row314EnvelopePaths (Claim)
open Row314CompFiveGraph (Used book)
open Row314CompFiveLocate (pick)

def Listed (i : ℕ) (f : Form) : Bool :=
  match book.get i with
  | none => false
  | some n => n.edges.any (fun e => e.prior.isNone && decide (e.gate.form=f))

private theorem listed_used {i f} (ok : Listed i f = true) (z : ℕ) : Used i z (value f z) := by
  cases hit : book.get i with
  | none => simp [Listed,hit] at ok
  | some n =>
    simp only [Listed,hit] at ok
    obtain ⟨e,mem,test⟩ := List.any_eq_true.mp ok
    obtain ⟨bare,eq⟩ := Bool.and_eq_true_iff.mp test
    rw [←of_decide_eq_true eq]
    exact Row314AffineTerminals.Terminal.primitive hit mem (by simpa using bare)

def Bounds (d : Claim) (f : Form) : Prop :=
  OwnOne f.constant ∧ f.slope%147456=0 ∧
  2^35*d.form.constant ≤ f.constant ∧ 2^35*d.form.slope ≤ f.slope ∧
  f.constant ≤ d.fee*d.form.constant ∧ f.slope ≤ d.fee*d.form.slope
instance (d : Claim) (f : Form) : Decidable (Bounds d f) := by unfold Bounds; infer_instance

def Certified (C : Chain) (i : ℕ) (d : Claim) : Prop :=
  C.Valid ∧ C.Small ∧ C.caller.constant%576=82 ∧ C.caller.slope%576=0 ∧
  C.hops.all (fun g => Listed i g.form && decide (Bounds d g.form)) = true
instance (C : Chain) (i : ℕ) (d : Claim) : Decidable (Certified C i d) := by
  unfold Certified; infer_instance

def Sourced (C : Chain) (i : ℕ) (d : Claim) (b : ℕ) : Prop :=
  ∃ h z, Guard h ∧ Residual h ∧ h%8=7 ∧ pick (h/8)=some ⟨i,d,z⟩ ∧ b=value C.caller z

theorem sourced_pay {C i d b} (cert : Certified C i d) (hit : Sourced C i d b)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : Below weight P b) : Q P b := by
  obtain ⟨h,z,gd,res,five,sel,rfl⟩ := hit
  obtain ⟨valid,small,base,step,all⟩ := cert
  obtain ⟨contact,selected,_,address,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [sel] at selected
  cases Option.some.inj selected
  have physical : value d.form z=parent h := address.trans (by unfold parent; omega)
  apply pay inv valid small gd res five _ _ below
  · unfold value
    simp [Nat.add_mod,Nat.mul_mod,base,step]
  intro g mem
  obtain ⟨listed,good⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all g mem)
  obtain ⟨own,flat,ca,sa,cc,sc⟩ : Bounds d g.form := of_decide_eq_true good
  have phase : value g.form z%147456=g.form.constant%147456 := by
    unfold value; simp [Nat.add_mod,Nat.mul_mod,flat]
  have safe : OwnOne (value g.form z) := by
    obtain ⟨r,p⟩ := own
    constructor <;> omega
  have smallCost : value g.form z ≤ d.fee*parent h := by
    rw [←physical]; unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_le_add cc (Nat.mul_le_mul_right z sc)
  refine ⟨safe,⟨⟨i,d,z⟩,sel,listed_used listed z,smallCost⟩,?_⟩
  rw [←physical]; unfold value
  rw [Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_le_add ca (Nat.mul_le_mul_right z sa)

#print axioms sourced_pay
def circuit2017 : Chain :=
  ⟨⟨46310470692076583892370,153177439332441840943104⟩,58,[
    ⟨⟨38158651998476189074,126214320739011526656⟩,true,43,43⟩,
    ⟨⟨67837603552846558354,224381014647131602944⟩,false,47,47⟩,
    ⟨⟨8479700444105819794,28047626830891450368⟩,true,44,44⟩,
    ⟨⟨40200061364649811090,132966527198300209152⟩,false,51,51⟩,
    ⟨⟨180900276140924149906,598349372392350941184⟩,false,50,50⟩,
    ⟨⟨5025007670581226386,16620815899787526144⟩,true,48,48⟩,
    ⟨⟨1447202209127393248210,4786794979138807529472⟩,false,53,53⟩,
    ⟨⟨1447202209127393247634,4786794979138807529472⟩,true,53,53⟩,
    ⟨⟨7537511505871839826,24931223849681289216⟩,false,47,47⟩],58⟩
def owner2017 : Claim := ⟨⟨451378,1492992⟩,102597979281392944⟩
theorem certified2017 : Certified circuit2017 2017 owner2017 := by decide +kernel

def circuit2023 : Chain :=
  ⟨⟨37476386156131995127186,40343029289202789384192⟩,64,[
    ⟨⟨14053644808549498172818,15128635983451046019072⟩,true,61,61⟩],64⟩
def owner2023 : Claim := ⟨⟨2773810,2985984⟩,410390516044136448⟩
theorem certified2023 : Certified circuit2023 2023 owner2023 := by decide +kernel

def Cut (b : ℕ) : Prop :=
  Sourced circuit2017 2017 owner2017 b ∨ Sourced circuit2023 2023 owner2023 b

theorem cut_pay {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ} (cut : Cut b) :
    Below weight P b → Q P b := by
  rcases cut with a | a
  · exact sourced_pay certified2017 a inv
  · exact sourced_pay certified2023 a inv

/-- Any extra source restriction in a later Batch criterion may be retained verbatim. -/
theorem filter {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (ask : ℕ → Prop) :
    (∀ h, ask h → Below weight P (parent h) → Q P (parent h)) ↔
    (∀ h, ask h → ¬Cut (parent h) → Below weight P (parent h) → Q P (parent h)) := by
  constructor
  · exact fun full h a _ => full h a
  intro rest h a
  by_cases covered : Cut (parent h)
  · exact cut_pay inv covered
  exact rest h a covered

#print axioms certified2017
#print axioms certified2023
#print axioms cut_pay
#print axioms filter

end CollatzConjecture.Row314BatchSiblingCircuits
