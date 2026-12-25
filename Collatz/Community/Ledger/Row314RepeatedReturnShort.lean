import Collatz.Community.Ledger.Row314RepeatedReturnTariff

namespace CollatzConjecture.Row314RepeatedReturnShort
open Function
open Row314CommonRank (Paid parent)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open Row314OwnOneFullGradeTable (grade)
open private endpoint_value upper_value mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private address live_chart from Collatz.Community.Ledger.Row314RepeatedReturnTariff

set_option maxRecDepth 60000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 5000

def period : ℕ := 2^1888
def sourcePhase : ℕ := 3176850742516067312926425542068631589794423232278335749543202587628407404889651805072320613420694008735772147918902703705526896932258571396956599962950767682671243476854664792515331853869814788591420630004068319347838833473374305788005774615005437072075958545931657304590050887535291756082739922780257830227414553547528529643940956258707435890315004886056706444717440133974341514481791940365274696503988656202593714910461164222667112995979941080571151142551087438700655520167723164423269817842636147257116778838726648966355180105677515955892351126074713465382526235886
def terminalPhase : ℕ := 13440753282257589384337860626987583534810313566686859739524688027789670315980475244363758383308563512462785773962094864988412040604493019719800837710640278670086644758704341358041036294130119250861474333419387586698638665494087025693648204938509713914829331105592675244400461804714222033541755994491919997576504125635836156310563865032468337643690908023942813061308722928596206
def terminalStride : ℕ := 59049^78 * 2^16

def B : Form := ⟨2098+2304*sourcePhase,2304*period⟩
def C : Form := ⟨2098+2304*terminalPhase,2304*terminalStride⟩
def hB (v : ℕ) := 7+8*(sourcePhase+period*v)
def hC (v : ℕ) := 7+8*(terminalPhase+terminalStride*v)

/-- The 78-return cylinder contains the original 101-return phase. -/
theorem phase_refines {t : ℕ} (known : t % Row314RepeatedReturnTariff.period =
    Row314RepeatedReturnTariff.sourcePhase) : t%period=sourcePhase := by
  have divides : period∣Row314RepeatedReturnTariff.period := by decide +kernel
  have same : Row314RepeatedReturnTariff.sourcePhase%period=sourcePhase := by decide +kernel
  rw [←same,←known,Nat.mod_mod_of_dvd _ divides]

private theorem contacts (v : ℕ) :
    shortcutStep^[1872] (value B v)=value C v ∧
      shortcutStep^[1872] (9*value B v-1)=9*value C v-1 := by
  have lower : endpoint B 1872=C := by decide +kernel
  have upper' : endpoint (upper B) 1872=upper C := by decide +kernel
  constructor
  · rw [endpoint_value B 1872 v (by decide +kernel),lower]
  · rw [←upper_value B v (by decide +kernel),←upper_value C v (by decide +kernel),
      endpoint_value (upper B) 1872 v (by decide +kernel),upper']

private theorem strict (v : ℕ) : 2^632*value C v<value B v := by
  simp only [value,Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le
    (by decide +kernel : 2^632*C.constant<B.constant)
    (Nat.mul_le_mul_right v (by decide +kernel : 2^632*C.slope≤B.slope))

private theorem helper_address (v : ℕ) : value C v=parent (hC v) :=
  address terminalPhase terminalStride v

private theorem helper_five (v : ℕ) : value C v%2304=2098 := by
  rw [helper_address]
  unfold parent hC
  omega

private theorem helper_not_raised (v : ℕ) : ¬Row314OwnThreeFourFive.Raised (value C v) := by
  rintro (own|four|five|special)
  · exact (by decide : (2098:ℕ)≠1522) ((helper_five v).symm.trans own)
  · have hit : value C v%2304=370 := by
      have e := congrArg (fun b : ℕ => b%2304) four
      rwa [Nat.mod_mod_of_dvd _ (by decide : 2304∣4608)] at e
    exact (by decide : (2098:ℕ)≠370) ((helper_five v).symm.trans hit)
  · have hit : value C v%2304=370 := by
      have e := congrArg (fun b : ℕ => b%2304) five
      rwa [Nat.mod_mod_of_dvd _ (by decide : 2304∣9216)] at e
    exact (by decide : (2098:ℕ)≠370) ((helper_five v).symm.trans hit)
  · have hit : value C v%9437184=2909746 := mod_val C v _ _ (by decide +kernel) (by decide +kernel)
    omega

private theorem legacy_bound (v : ℕ) : Row314MiddleRaise.old (value C v)≤2^632 := by
  let b := value C v
  have five : b%2304=2098 := helper_five v
  have six : b%4608≠946 := by omega
  have one : b%576≠82 := by omega
  rw [Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade six,Row314FlexiblePrice.at_not_one grade one]
  by_cases kept : Row314StratifiedPrice.Keep Row314LocalizedFootprints.LowDonors
      Row314TwoFamilyIndependentFootprints.Donors b
  · exact (Row314StratifiedPrice.at_kept grade five (helper_not_raised v) kept).trans
      (by decide +kernel)
  · rw [Row314StratifiedPrice.at_high grade five (helper_not_raised v) kept] <;> decide +kernel

private theorem promoted_bound (E : ℕ → Prop) (v : ℕ) :
    Row314MiddleRaise.price E (value C v)≤2^632 := by
  by_cases hit : Row314MiddleRaise.Promoted E (value C v)
  · rw [Row314MiddleRaise.on hit] <;> decide +kernel
  · rw [Row314MiddleRaise.off hit]
    exact legacy_bound v

private theorem joint_bound (E : ℕ → Prop) (v : ℕ) :
    Row314ShieldFloor.price' E (value C v)≤2^632 := by
  by_cases hit : Row314ShieldFloor.Promoted' E (value C v)
  · rw [Row314ShieldFloor.on hit] <;> decide +kernel
  · rw [Row314ShieldFloor.off hit]
    exact legacy_bound v

private theorem paid_at_receipt {fee : ℕ → ℕ} (L v : ℕ)
    (positive : 0<fee (value B v)) (bounded : fee (value C v)≤2^632) :
    Paid (Row314TariffBottom.weight Row314FootRank.high fee L) (hB v) := by
  have caller_address : value B v=parent (hB v) := address sourcePhase period v
  have liveB : Live (value B v) := by
    rw [caller_address]
    exact live_chart (by decide +kernel) (by decide +kernel) v
  have liveC : Live (value C v) := by
    rw [helper_address]
    exact live_chart (by decide +kernel) (by decide +kernel) v
  have rowB : value B v%288=82 := by rw [caller_address]; unfold parent; omega
  have rowC : value C v%288=82 := by rw [helper_address]; unfold parent; omega
  have pos : 0<value C v := by rw [helper_address]; unfold parent; omega
  have unit : value C v%9=1 := by rw [helper_address]; unfold parent; omega
  refine Or.inr (Or.inr (Or.inl ⟨value C v,pos,unit,?_,?_,?_⟩))
  · rw [←caller_address]
    change ThreeRow314Price.weight L fee _ (value C v)<ThreeRow314Price.weight L fee _ (value B v)
    rw [ThreeRow314Price.at_open314 liveC rowC,ThreeRow314Price.at_open314 liveB rowB]
    calc
      fee (value C v)*value C v ≤ 2^632*value C v := Nat.mul_le_mul_right _ bounded
      _ < value B v := strict v
      _ ≤ fee (value B v)*value B v := Nat.le_mul_of_pos_left _ positive
  · rw [←caller_address]
    exact ⟨1872,0,(contacts v).1⟩
  · rw [←caller_address]
    exact ⟨1872,0,(contacts v).2⟩

private theorem paid_on_cylinder {fee : ℕ → ℕ} (L t : ℕ) (phase : t%period=sourcePhase)
    (positive : 0<fee (value B (t/period))) (bounded : fee (value C (t/period))≤2^632) :
    Paid (Row314TariffBottom.weight Row314FootRank.high fee L) (7+8*t) := by
  have literal : sourcePhase+period*(t/period)=t := by
    rw [←phase]
    exact Nat.mod_add_div t period
  simpa only [hB,literal] using paid_at_receipt L (t/period) positive bounded

theorem paid_at_promoted_weight {E : ℕ → Prop} {L t : ℕ} (phase : t%period=sourcePhase) :
    Paid (Row314MiddleRaise.weight E L) (7+8*t) :=
  paid_on_cylinder L t phase (Row314MiddleRaise.positive E _) (promoted_bound E _)

theorem paid_at_current_joint {L t : ℕ} (phase : t%period=sourcePhase) :
    Paid (Row314ShieldFloor.joint L) (7+8*t) :=
  paid_on_cylinder L t phase (Row314ShieldFloor.positive Row314MiddleFootprints.Allowed _)
    (joint_bound Row314MiddleFootprints.Allowed _)

#print axioms phase_refines
#print axioms paid_at_promoted_weight
#print axioms paid_at_current_joint
end CollatzConjecture.Row314RepeatedReturnShort
