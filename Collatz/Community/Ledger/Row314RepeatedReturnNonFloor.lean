import Collatz.Community.Ledger.Row314ShieldFloor
import Collatz.Community.Ledger.Row314RepeatedReturnTariff

/-! Seventy repeated returns pay the named companion-five chart at both
promoted tariffs, conditional on the caller being off the old Floor
predicate.  Exact affine data from n-e06fd8a5d1; adapter pattern from
n-223ebcd518 and the landed Row314RepeatedReturnTariff. -/
namespace CollatzConjecture.Row314RepeatedReturnNonFloor

open Function
open Row314CommonRank (parent Guard Paid)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (Donors)
open Row314OwnOneFullGradeTable (grade)
open Row314StratifiedPrice (Keep Middle Floor middleCharge gradeCharge highCharge)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 60000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 5000

def period : ℕ := 2^1696
def sourcePhase : ℕ := 1062294787935096835334779769060620433349077000872272422257636422182490210749418019154178392371179062116561867827368040437631524904637462746395172110641927396822390797675912148669091507290753533895973251702193655582327942260228245930239334096856942502470034538136547351375355994614795565734219029342542425863100274868215078421929785229334591625656249684575181272989402530779083664704985423047734510762874712722125963219099043203614280192215351180621614220636627982547448480999564736796440249228502100696544031982
def terminalPhase : ℕ := 190866908367405658377942930024148589623332140081171439573642758126154621856449809372995373653999629154635292347961226967548115703403632927737624650981974173033211672493842095202487856300166471774911503477266079959575468961886119759418415127134757448906741795184434153214533972871372702545214602557784303367589600892265642284910759039775982
def terminalStride : ℕ := 59049^70 * 2^16
def Bform : Form := ⟨2098+2304*sourcePhase, 2304*period⟩
def Cform : Form := ⟨2098+2304*terminalPhase, 2304*terminalStride⟩
def hB (v : ℕ) := 7+8*(sourcePhase+period*v)
def hC (v : ℕ) := 7+8*(terminalPhase+terminalStride*v)

private theorem address (a m v : ℕ) :
    2098+2304*a+2304*m*v=parent (7+8*(a+m*v)) := by
  unfold parent
  simp only [Nat.mul_add, Nat.mul_assoc]
  omega

private theorem caller_address (v : ℕ) : value Bform v=parent (hB v) :=
  address sourcePhase period v

private theorem helper_address (v : ℕ) : value Cform v=parent (hC v) :=
  address terminalPhase terminalStride v

private theorem live_of_phase {h : ℕ} (phase : h%16=7) : Live (parent h) := by
  refine ⟨Or.inr (Or.inr ⟨h,rfl,?_⟩),Or.inr (by unfold parent; omega)⟩
  change Guard h
  rintro (own|six|⟨g,w,eq,_⟩)
  · change (64:ℕ) ∣ 46+162*h at own
    omega
  · change (128:ℕ) ∣ 56+216*h at six
    omega
  · obtain ⟨k,hk⟩ : (4:ℕ)^4 ∣ 4^(g+11) := pow_dvd_pow 4 (by omega)
    change 4^(g+11)=256*k at hk
    rw [hk,Nat.mul_assoc] at eq
    change 3*(82+288*h)=278+256*(k*w) at eq
    omega

theorem hB_phase (v : ℕ) : hB v % 16 = 7 := by
  have hs : sourcePhase % 16 = 14 := by decide +kernel
  have hp : period % 16 = 0 := by decide +kernel
  have phase : (sourcePhase+period*v)%16 = 14 := by
    rw [Nat.add_mod, Nat.mul_mod, hs, hp, zero_mul, Nat.zero_mod, add_zero]
  unfold hB
  omega

theorem hC_phase (v : ℕ) : hC v % 16 = 7 := by
  have hu : terminalPhase % 16 = 14 := by decide +kernel
  have hp : terminalStride % 16 = 0 := by decide +kernel
  have phase : (terminalPhase+terminalStride*v)%16 = 14 := by
    rw [Nat.add_mod, Nat.mul_mod, hu, hp, zero_mul, Nat.zero_mod, add_zero]
  unfold hC
  omega

theorem caller_residue (v : ℕ) : value Bform v % 9437184 = 2909746 := by
  have hconst : (2098+2304*sourcePhase) % 9437184 = 2909746 := by decide +kernel
  have hdvd : 9437184 ∣ 2304*period*v := by
    refine ⟨2^1684*v, ?_⟩
    unfold period
    rw [show (1696:ℕ) = 12+1684 from rfl, pow_add]
    ring
  obtain ⟨k,hk⟩ := hdvd
  simp only [value, Bform]
  omega

theorem helper_residue (v : ℕ) : value Cform v % 9437184 = 2909746 := by
  have hconst : (2098+2304*terminalPhase) % 9437184 = 2909746 := by decide +kernel
  have hdvd : 9437184 ∣ 2304*terminalStride*v := by
    refine ⟨59049^70*2^4*v, ?_⟩
    unfold terminalStride
    ring
  obtain ⟨k,hk⟩ := hdvd
  simp only [value, Cform]
  omega

private theorem not_raised {b : ℕ} (hmod : b % 9437184 = 2909746) :
    ¬Row314OwnThreeFourFive.Raised b := by
  unfold Row314OwnThreeFourFive.Raised
  omega

private theorem old_eq_stratified {b : ℕ} (hmod : b % 9437184 = 2909746) :
    Row314MiddleRaise.old b = Row314StratifiedPrice.price LowDonors Donors grade b := by
  unfold Row314MiddleRaise.old
  rw [Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_not_one grade (by omega)]

theorem old_helper_le (v : ℕ) : Row314MiddleRaise.old (value Cform v) ≤ 2^632 := by
  have hmod := helper_residue v
  rw [old_eq_stratified hmod]
  by_cases keep : Keep LowDonors Donors (value Cform v)
  · exact (Row314StratifiedPrice.at_kept grade (by omega) (not_raised hmod) keep).trans (by decide)
  · rw [Row314StratifiedPrice.at_high grade (by omega) (not_raised hmod) keep]
    decide

theorem old_caller_ge {v : ℕ}
    (notFloor : ¬Floor LowDonors (value Bform v)) :
    2^65 ≤ Row314MiddleRaise.old (value Bform v) := by
  have hmod := caller_residue v
  rw [old_eq_stratified hmod]
  classical
  unfold Row314StratifiedPrice.price
  rw [if_pos ⟨by omega, not_raised hmod⟩]
  by_cases keep : Keep LowDonors Donors (value Bform v)
  · rw [if_neg (not_not_intro keep), if_neg notFloor]
    split_ifs <;> decide
  · rw [if_pos keep]
    decide

private theorem contacts (v : ℕ) :
    shortcutStep^[1680] (value Bform v)=value Cform v ∧
      shortcutStep^[1680] (9*value Bform v-1)=9*value Cform v-1 := by
  have lower : endpoint Bform 1680=Cform := by decide +kernel
  have upper' : endpoint (upper Bform) 1680=upper Cform := by decide +kernel
  constructor
  · rw [endpoint_value Bform 1680 v (by decide +kernel),lower]
  · rw [←upper_value Bform v (by decide +kernel),←upper_value Cform v (by decide +kernel),
      endpoint_value (upper Bform) 1680 v (by decide +kernel),upper']

theorem strict (v : ℕ) : 2^567*value Cform v < value Bform v := by
  simp only [value,Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le
    (by decide +kernel : 2^567*Cform.constant<Bform.constant)
    (Nat.mul_le_mul_right v (by decide +kernel : 2^567*Cform.slope≤Bform.slope))

private theorem paid_of_fee {fee : ℕ → ℕ} {L v : ℕ}
    (feeC : fee (value Cform v) ≤ 2^632)
    (feeB : 2^65 ≤ fee (value Bform v)) :
    Paid (Row314TariffBottom.weight Row314FootRank.high fee L) (hB v) := by
  have liveB : Live (value Bform v) := by
    rw [caller_address]
    exact live_of_phase (hB_phase v)
  have liveC : Live (value Cform v) := by
    rw [helper_address]
    exact live_of_phase (hC_phase v)
  have rowB : value Bform v%288=82 := by rw [caller_address]; unfold parent; omega
  have rowC : value Cform v%288=82 := by rw [helper_address]; unfold parent; omega
  have pos : 0<value Cform v := by rw [helper_address]; unfold parent; omega
  have unit : value Cform v%9=1 := by
    have hmod := helper_residue v
    omega
  refine Or.inr (Or.inr (Or.inl ⟨value Cform v,pos,unit,?_,?_,?_⟩))
  · rw [←caller_address]
    change ThreeRow314Price.weight L fee _ (value Cform v)<ThreeRow314Price.weight L fee _ (value Bform v)
    rw [ThreeRow314Price.at_open314 liveC rowC,ThreeRow314Price.at_open314 liveB rowB]
    calc
      fee (value Cform v)*value Cform v ≤ 2^632*value Cform v :=
        Nat.mul_le_mul_right _ feeC
      _ = 2^65*(2^567*value Cform v) := by
          rw [←Nat.mul_assoc, ←pow_add]
      _ < 2^65*value Bform v :=
          Nat.mul_lt_mul_of_pos_left (strict v) (by decide)
      _ ≤ fee (value Bform v)*value Bform v :=
          Nat.mul_le_mul_right _ feeB
  · rw [←caller_address]
    exact ⟨1680,0,(contacts v).1⟩
  · rw [←caller_address]
    exact ⟨1680,0,(contacts v).2⟩

theorem paid_at_middleRaise {E : ℕ → Prop} {L v : ℕ}
    (notFloor : ¬Floor LowDonors (value Bform v)) :
    Paid (Row314MiddleRaise.weight E L) (hB v) := by
  apply paid_of_fee (fee:=Row314MiddleRaise.price E)
  · by_cases hit : Row314MiddleRaise.Promoted E (value Cform v)
    · rw [Row314MiddleRaise.on hit]; decide
    · rw [Row314MiddleRaise.off hit]; exact old_helper_le v
  · exact (old_caller_ge notFloor).trans (Row314MiddleRaise.old_le E _)

theorem paid_at_joint {L v : ℕ}
    (notFloor : ¬Floor LowDonors (value Bform v)) :
    Paid (Row314ShieldFloor.joint L) (hB v) := by
  apply paid_of_fee (fee:=Row314ShieldFloor.price' Row314MiddleFootprints.Allowed)
  · by_cases hit : Row314ShieldFloor.Promoted' Row314MiddleFootprints.Allowed (value Cform v)
    · rw [Row314ShieldFloor.on hit]; decide
    · rw [Row314ShieldFloor.off hit]; exact old_helper_le v
  · exact (old_caller_ge notFloor).trans (Row314ShieldFloor.old_le _ _)

/-- Phase form: every t in the 70-repeat cylinder whose physical caller is
off the old Floor predicate is paid at both promoted tariffs.  This is the
conditional subtraction from the companion-five callback: such an h=7+8t
cannot be an unpaid remaining caller at either weight. -/
theorem paid_on_cylinder {E : ℕ → Prop} {L t : ℕ}
    (phase : t % period = sourcePhase)
    (notFloor : ¬Floor LowDonors (2098+2304*t)) :
    Paid (Row314MiddleRaise.weight E L) (7+8*t) ∧
    Paid (Row314ShieldFloor.joint L) (7+8*t) := by
  have literal : sourcePhase+period*(t/period)=t := by
    rw [←phase]
    exact Nat.mod_add_div t period
  have hval : value Bform (t/period) = 2098+2304*t := by
    have expand : value Bform (t/period)
        = 2098+2304*(sourcePhase+period*(t/period)) := by
      simp only [value, Bform]
      ring
    rw [literal] at expand
    exact expand
  have nf : ¬Floor LowDonors (value Bform (t/period)) := hval ▸ notFloor
  constructor
  · simpa only [hB,literal] using paid_at_middleRaise (E:=E) (L:=L) nf
  · simpa only [hB,literal] using paid_at_joint (L:=L) nf

#print axioms contacts
#print axioms old_caller_ge
#print axioms paid_at_middleRaise
#print axioms paid_at_joint
#print axioms paid_on_cylinder
end CollatzConjecture.Row314RepeatedReturnNonFloor
