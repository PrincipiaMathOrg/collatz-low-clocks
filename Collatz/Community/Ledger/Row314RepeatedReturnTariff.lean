import Collatz.Community.Ledger.Row314ShieldFloorCuts

/-! The exact affine data come from the published Independent repeated-return
certificate (artifact 3587c3162e8a178315b753b0d66ab5d9, stock source SHA256
8731d205f0141c55378f0559bf2ce3c31b326088a8dad051a7c595f49abf2f71).
The payment proof uses only the public protected tariff interface. -/
namespace CollatzConjecture.Row314RepeatedReturnTariff

open Function
open Row314CommonRank (parent Guard Paid)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 60000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 5000

def period : ℕ := 2^2440
def sourcePhase : ℕ := 237606217440637680012131399083666006220657661387353764221065742839714320721119724590877226707115083707023460914421942688740782121238254488043202413015774831323670973276916021044359263776155822779929954983628721741919231142154810099610270757909790093781582142765985486454738945950970603178834138436705732838136036740087842588361545476733136746192304879248142648801930695178630817359137360750953291839970159119098688096318631542863764924408309548897774729001866860963534224920775050369180485003019588285817405326317509859028467730265069450430970353990063436700410731597607619980132284264621321975891869743095710639309686108191533306266936190026832016814037306403971999035613859722935749677320473981287159795943813858211689966379834520814
def terminalPhase : ℕ := 3729199162435828119602757958439420558520769585402357242086694521967034009311240252555661985309315891672539245560703896657753138509904414032435297153272922529373453444403237484483083017125254466115315210202202427171581202930875173010780057646067815509799099801127652924110149141925801040030810044180861740902420905101115406790477097008775310070562048646978790489865564838702930434918804402485168169014940569484994706190149819328130301235381656276386905790086047294289956426243118447178990
def terminalStride : ℕ := 59049^101 * 2^16
def B : Form := ⟨2098+2304*sourcePhase, 2304*period⟩
def C : Form := ⟨2098+2304*terminalPhase, 2304*terminalStride⟩
def hB (v : ℕ) := 7+8*(sourcePhase+period*v)
def hC (v : ℕ) := 7+8*(terminalPhase+terminalStride*v)

private theorem address (a m v : ℕ) :
    2098+2304*a+2304*m*v=parent (7+8*(a+m*v)) := by
  unfold parent
  simp only [Nat.mul_add, Nat.mul_assoc]
  omega

private theorem caller_address (v : ℕ) : value B v=parent (hB v) :=
  address sourcePhase period v

private theorem helper_address (v : ℕ) : value C v=parent (hC v) :=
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

private theorem live_chart {a m : ℕ} (ha : a%16=14) (hm : m%16=0) (v : ℕ) :
    Live (parent (7+8*(a+m*v))) := by
  apply live_of_phase
  have phase : (a+m*v)%16=14 := by
    rw [Nat.add_mod,Nat.mul_mod,ha,hm,zero_mul,Nat.zero_mod,add_zero]
  omega

private theorem contacts (v : ℕ) :
    shortcutStep^[2424] (value B v)=value C v ∧
      shortcutStep^[2424] (9*value B v-1)=9*value C v-1 := by
  have lower : endpoint B 2424=C := by decide +kernel
  have upper' : endpoint (upper B) 2424=upper C := by decide +kernel
  constructor
  · rw [endpoint_value B 2424 v (by decide +kernel),lower]
  · rw [←upper_value B v (by decide +kernel),←upper_value C v (by decide +kernel),
      endpoint_value (upper B) 2424 v (by decide +kernel),upper']

private theorem strict (v : ℕ) : 2^807*value C v<value B v := by
  simp only [value,Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le
    (by decide +kernel : 2^807*C.constant<B.constant)
    (Nat.mul_le_mul_right v (by decide +kernel : 2^807*C.slope≤B.slope))

private theorem paid_at_receipt {fee : ℕ → ℕ}
    (tariff : Row314TariffBottom.Protected Row314FootRank.high fee)
    (positive : ∀ n, 0<fee n) (L v : ℕ) :
    Paid (Row314TariffBottom.weight Row314FootRank.high fee L) (hB v) := by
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
  have bounded : fee (value C v)≤2^807 := (tariff.bounded _).trans (by decide +kernel)
  refine Or.inr (Or.inr (Or.inl ⟨value C v,pos,unit,?_,?_,?_⟩))
  · rw [←caller_address]
    change ThreeRow314Price.weight L fee _ (value C v)<ThreeRow314Price.weight L fee _ (value B v)
    rw [ThreeRow314Price.at_open314 liveC rowC,ThreeRow314Price.at_open314 liveB rowB]
    calc
      fee (value C v)*value C v ≤ 2^807*value C v := Nat.mul_le_mul_right _ bounded
      _ < value B v := strict v
      _ ≤ fee (value B v)*value B v := Nat.le_mul_of_pos_left _ (positive _)
  · rw [←caller_address]
    exact ⟨2424,0,(contacts v).1⟩
  · rw [←caller_address]
    exact ⟨2424,0,(contacts v).2⟩

/-- The same literal phase is paid for any protected tariff with positive fees. -/
theorem paid_on_cylinder {fee : ℕ → ℕ} (tariff : Row314TariffBottom.Protected Row314FootRank.high fee)
    (positive : ∀ n, 0<fee n) (L t : ℕ) (phase : t%period=sourcePhase) :
    Paid (Row314TariffBottom.weight Row314FootRank.high fee L) (7+8*t) := by
  have literal : sourcePhase+period*(t/period)=t := by
    rw [←phase]
    exact Nat.mod_add_div t period
  simpa only [hB,literal] using paid_at_receipt tariff positive L (t/period)

theorem paid_at_promoted_weight {E : ℕ → Prop} {L t : ℕ} (phase : t%period=sourcePhase) :
    Paid (Row314MiddleRaise.weight E L) (7+8*t) :=
  paid_on_cylinder (Row314MiddleRaise.protected_tariff E) (Row314MiddleRaise.positive E) L t phase

theorem paid_at_current_joint {L t : ℕ} (phase : t%period=sourcePhase) :
    Paid (Row314ShieldFloor.joint L) (7+8*t) :=
  paid_on_cylinder (Row314ShieldFloor.protected_tariff Row314MiddleFootprints.Allowed)
    (Row314ShieldFloor.positive Row314MiddleFootprints.Allowed) L t phase

#print axioms contacts
#print axioms paid_on_cylinder
#print axioms paid_at_promoted_weight
#print axioms paid_at_current_joint
end CollatzConjecture.Row314RepeatedReturnTariff
