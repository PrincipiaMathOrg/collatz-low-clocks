import Collatz.Community.Ledger.Row314Cell27RankMargins
import Collatz.Community.Ledger.Row314MiddleFootprints
import Collatz.Community.Ledger.TwoHelperCatalog

/-! Apply the two-Floor path of Row314Cell27TwoFloor at the actual
Middle rank. The physical buyer certificate and
the checked-cut residues come from findings n-273fc85a18 and n-52137207e3. -/
namespace CollatzConjecture.Row314Cell27Middle

open ThreeHeightSixGateCertificates (Form Gate value)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314Cell27TwoFloor (caller first second index)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors Checked)
open Row314TariffBottom (parent Goal)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 40000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

private theorem first_donor (z : ℕ) : Row314DirectSupport.Donors (value first z) := by
  rw [Row314Cell27TwoFloor.first_gate]
  exact Row314DirectSupport.Donors.gate1 _

private theorem second_donor (z : ℕ) : Row314DirectSupport.Donors (value second z) := by
  rw [Row314Cell27TwoFloor.second_gate]
  exact Row314DirectSupport.Donors.gate5 _

private def usesGate : Gate := ⟨⟨78294074586418,32134205039616⟩,10,false⟩
private def useParameter (z : ℕ) : ℕ := 7104566942+2^556*z
private def buyer (z : ℕ) : ℕ := 1933136978697350578+(2^565*3^12)*z

private theorem physical_gate : usesGate ∈ Row314FootRank.b59049_25773 :=
  List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩

private theorem caller_foot (z : ℕ) : Row314FootRank.Foot (value caller z) := by
  refine ⟨_,.of59049_25773,usesGate,physical_gate,?_⟩
  exact mod_val caller z _ _ (by decide +kernel) (by decide +kernel)

private theorem actual_buyer (z : ℕ) : CheapSix (buyer z) ∧ Row314CarrySix.Edge (buyer z) (value caller z) := by
  have phase : buyer z%4608=946 :=
    mod_val ⟨1933136978697350578,2^565*3^12⟩ z _ _ (by decide) (by decide +kernel)
  constructor
  · apply Or.inl
    let g : Row314FootOne.Ticket := ⟨⟨⟨1977778,1327104⟩,14,false⟩,0,1⟩
    have mem : g ∈ Row314IndependentOwnOne.replace243_119 :=
      List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
    refine ⟨phase,_,.breplace243_119,g,mem,1456658241325+(2^551*3^8)*z,?_⟩
    change 1933136978697350578+(2^565*3^12)*z=
      1977778+1327104*(1456658241325+(2^551*3^8)*z)
    norm_num
    omega
  · refine ⟨⟨662958514,272097792⟩,_,.b59049_25773,usesGate,physical_gate,useParameter z,?_⟩
    constructor
    · change 1933136978697350578+(2^565*3^12)*z = 662958514+272097792*(7104566942+2^556*z)
      norm_num
      omega
    · change 228299610910199708560690+(2^566*3^22)*z = 78294074586418+32134205039616*(7104566942+2^556*z)
      norm_num
      omega

private theorem direct_key {E : ℕ → Prop} {b : ℕ} (L : ℕ) (live : Live b) (donor : Row314DirectSupport.Donors b) :
    Row314MiddleRaise.weight E L b = b := by
  have phase : b%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised b := by
    cases donor <;> unfold Row314OwnThreeFourFive.Raised <;> omega
  have low : LowDonors b := Or.inr (Or.inr (Or.inl donor))
  change ThreeRow314Price.weight L _ _ b=b
  rw [ThreeRow314Price.at_open314 live (by omega : b%288=82),
    Row314MiddleRaise.at_floor (Or.inl low),Row314MiddleRaise.old,
    Row314TwoFamilyPrice.off_six grade (by omega : b%4608≠946),
    Row314FlexiblePrice.at_not_one grade (by omega : b%576≠82),
    Row314StratifiedPrice.of_A grade phase.1 phase.2 low, Nat.one_mul]

private theorem caller_lower {E : ℕ → Prop} {b : ℕ} (L : ℕ) (live : Live b) (row : b%288=82) : b ≤ Row314MiddleRaise.weight E L b := by
  change b ≤ ThreeRow314Price.weight L _ _ b
  rw [ThreeRow314Price.at_open314 live row]
  exact Nat.le_mul_of_pos_left _ (Row314MiddleRaise.positive _ _)

theorem family_paid {E : ℕ → Prop} {L : ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) :
    Goal (Row314MiddleRaise.weight E L) P (index z) := by
  intro below
  obtain ⟨active, live1, live2⟩ := Row314Cell27TwoFloor.forms_live z
  have row : value caller z % 288 = 82 := mod_val caller z _ _ (by decide) (by decide +kernel)
  have cap := caller_lower (E:=E) L active row
  have fee1 := direct_key (E:=E) L live1 (first_donor z)
  have fee2 := direct_key (E:=E) L live2 (second_donor z)
  change TriplingAgreementBelowWith (Row314MiddleRaise.weight E L) P (82 + 288 * index z) at below
  change Q P (82 + 288 * index z)
  rw [← Row314Cell27TwoFloor.caller_index] at below ⊢
  exact Row314Cell27RankMargins.of_actual_rank inv z
    (fee1.trans_lt ((Nat.le_mul_of_pos_left _ (by decide : 0 < 61)).trans_lt
      ((Row314Cell27RankMargins.first_margin z).trans_le cap)))
    (fee2.trans_lt ((Nat.le_mul_of_pos_left _ (by decide : 0 < 831)).trans_lt
      ((Row314Cell27RankMargins.second_margin z).trans_le cap))) below

private def indexForm : Form := ⟨792706982327082321391,2^561*3^20⟩
private def phaseForm : Form := ⟨99088372790885290173,2^558*3^20⟩

private theorem index_five (z : ℕ) : index z%8=7 :=
  mod_val indexForm z _ _ (by decide) (by decide +kernel)

private theorem index_odd (z : ℕ) : index z%2=1 :=
  mod_val indexForm z _ _ (by decide) (by decide +kernel)

private theorem index_mask (z : ℕ) : index z%32768=1519 :=
  mod_val indexForm z _ _ (by decide) (by decide +kernel)

private theorem six_mask (z : ℕ) : index z%663552=566767 :=
  mod_val indexForm z _ _ (by decide) (by decide +kernel)

private theorem no_six (z : ℕ) : ¬ Row314CompSixCuts.Six (index z) := by
  have mod := six_mask z
  rintro ⟨t,h|h|h|h|h|h⟩ <;> omega

private theorem phase_value {z v : ℕ} (h : index z=7+8*v) : v=value phaseForm z := by
  change 792706982327082321391+(2^561*3^20)*z=7+8*v at h
  change v=99088372790885290173+(2^558*3^20)*z
  have slope : (2:ℕ)^561*3^20 = 8*(2^558*3^20) := by decide +kernel
  rw [slope,Nat.mul_assoc] at h
  omega

theorem not_checked (z : ℕ) : ¬Checked (index z) := by
  rintro (cheap|splice|inside|⟨v,shape,found⟩)
  · have even := cheap_even cheap
    have odd := index_odd z
    omega
  · have even := splice_even splice
    have odd := index_odd z
    omega
  · have even := interior_even inside
    have odd := index_odd z
    omega
  have residue : v%55037657088=4667412669 := by
    rw [phase_value shape]
    exact mod_val phaseForm z _ _ (by decide) (by decide +kernel)
  rcases found with (direct|more)|virtual
  · cases direct <;> omega
  · cases more <;> omega
  · cases virtual <;> omega


private theorem base_keep (z : ℕ) :
    Row314StratifiedPrice.Keep LowDonors Donors (value caller z) :=
  Row314JointPrice.keep_of_foot (caller_foot z)

theorem middle_kept (z : ℕ) : Row314MiddleFootprints.Kept (value caller z) := by
  obtain ⟨low, edge⟩ := actual_buyer z
  exact ⟨base_keep z, fun h => h.2.2.2.2 (Or.inl ⟨buyer z, Or.inl low, edge⟩)⟩

private theorem not_special (z : ℕ) : index z % 32768 ≠ 20871 := by
  rw [index_mask]
  decide

theorem middle_explicit (z : ℕ) : Row314MiddleFootprints.Explicit (index z) := by
  refine ⟨Or.inr ⟨index_five z, ?_⟩, not_special z, no_six z, not_checked z⟩
  change Row314MiddleFootprints.Kept (82 + 288 * index z)
  rw [← Row314Cell27TwoFloor.caller_index]
  exact middle_kept z

theorem different_from_catalog (z : ℕ) (i : Fin 10) (t : ℕ) :
    value caller z ≠ TwoHelperCatalog.B i t := by
  intro eq
  have hc : value caller z % 55296 = 50482 :=
    mod_val caller z _ _ (by decide) (by decide +kernel)
  have hb : TwoHelperCatalog.B i t % 55296 = TwoHelperCatalog.baseB i % 55296 :=
    mod_val ⟨TwoHelperCatalog.baseB i, TwoHelperCatalog.stepB i⟩ t _ _ rfl
      (by fin_cases i <;> decide +kernel)
  have different : TwoHelperCatalog.baseB i % 55296 ≠ 50482 := by
    fin_cases i <;> decide +kernel
  rw [eq, hb] at hc
  exact different hc

theorem outside_replay_lane (z : ℕ) : index z % 1024 = 495 :=
  mod_val indexForm z _ _ (by decide) (by decide +kernel)

def Cut (h : ℕ) : Prop := ∃ z : ℕ, h = index z

def MiddleRemaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314MiddleFootprints.Explicit h →
    ¬Row314CommonRank.Paid (Row314MiddleFootprints.weight L) h → ¬Cut h →
    Goal (Row314MiddleFootprints.weight L) P h

theorem middle_remaining_iff (L : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314MiddleFootprints.Remaining L P ↔ MiddleRemaining L P := by
  constructor
  · intro old h ⟨tight, sp, six, checked⟩ paid _
    exact old h tight sp six paid checked
  · intro remaining h tight sp six paid checked
    by_cases cut : Cut h
    · obtain ⟨z, rfl⟩ := cut
      exact family_paid inv z
    · exact remaining h ⟨tight, sp, six, checked⟩ paid cut

theorem open_steps_iff_middle_remaining {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ MiddleRemaining L ReachesOne :=
  (Row314MiddleFootprints.open_steps_iff_remaining big).trans (middle_remaining_iff L invariant)

#print axioms family_paid
#print axioms middle_explicit
#print axioms different_from_catalog
#print axioms outside_replay_lane
#print axioms open_steps_iff_middle_remaining
end CollatzConjecture.Row314Cell27Middle
