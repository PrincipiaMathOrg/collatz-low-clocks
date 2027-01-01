import Collatz.Community.Ledger.Row314Cell27TwoFloor
import Collatz.Community.Ledger.Row314DirectChainPrices
import Collatz.Community.Ledger.Row314MiddleFootprints

/-! # Cell 27: the two-Floor path removes a Kept progression from the current Middle callback

Data and Independent-era witnesses of @kelvinleung (n-273fc85a18, n-52137207e3), current-rank
plan of @ryansandford (n-861672c523). For every `z`, with
`index z = 792706982327082321391+2^561·3^20 z` and caller
`B = 82+288·index z = 228299610910199708560690+2^566·3^22 z`:

* `family`: `TriplingAgreementBelowWith (Row314MiddleRaise.weight E L) P B → (P B ↔ P (9B-1))`
  for every promotion `E`, in particular at `Row314MiddleFootprints.weight L`. The two helpers
  `C₁, C₂` are literal `Row314DirectSupport` gates 1 and 5, so `Row314DirectChainPrices.unit`
  gives them unit Floor price at every Middle promotion; the live caller costs at least itself.
* `kept`: `B` is `Row314MiddleFootprints.Kept`: Foot gate `b59049_25773[14]` gives `Keep`, and the
  physical CheapSix buyer `1933136978697350578+2^565·3^12 z` (Used `replace243_119[0]`) with its
  `CarrySix.Edge` makes `Allowed B` false, hence `¬Promoted B`.
* `explicit_location`: `index z` is in `Row314MiddleFootprints.Explicit` (nonspecial, not Six, not
  Checked), so the cut below is a genuine removal.
* `remaining_iff`, `open_steps_iff_remaining`: the whole progression is cut from
  `Row314MiddleFootprints.Remaining`; `¬Paid` and every other guard stay explicit.
-/

namespace CollatzConjecture.Row314Cell27AtMiddle
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314Cell27TwoFloor (caller first second index)
open Row314CommonRank (Paid)
open Row314TariffBottom (parent)
open Row314TwoFamilyIndependentFootprints (CheapSix Checked)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion

set_option maxRecDepth 40000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

/-! ## The purchase at every Middle promotion rank -/

theorem first_donor (z : ℕ) : Row314DirectSupport.Donors (value first z) := by
  rw [Row314Cell27TwoFloor.first_gate]
  exact Row314DirectSupport.Donors.gate1 _

theorem second_donor (z : ℕ) : Row314DirectSupport.Donors (value second z) := by
  rw [Row314Cell27TwoFloor.second_gate]
  exact Row314DirectSupport.Donors.gate5 _

theorem caller_minimum (E : ℕ → Prop) (L z : ℕ) :
    value caller z ≤ Row314MiddleRaise.weight E L (value caller z) := by
  have live := (Row314Cell27TwoFloor.forms_live z).1
  have row : value caller z % 288 = 82 := by
    rw [Row314Cell27TwoFloor.caller_index]; omega
  change _ ≤ ThreeRow314Price.weight L (Row314MiddleRaise.price E) _ _
  rw [ThreeRow314Price.at_open314 live row]
  exact Nat.le_mul_of_pos_left _ (Row314MiddleRaise.positive E _)

/-- Both helpers have weight equal to themselves at every Middle promotion. -/
theorem helper_units (E : ℕ → Prop) (L z : ℕ) :
    Row314MiddleRaise.weight E L (value first z) = value first z ∧
    Row314MiddleRaise.weight E L (value second z) = value second z :=
  ⟨Row314DirectChainPrices.unit (first_donor z) E L, Row314DirectChainPrices.unit (second_donor z) E L⟩

/-- The guarded comparison on the whole progression at every Middle promotion rank. -/
theorem family {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L z : ℕ)
    (below : TriplingAgreementBelowWith (Row314MiddleRaise.weight E L) P (parent (index z))) :
    P (parent (index z)) ↔ P (9 * parent (index z) - 1) := by
  have e : parent (index z) = value caller z := (Row314Cell27TwoFloor.caller_index z).symm
  rw [e] at below ⊢
  exact Row314Cell27TwoFloor.two_helpers inv z (caller_minimum E L z)
    (helper_units E L z).1.le (helper_units E L z).2.le below

/-! ## The progression is Kept and Explicit at the current rank -/

private def usesGate : Gate := ⟨⟨78294074586418,32134205039616⟩,10,false⟩
private def useParameter (z : ℕ) : ℕ := 7104566942+2^556*z
def buyer (z : ℕ) : ℕ := 1933136978697350578+(2^565*3^12)*z

private theorem physical_gate : usesGate ∈ Row314FootRank.b59049_25773 :=
  List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩

theorem caller_foot (z : ℕ) : Row314FootRank.Foot (value caller z) := by
  refine ⟨_,.of59049_25773,usesGate,physical_gate,?_⟩
  exact mod_val caller z _ _ (by decide +kernel) (by decide +kernel)

theorem actual_buyer (z : ℕ) : CheapSix (buyer z) ∧ Row314CarrySix.Edge (buyer z) (value caller z) := by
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

/-- The caller is protected at the current rank: a physical CheapSix buyer makes `Allowed` false. -/
theorem not_allowed (z : ℕ) : ¬ Row314MiddleFootprints.Allowed (value caller z) := fun free =>
  free (Or.inl ⟨buyer z, Or.inl (actual_buyer z).1, (actual_buyer z).2⟩)

theorem kept (z : ℕ) : Row314MiddleFootprints.Kept (value caller z) :=
  ⟨Row314JointPrice.keep_of_foot (caller_foot z), fun pr => not_allowed z pr.2.2.2.2⟩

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

/-- The progression lies in the current explicit obligation set. -/
theorem explicit_location (z : ℕ) : Row314MiddleFootprints.Explicit (index z) := by
  refine ⟨Or.inr ⟨index_five z,?_⟩,?_,no_six z,not_checked z⟩
  · change Row314MiddleFootprints.Kept (82+288*index z)
    rw [←Row314Cell27TwoFloor.caller_index]
    exact kept z
  · have mask := index_mask z
    omega

/-! ## The cut -/

def Selected (h : ℕ) : Prop := ∃ z, h = index z

/-- The MiddleFootprints obligation with the cell-27 progression removed. -/
def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314MiddleFootprints.Explicit h → ¬ Paid (Row314MiddleFootprints.weight L) h →
    ¬ Selected h → TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (parent h) →
      (P (parent h) ↔ P (9 * parent h - 1))

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314MiddleFootprints.Remaining L P ↔ Remaining L P := by
  constructor
  · intro old h ex paid _ below
    exact old h ex.1 ex.2.1 ex.2.2.1 paid ex.2.2.2 below
  · intro next h tight sp six paid extra below
    by_cases cut : Selected h
    · obtain ⟨z,rfl⟩ := cut
      exact family inv Row314MiddleFootprints.Allowed L z below
    · exact next h ⟨tight,sp,six,extra⟩ paid cut below

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (Row314MiddleFootprints.open_steps_iff_remaining big).trans
    (remaining_iff OneFamilyChainEndToEnd.reachesOne_shortcut_invariant L)

#print axioms family
#print axioms kept
#print axioms explicit_location
#print axioms remaining_iff
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314Cell27AtMiddle
