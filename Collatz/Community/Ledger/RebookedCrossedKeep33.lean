import Collatz.Community.Ledger.Row314RebookedCrossedCells1533Fees
import Collatz.Community.Ledger.Row314BuyerFootprints
import Collatz.Community.Ledger.Original54CrossedRank

namespace CollatzConjecture.RebookedCrossedKeep33
open ThreeHeightSixGateCertificates (Gate)
open Row314LocalizedFootprints (Checked LowDonors GradedDonors)
open Row314RebookedFootprints (Shield)
open Row314OwnOneFullGradeTable (grade)
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
set_option maxRecDepth 40000
set_option maxHeartbeats 30000000

def B (r : ℕ) := 5536026700107058+6232805962420322304*r
def D (r : ℕ) := 1662683312045458+1871953121312243712*r
def h (r : ℕ) := 19222314930927+21641687369515008*r

theorem B_eq (r : ℕ) : Original54Crossed.B 33 (17+19683*r) = B r := by
  change 152817770515762+316659348799488*(17+19683*r) = B r
  unfold B
  omega

theorem D_eq (r : ℕ) : Original54Crossed.D 33 (17+19683*r) = D r := by
  change 45897097428370+95105071448064*(17+19683*r) = D r
  unfold D
  omega

theorem parent_eq (r : ℕ) : B r = 82+288*h r := by unfold B h; omega

private theorem mod_affine (r : ℕ) {a s m : ℕ} (dvd : m ∣ s) :
    (a+s*r)%m=a%m := by
  obtain ⟨k,rfl⟩ := dvd
  rw [Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem caller_row (r : ℕ) : B r%2304=2098 := by
  unfold B
  rw [mod_affine r (by decide +kernel : 2304 ∣ 6232805962420322304)]

theorem donor_row (r : ℕ) : D r%576=82 := by
  unfold D
  rw [mod_affine r (by decide +kernel : 576 ∣ 1871953121312243712)]

theorem graded (r : ℕ) : GradedDonors (B r) := by
  refine ⟨caller_row r,Row314JointOwnOne.tickets729_488,.book729_488,
    Row314JointOwnOne.tickets729_488[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change B r%725594112=1211456818%725594112
  unfold B
  rw [mod_affine r (by decide +kernel : 725594112 ∣ 6232805962420322304)]

theorem kept (r : ℕ) : Row314StratifiedPrice.Keep LowDonors GradedDonors (B r) :=
  Row314JointPrice.keep_of_extra (Or.inr (graded r))

theorem shielded (r : ℕ) : Shield (D r) := by
  unfold D
  exact Shield.seed (Or.inl
    (Row314RebookedCrossedCells1533Fees.legacy33 _ r (by decide) (by decide)))

def Apart (a s c m : ℕ) : Prop := a % Nat.gcd s m ≠ c % Nat.gcd s m
instance (a s c m : ℕ) : Decidable (Apart a s c m) := by unfold Apart; infer_instance

theorem separate (r : ℕ) {a s c m : ℕ} (apart : Apart a s c m) :
    (a+s*r) % m ≠ c % m :=
  Row314RebookedCrossedCells1533Fees.avoid apart r

private def rejects (c m : ℕ) : Bool := decide (Apart 5536026700107058 6232805962420322304 c m)

private theorem no_gate (r : ℕ) {gs : List Gate} {g : Gate} (member : g ∈ gs)
    (all : gs.all (fun x => rejects x.form.constant x.form.slope) = true) :
    B r%g.form.slope≠g.form.constant%g.form.slope := by
  have apart : Apart 5536026700107058 6232805962420322304 g.form.constant g.form.slope :=
    of_decide_eq_true (List.all_eq_true.mp all g member)
  exact separate r apart

private theorem no_interior_donor (r : ℕ) : ¬Row314JointInterior.Donors (B r) := by
  rintro ⟨rs,tag,g,member,hit⟩
  have no : rs.all (fun x => rejects x.gate.form.constant x.gate.form.slope) = true := by
    cases tag <;> decide +kernel
  have apart : Apart 5536026700107058 6232805962420322304 g.gate.form.constant g.gate.form.slope :=
    of_decide_eq_true (List.all_eq_true.mp no g member)
  exact separate r apart hit

theorem not_low (r : ℕ) : ¬LowDonors (B r) := by
  intro low
  rcases Row314LocalizedFootprints.lowDonors_subset low with cheap|interior
  · obtain ⟨gs,tag,g,mem,hit⟩ := cheap
    have no : gs.all (fun x => rejects x.form.constant x.form.slope) = true := by
      cases tag <;> decide +kernel
    exact no_gate r mem no hit
  · exact no_interior_donor r interior

theorem not_foot (r : ℕ) : ¬Row314FootRank.Foot (B r) := by
  rintro ⟨gs,tag,g,mem,hit⟩
  have no : gs.all (fun x => rejects x.form.constant x.form.slope) = true := by
    cases tag <;> decide +kernel
  exact no_gate r mem no hit

private theorem no_image {A : ℕ → Prop} (r : ℕ) :
    ¬Row314StratifiedPrice.Image A (B r) := by
  rintro ⟨t,e,_⟩
  change B r=82+288*(1007+1728*t) at e
  rw [parent_eq] at e
  unfold h at e
  omega

theorem not_floor (r : ℕ) : ¬Row314StratifiedPrice.Floor LowDonors (B r) := by
  rintro (low|⟨t,e,_⟩|image)
  · exact not_low r low
  · change B r=82+288*(127+288*t) at e
    rw [parent_eq] at e
    unfold h at e
    omega
  · exact no_image r image

theorem not_middle (r : ℕ) : ¬Row314StratifiedPrice.Middle (B r) := by
  rintro (foot|image)
  · exact not_foot r foot
  · exact no_image r image

theorem not_raised (r : ℕ) : ¬Row314OwnThreeFourFive.Raised (B r) := by
  unfold Row314OwnThreeFourFive.Raised B
  omega

private noncomputable abbrev fee :=
  Row314FlexiblePrice.price Shield LowDonors GradedDonors grade

theorem caller_fee (r : ℕ) : fee (B r) = 2^94 := by
  show Row314FlexiblePrice.price Shield LowDonors GradedDonors grade (B r) = 2^94
  rw [Row314FlexiblePrice.at_not_one grade (show B r%576≠82 by
    have five := caller_row r; omega)]
  have row : B r % 2304 = 2098 ∧ ¬Row314OwnThreeFourFive.Raised (B r) :=
    ⟨caller_row r, not_raised r⟩
  simp only [Row314StratifiedPrice.price, ite_eq_left row,
    ite_eq_right (not_not_intro (kept r)), ite_eq_right (not_floor r), ite_eq_right (not_middle r),
    Row314StratifiedPrice.gradeCharge]

theorem donor_fee (r : ℕ) : fee (D r) = 2^30 := by
  exact Row314FlexiblePrice.at_low grade (donor_row r) (shielded r)

theorem not_special (r : ℕ) : h r%32768≠20871 := by unfold h; omega

theorem not_six (r : ℕ) : ¬Row314CompSixCuts.Six (h r) := by
  unfold Row314CompSixCuts.Six h
  rintro ⟨t,(e|e|e|e|e|e)⟩ <;> omega

private theorem interior_even {i : ℕ} (known : Row314JointInterior.Interior i) : i%2=0 := by
  rcases known with p|p|p
  · unfold Row314JointInterior.Part0 at p
    omega
  · unfold Row314JointInterior.Part1 at p
    omega
  · unfold Row314JointInterior.Part2 at p
    omega

theorem not_checked (r : ℕ) : ¬Checked (h r) := by
  have odd : h r%2=1 := by unfold h; omega
  rintro (cheap|splice|interior|⟨v,e,direct|virtual⟩)
  · have even := cheap_even cheap
    omega
  · have even := splice_even splice
    omega
  · have even := interior_even interior
    omega
  · rcases direct with first|more
    · cases first <;> unfold h at e <;> omega
    · cases more <;> unfold h at e <;> omega
  · cases virtual <;> unfold h at e <;> omega

theorem crossed (L r : ℕ) :
    Original54CrossedRank.Swapped (Row314FlexibleCriterion.Here Shield L) (B r) := by
  have hpos : 0<fee (Original54Crossed.B 33 (17+19683*r)) := by
    rw [B_eq,caller_fee]
    decide +kernel
  have ratio : fee (Original54Crossed.D 33 (17+19683*r)) ≤
      (Original54Crossed.cell 33).margin * fee (Original54Crossed.B 33 (17+19683*r)) := by
    rw [D_eq,B_eq,donor_fee,caller_fee]
    decide +kernel
  have pay := Original54CrossedRank.weighted L (Row314TariffBottom.ceiling Row314FootRank.high)
    fee 33 (17+19683*r) hpos ratio
  rw [B_eq] at pay
  exact pay

#print axioms crossed
#print axioms caller_fee
#print axioms not_checked
end CollatzConjecture.RebookedCrossedKeep33

namespace CollatzConjecture.RebookedCrossedKeep33Reduction

open RebookedCrossedKeep33 (B D h B_eq D_eq parent_eq crossed caller_row donor_row not_raised not_floor not_middle)
open Row314LocalizedFootprints (Checked LowDonors GradedDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314RebookedFootprints (Shield)
open Row314RebookedCrossedCells1533 (SparseCallbackCut)
open Original54CrossedRank (Swapped)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- The fourth crossed family has cell 33 and parameter q = 17 + 19683 r. -/
def Cut (k : ℕ) : Prop := ∃ r, k = h r

theorem disjoint_prior_cuts {k : ℕ} (cut : Cut k) :
    ¬Row314RebookedCrossedCells1533.Cut k := by
  obtain ⟨r, rfl⟩ := cut
  rintro ⟨t, same | same | same⟩
  · unfold h Row314RebookedCrossedCells1533.h15 at same
    omega
  · unfold h Row314RebookedCrossedCells1533.h33a at same
    omega
  · unfold h Row314RebookedCrossedCells1533.h33b at same
    omega

theorem swapped_on_cut (L : ℕ) {k : ℕ} (cut : Cut k) :
    Swapped (Row314FlexibleCriterion.Here Shield L) (82+288*k) := by
  obtain ⟨r, rfl⟩ := cut
  rw [← parent_eq r]
  exact crossed L r

/-- The three previously proved cuts and the cell-33 q = 17 + 19683 r family. -/
abbrev RemainingFour (L : ℕ) (P : ℕ → Prop) :=
  SparseCallbackCut (Row314FlexibleCriterion.Here Shield L)
    Shield (Row314StratifiedPrice.Keep LowDonors GradedDonors)
    Row314CompSixCuts.Six (fun k => Checked k ∨ Cut k) P

theorem prior_cuts_iff_four {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    SparseCallbackCut (Row314FlexibleCriterion.Here Shield L)
      Shield (Row314StratifiedPrice.Keep LowDonors GradedDonors)
      Row314CompSixCuts.Six Checked P ↔ RemainingFour L P := by
  constructor
  · intro old k shape special six paid checked prior below
    exact old k shape special six paid (fun hit => checked (Or.inl hit)) prior below
  · intro new k shape special six paid checked prior below
    by_cases cut : Cut k
    · exact Original54CrossedRank.buy inv (swapped_on_cut L cut) below
    · exact new k shape special six paid (fun hit => hit.elim checked cut) prior below

theorem open_steps_iff_four {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ RemainingFour L ReachesOne :=
  (Row314RebookedCrossedCells1533Fees.open_steps_iff_cut big).trans
    (prior_cuts_iff_four invariant L)

theorem collatz_iff_four {L : ℕ} (big : 2^77 < L) :
    (∀ n : ℕ, 0<n → ReachesOne n) ↔ RemainingFour L ReachesOne :=
  (Row314RebookedCrossedCells1533Fees.collatz_iff_cut big).trans
    (prior_cuts_iff_four invariant L)

private theorem not_independent_keep (r : ℕ) :
    ¬Row314StratifiedPrice.Keep LowDonors Row314TwoFamilyIndependentFootprints.Donors (B r) := by
  intro kept
  exact ((Row314TwoFamilyIndependentFootprints.protected_five_iff (B r)).mp kept).elim
    (not_floor r) (not_middle r)

/-- The live Middle callback already excludes the entire grade-only family. -/
theorem middle_not_kept (r : ℕ) : ¬Row314MiddleFootprints.Kept (B r) := by
  intro kept
  exact not_independent_keep r kept.1

theorem outside_middle_callback (r : ℕ) :
    ¬Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield
      Row314MiddleFootprints.Kept (h r) := by
  rintro (⟨even, _⟩ | ⟨_, kept⟩)
  · unfold h at even
    omega
  · apply middle_not_kept r
    rw [parent_eq r]
    exact kept

theorem outside_buyer_callback (L r : ℕ) :
    ¬Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield
      (Row314BuyerFootprints.Kept L) (h r) := by
  rintro (⟨even, _⟩ | ⟨_, kept⟩)
  · unfold h at even
    omega
  · apply not_independent_keep r
    rw [parent_eq r]
    exact kept.1

noncomputable abbrev buyerFee (L : ℕ) :=
  Row314MiddleRaise.price (Row314BuyerFootprints.Allowed L)

theorem buyer_caller_fee (L r : ℕ) : buyerFee L (B r) = Row314StratifiedPrice.highCharge := by
  show Row314MiddleRaise.price (Row314BuyerFootprints.Allowed L) (B r) = _
  rw [Row314MiddleRaise.off (fun promoted => not_middle r promoted.2.2.1)]
  unfold Row314MiddleRaise.old
  have five := caller_row r
  rw [Row314TwoFamilyPrice.off_six grade (by omega : B r % 4608 ≠ 946),
    Row314FlexiblePrice.at_not_one grade (by omega : B r % 576 ≠ 82)]
  exact Row314StratifiedPrice.at_high grade five (not_raised r) (not_independent_keep r)

set_option exponentiation.threshold 2048 in
theorem buyer_donor_cap (L r : ℕ) : buyerFee L (D r) ≤ 2^352 := by
  show Row314MiddleRaise.price (Row314BuyerFootprints.Allowed L) (D r) ≤ _
  have one := donor_row r
  rw [Row314MiddleRaise.non_five (by omega : D r % 2304 ≠ 2098)]
  unfold Row314MiddleRaise.old
  rw [Row314TwoFamilyPrice.off_six grade (by omega : D r % 4608 ≠ 946)]
  exact (Row314FlexiblePrice.own_cap grade one).trans
    ((Row314FootRank.factor_mono (Row314TwoFamilyPrice.grade_bound _)).trans (by decide +kernel))

set_option exponentiation.threshold 2048 in
theorem buyer_crossed (L r : ℕ) :
    Swapped (Row314BuyerFootprints.weight L) (B r) := by
  have pos : 0 < buyerFee L (Original54Crossed.B 33 (17+19683*r)) :=
    Row314MiddleRaise.positive _ _
  have ratio : buyerFee L (Original54Crossed.D 33 (17+19683*r)) ≤
      (Original54Crossed.cell 33).margin * buyerFee L (Original54Crossed.B 33 (17+19683*r)) := by
    rw [D_eq, B_eq, buyer_caller_fee]
    exact (buyer_donor_cap L r).trans (by decide +kernel)
  have paid := Original54CrossedRank.weighted L (Row314TariffBottom.ceiling Row314FootRank.high)
    (buyerFee L) 33 (17+19683*r) pos ratio
  rw [B_eq] at paid
  exact paid

#print axioms open_steps_iff_four
#print axioms collatz_iff_four
#print axioms outside_middle_callback
#print axioms outside_buyer_callback
#print axioms buyer_crossed
end CollatzConjecture.RebookedCrossedKeep33Reduction
