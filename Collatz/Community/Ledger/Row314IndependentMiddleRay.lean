import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

namespace CollatzConjecture.Row314IndependentMiddleRay

open Row314CommonRank (parent Guard Paid)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates (Form Gate value endpoint upper Avoids)
open private endpoint_value upper_value avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private floor_subset from Collatz.Community.Ledger.Row314LocalizedFootprints

set_option maxRecDepth 20000

noncomputable abbrev oldFee := Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade
noncomputable abbrev oldWeight := Row314TwoFamilyIndependentFootprints.weight
abbrev Keep := Row314StratifiedPrice.Keep LowDonors Donors

def hB (v : ℕ) : ℕ := 15880305403815 + 22568879259648*v
def hC (v : ℕ) : ℕ := 803033715234906 + 1141260857376768*v
def B : Form := ⟨4573527956298802,6499837226778624⟩
def C : Form := ⟨231273709987653010,328683126924509184⟩

private theorem B_address (v : ℕ) : value B v = parent (hB v) := by
  simp only [B, value, parent, hB]
  omega

private theorem C_address (v : ℕ) : value C v = parent (hC v) := by
  simp only [C, value, parent, hC]
  omega

private theorem low_meets (v : ℕ) :
    Row314SmallerTransfers.Meets (value B v) (value C v) := by
  have eq : endpoint B 11 = endpoint C 23 := by decide +kernel
  refine ⟨11,23,?_⟩
  rw [endpoint_value B 11 v (by decide +kernel), endpoint_value C 23 v (by decide +kernel), eq]

private theorem high_meets (v : ℕ) :
    Row314SmallerTransfers.Meets (9*value B v-1) (9*value C v-1) := by
  have eq : endpoint (upper B) 11 = endpoint (upper C) 23 := by decide +kernel
  refine ⟨11,23,?_⟩
  rw [← upper_value B v (by decide +kernel), ← upper_value C v (by decide +kernel),
    endpoint_value (upper B) 11 v (by decide +kernel),
    endpoint_value (upper C) 23 v (by decide +kernel), eq]

theorem paid_of_lower {L : ℕ} (v : ℕ)
    (lower : oldWeight L (value C v) < oldWeight L (value B v)) :
    Paid (Row314TwoFamilyIndependentFootprints.weight L) (hB v) := by
  have eq := B_address v
  change Paid (oldWeight L) (hB v)
  have pos : 0 < value C v := by simp only [C, value]; omega
  have unit : value C v % 9 = 1 := by simp only [C, value]; omega
  refine Or.inr (Or.inr (Or.inl ⟨value C v, pos, unit, ?_, ?_, ?_⟩))
  · rw [← eq]; exact lower
  · rw [← eq]; exact low_meets v
  · rw [← eq]; exact high_meets v

theorem size (v : ℕ) : value C v ≤ 51 * value B v := by
  simp only [B, C, value]
  omega

private theorem guard {h : ℕ} (shape : h % 2 = 0 ∨ h % 16 = 7) : Guard h := by
  rintro (own | comp | ⟨g,w,eq,_⟩)
  · change (64 : ℕ) ∣ 46+162*h at own
    rcases shape with even | five <;> omega
  · change (128 : ℕ) ∣ 56+216*h at comp
    rcases shape with even | five <;> omega
  · obtain ⟨k,hk⟩ : (4 : ℕ)^4 ∣ 4^(g+11) := pow_dvd_pow 4 (by omega)
    change 4^(g+11) = 256*k at hk
    rw [hk, Nat.mul_assoc] at eq
    unfold Row314SeedContraction.parent at eq
    rcases shape with even | five <;> omega

private theorem live {h : ℕ} (ok : Guard h) : Live (parent h) :=
  ⟨Or.inr (Or.inr ⟨h,rfl,ok⟩), Or.inr (by unfold parent; omega)⟩

theorem paid_of_fees (v : ℕ) {L donorFee callerFee : ℕ}
    (donorBound : oldFee (value C v) ≤ donorFee)
    (callerBound : callerFee ≤ oldFee (value B v))
    (margin : 51 * donorFee < callerFee) :
    Paid (Row314TwoFamilyIndependentFootprints.weight L) (hB v) := by
  apply paid_of_lower v
  have cLive : Live (value C v) := by
    rw [C_address]
    exact live (guard (Or.inl (by unfold hC; omega)))
  have bLive : Live (value B v) := by
    rw [B_address]
    exact live (guard (Or.inr (by unfold hB; omega)))
  change ThreeRow314Price.weight L oldFee _ (value C v) <
    ThreeRow314Price.weight L oldFee _ (value B v)
  rw [ThreeRow314Price.at_open314 cLive (by simp only [C, value]; omega),
    ThreeRow314Price.at_open314 bLive (by simp only [B, value]; omega)]
  calc
    oldFee (value C v) * value C v ≤ donorFee * value C v := Nat.mul_le_mul_right _ donorBound
    _ ≤ donorFee * (51 * value B v) := Nat.mul_le_mul_left _ (size v)
    _ = (51 * donorFee) * value B v := by rw [← Nat.mul_assoc, Nat.mul_comm donorFee 51]
    _ < callerFee * value B v := Nat.mul_lt_mul_of_pos_right margin (by simp only [B, value]; omega)
    _ ≤ oldFee (value B v) * value B v := Nat.mul_le_mul_right _ callerBound

private def carryForm : Form := ⟨5240242,3359232⟩
private def carryGate : Gate := ⟨⟨3820136338,2448880128⟩,9,false⟩
private def carryParameter (v : ℕ) := 94440599 + 134217728*v
private def ownTicket : Row314FootOne.Ticket := ⟨⟨⟨564388786,301989888⟩,25,false⟩,0,1⟩

private theorem carry_cheap (v : ℕ) :
    Row314TwoFamilyIndependentFootprints.CheapSix (value carryForm (carryParameter v)) := by
  refine Or.inl ⟨by simp only [carryForm, carryParameter, value]; omega,
    Row314IndependentOwnOne.replace243_211, Row314TwoFamilyIndependentOne.Used.breplace243_211,
    ownTicket, by simp [Row314IndependentOwnOne.replace243_211, ownTicket],
    1050523 + 1492992*v, ?_⟩
  simp only [carryForm, carryParameter, ownTicket, value]
  omega

private theorem donor_legacy (v : ℕ) :
    Row314RebookCompSix.LegacyH1 (value C v) := by
  refine ⟨by simp only [C, value]; omega, _, Row314FootRank.CompanionBook.of729_408,
    by decide +kernel, carryGate, by simp [Row314FootRank.b729_408, carryGate], ?_⟩
  simp only [C, value, carryGate]
  omega

theorem donor_shield (v : ℕ) : Row314TwoFamilyIndependentFootprints.Shield (value C v) := by
  refine Row314CarrySixShield.Shield.seed (.seed (Or.inl (donor_legacy v))) (Or.inr ⟨_,
    carry_cheap v, carryForm, Row314FootRank.b729_408, Row314CarrySix.Book.b729_408,
    carryGate, by simp [Row314FootRank.b729_408, carryGate], carryParameter v, rfl, ?_⟩)
  simp only [C, value, carryGate, carryParameter]
  omega

private theorem donor_fee (v : ℕ) : oldFee (value C v) = 2^30 := by
  change Row314TwoFamilyPrice.price _ _ _ _ Row314OwnOneFullGradeTable.grade _ = 2^30
  rw [Row314TwoFamilyPrice.off_six Row314OwnOneFullGradeTable.grade
    (by simp only [C, value]; omega)]
  exact Row314FlexiblePrice.at_low Row314OwnOneFullGradeTable.grade
    (donor_legacy v).1 (donor_shield v)

private def avoidsGate (g : Gate) : Bool :=
  decide (Avoids 4573527956298802 6499837226778624 g.form.slope
    (g.form.constant % g.form.slope))

private theorem excludesGate (v : ℕ) {g : Gate} (ok : avoidsGate g = true) :
    value B v % g.form.slope ≠ g.form.constant % g.form.slope := by
  have eq : value B v = 4573527956298802 + 6499837226778624*v := by
    simp only [B, value] <;> omega
  rw [eq]
  exact avoids_at (of_decide_eq_true ok) v

set_option maxHeartbeats 0 in
private theorem cheap_book {gs : List Gate} (book : Row314JointCheap.Known gs) :
    gs.all avoidsGate = true := by
  cases book <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem interior_book {rs : List Row314FootInterior.Receipt}
    (book : Row314JointInterior.PathData rs) :
    rs.all (fun r => avoidsGate r.gate) = true := by
  cases book <;> decide +kernel

theorem not_floor (v : ℕ) :
    ¬Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors (value B v) := by
  intro floor
  have old := floor_subset floor
  rcases old with (cheap | interior) | ⟨t,eq,_⟩ | ⟨t,eq,_⟩
  · obtain ⟨gs,book,g,mem,hit⟩ := cheap
    exact excludesGate v (List.all_eq_true.mp (cheap_book book) g mem) hit
  · obtain ⟨rs,book,r,mem,hit⟩ := interior
    exact excludesGate v (List.all_eq_true.mp (interior_book book) r mem) hit
  · change value B v = parent (127+288*t) at eq
    simp only [B, value, parent] at eq
    omega
  · change value B v = parent (1007+1728*t) at eq
    simp only [B, value, parent] at eq
    omega

private theorem caller_fee (v : ℕ) : 2^65 ≤ oldFee (value B v) := by
  classical
  let b := value B v
  have five : b % 2304 = 2098 := by simp only [b, B, value]; omega
  have good : ¬Row314OwnThreeFourFive.Raised b := by
    unfold Row314OwnThreeFourFive.Raised
    simp only [b, B, value]
    omega
  change 2^65 ≤ Row314TwoFamilyPrice.price _ _ _ _ Row314OwnOneFullGradeTable.grade b
  rw [Row314TwoFamilyPrice.off_six Row314OwnOneFullGradeTable.grade (by omega),
    Row314FlexiblePrice.at_not_one Row314OwnOneFullGradeTable.grade (by omega)]
  rw [Row314StratifiedPrice.price, if_pos ⟨five, good⟩]
  by_cases keep : Keep b
  · rw [if_neg (not_not_intro keep), if_neg (not_floor v)]
    split <;> decide +kernel
  · rw [if_pos keep]
    decide +kernel

/-- The explicitly located subray is semantically paid at the unchanged latest weight. -/
theorem paid {L : ℕ} (v : ℕ) : Paid (Row314TwoFamilyIndependentFootprints.weight L) (hB v) :=
  paid_of_fees v (Nat.le_of_eq (donor_fee v)) (caller_fee v) (by decide +kernel)


private def middleGate : Gate := ⟨⟨20958190642,12230590464⟩,24,true⟩

theorem caller_middle (v : ℕ) : Row314StratifiedPrice.Middle (value B v) := by
  refine Or.inl ⟨_, Row314FootRank.CompanionBook.of729_520, middleGate,
    by simp [Row314FootRank.b729_520, middleGate], ?_⟩
  simp only [B, value, middleGate]
  omega

theorem caller_exact_fee (v : ℕ) : oldFee (value B v) = 2^65 := by
  classical
  let b := value B v
  have five : b % 2304 = 2098 := by simp only [b, B, value]; omega
  have good : ¬Row314OwnThreeFourFive.Raised b := by
    unfold Row314OwnThreeFourFive.Raised
    simp only [b, B, value]
    omega
  have kept : Keep b := (Row314TwoFamilyIndependentFootprints.protected_five_iff b).mpr
    (Or.inr (caller_middle v))
  change Row314TwoFamilyPrice.price _ _ _ _ Row314OwnOneFullGradeTable.grade b = 2^65
  rw [Row314TwoFamilyPrice.off_six Row314OwnOneFullGradeTable.grade (by omega),
    Row314FlexiblePrice.at_not_one Row314OwnOneFullGradeTable.grade (by omega),
    Row314StratifiedPrice.price, if_pos ⟨five, good⟩, if_neg (not_not_intro kept),
    if_neg (not_floor v), if_pos (caller_middle v)] <;> rfl

set_option maxHeartbeats 0 in
private theorem caller_unchecked (v : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Checked (hB v) := by
  intro hit
  rcases hit with ⟨t,e⟩ | ⟨t,e⟩ | middle | ⟨t,e,(direct | more) | virtual⟩
  · unfold hB at e
    repeat' first | cases e | omega
  · unfold hB at e
    repeat' first | cases e | omega
  · rcases middle with a|a|a
    · unfold Row314JointInterior.Part0 hB at a
      repeat' first | cases a | omega
    · unfold Row314JointInterior.Part1 hB at a
      repeat' first | cases a | omega
    · unfold Row314JointInterior.Part2 hB at a
      omega
  · cases direct <;> unfold hB at e <;> omega
  · cases more <;> unfold hB at e <;> omega
  · cases virtual <;> unfold hB at e <;> omega

theorem caller_explicit (v : ℕ) : Row314TwoFamilyIndependentFootprints.Explicit (hB v) := by
  refine ⟨Or.inr ⟨by unfold hB; omega, ?_⟩,
    by unfold hB; omega, ?_, caller_unchecked v⟩
  · change Keep (parent (hB v))
    rw [← B_address]
    exact (Row314TwoFamilyIndependentFootprints.protected_five_iff _).mpr
      (Or.inr (caller_middle v))
  · rintro ⟨t,e⟩
    unfold hB at e
    rcases e with e|e|e|e|e|e <;> omega

theorem out_of_residual {L : ℕ} (v : ℕ) :
    ¬(Row314TwoFamilyIndependentFootprints.Explicit (hB v) ∧
      ¬Paid (Row314TwoFamilyIndependentFootprints.weight L) (hB v)) :=
  fun hit => hit.2 (paid v)

#print axioms donor_shield
#print axioms caller_exact_fee
#print axioms caller_explicit
#print axioms paid
#print axioms out_of_residual
end CollatzConjecture.Row314IndependentMiddleRay
