import Collatz.Community.Ledger.Offset24210Muse
import Collatz.Community.Ledger.Row314CompFiveData
import Collatz.Community.Ledger.Row314CostedPointed
import Collatz.Community.Ledger.Row314TwoFamilyPrice
import Collatz.Community.Ledger.Row314FlexiblePrice
import Collatz.Community.Ledger.Row314StratifiedPrice
import Collatz.Community.Ledger.Row314FootCore
import Collatz.Community.Ledger.ThreeRow314Price
import Collatz.Community.Ledger.ThreeRow224Price

namespace CollatzConjecture.Node2007Muse

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
/-- Node 2007 owner form (n-16f2d12659): the claim at index 2007 has form
`244018 + 248832*v`. -/
theorem header2007_form :
    (Row314CompFiveData.header 2007).map (fun cl => cl.form) = some ⟨244018, 248832⟩ := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
/-- The node-2007 claim fee is at least `2` (decided; the `= 1` candidate was
refuted by dry-run `581228af79334c10bd5d528c91d3585e`). Stated with `decide`
inside the map so the equation is between `Option Bool` values. -/
theorem header2007_feege :
    (Row314CompFiveData.header 2007).map (fun cl => decide (2 ≤ cl.fee)) = some true := by
  decide

/-- (i) `9c = 16C + 2`, and `C < c < 2C` on the whole owner class, so
`c ≤ F * C` iff `2 ≤ F`, for every fee value `F`. -/
theorem fee_le_iff (F t : ℕ) :
    Offset24210Muse.cc t ≤ F * Offset24210Muse.CC t ↔ 2 ≤ F := by
  have h9 : 9 * Offset24210Muse.cc t = 16 * Offset24210Muse.CC t + 2 := by
    unfold Offset24210Muse.cc Offset24210Muse.CC; ring
  constructor
  · intro hle
    by_contra hlt
    push_neg at hlt
    have hle1 : F * Offset24210Muse.CC t ≤ Offset24210Muse.CC t := by
      calc F * Offset24210Muse.CC t ≤ 1 * Offset24210Muse.CC t :=
            Nat.mul_le_mul_right _ (by omega)
        _ = Offset24210Muse.CC t := one_mul _
    omega
  · intro hge
    have hge2 : 2 * Offset24210Muse.CC t ≤ F * Offset24210Muse.CC t :=
      Nat.mul_le_mul_right _ hge
    omega

/-- (ii) Chart compatibility is the affine identity
`1 + 27t = 64 * K * B(u)`, for every `K` (in particular the landed
`Row314CostedPointed.K`): both sides are `2^24`-multiples of the same atom. -/
theorem chart_iff (K t u : ℕ) :
    Offset24210Muse.cc t = K * 2^30 * (3182690386 + 5159780352 * u) + 24210 ↔
    1 + 27 * t = 64 * K * (3182690386 + 5159780352 * u) := by
  unfold Offset24210Muse.cc
  have e : K * 2^30 * (3182690386 + 5159780352 * u)
      = 2^30 * (K * (3182690386 + 5159780352 * u)) := by ring
  have e2 : 64 * K * (3182690386 + 5159780352 * u)
      = 64 * (K * (3182690386 + 5159780352 * u)) := by ring
  rw [e, e2]
  constructor <;> intro h <;> omega

/-- The `c`-side preimage class: `c = 82 + 288 * hc` with
`hc = 58338 + 1572864t` is guarded (`v2(3c - 278) = 5 < 22`). -/
theorem guard_hc (t : ℕ) : Row314CommonRank.Guard (58338 + 1572864 * t) := by
  rintro (own | comp | ⟨g, w, eq, _⟩)
  · change (64 : ℕ) ∣ 46 + 162 * (58338 + 1572864 * t) at own
    obtain ⟨k, hk⟩ := own
    omega
  · change (128 : ℕ) ∣ 56 + 216 * (58338 + 1572864 * t) at comp
    obtain ⟨k, hk⟩ := comp
    omega
  · have dvd : (4194304 : ℕ) ∣ 4^(g + 11) * w := by
      apply dvd_mul_of_dvd_left _ w
      change (4 : ℕ)^11 ∣ 4^(g + 11)
      exact Nat.pow_dvd_pow 4 (by omega)
    obtain ⟨z, hz⟩ := dvd
    rw [hz] at eq
    unfold Row314SeedContraction.parent at eq
    omega

/-- `C` is a live row-314 caller (from the landed `guard_hh`). -/
theorem live_CC (t : ℕ) : ThreeRow224Price.Live (Offset24210Muse.CC t) := by
  have e : Offset24210Muse.CC t = 82 + 288 * Offset24210Muse.hh t := by
    unfold Offset24210Muse.CC Offset24210Muse.hh; ring
  rw [e]
  exact ⟨Or.inr (Or.inr ⟨Offset24210Muse.hh t, rfl, Offset24210Muse.guard_hh t⟩),
    Or.inr (by omega)⟩

/-- `c` is a live row-314 caller (from `guard_hc`). -/
theorem live_cc (t : ℕ) : ThreeRow224Price.Live (Offset24210Muse.cc t) := by
  have e : Offset24210Muse.cc t = 82 + 288 * (58338 + 1572864 * t) := by
    unfold Offset24210Muse.cc; ring
  rw [e]
  exact ⟨Or.inr (Or.inr ⟨58338 + 1572864 * t, rfl, guard_hc t⟩), Or.inr (by omega)⟩

/-- `C` is not raised: its residues (`%2304 = 2098`, `%4608 = 4402`, …)
meet no raised disjunct. -/
theorem not_raised_CC (t : ℕ) :
    ¬ Row314OwnThreeFourFive.Raised (Offset24210Muse.CC t) := by
  unfold Row314OwnThreeFourFive.Raised Offset24210Muse.CC
  omega

/-- The two-family fee at `C` is the stratified fee (`C % 4608 = 4402 ≠ 946`
routes through the flexible price, and `C % 576 = 370 ≠ 82` routes through
the stratified price). -/
theorem fee_CC_strat (R S : ℕ → Prop) (t : ℕ) :
    Row314TwoFamilyPrice.price R S Row314LocalizedFootprints.LowDonors
        Row314TwoFamilyIndependentFootprints.Donors Row314OwnOneFullGradeTable.grade
        (Offset24210Muse.CC t)
      = Row314StratifiedPrice.price Row314LocalizedFootprints.LowDonors
        Row314TwoFamilyIndependentFootprints.Donors Row314OwnOneFullGradeTable.grade
        (Offset24210Muse.CC t) := by
  have h1 : (Offset24210Muse.CC t) % 4608 ≠ 946 := by
    unfold Offset24210Muse.CC; omega
  have h2 : (Offset24210Muse.CC t) % 576 ≠ 82 := by
    unfold Offset24210Muse.CC; omega
  rw [Row314TwoFamilyPrice.off_six _ h1, Row314FlexiblePrice.at_not_one _ h2]

/-- The two-family fee at `c` is the flexible fee (`c % 4608 = 658 ≠ 946`). -/
theorem fee_cc_flex (R S : ℕ → Prop) (t : ℕ) :
    Row314TwoFamilyPrice.price R S Row314LocalizedFootprints.LowDonors
        Row314TwoFamilyIndependentFootprints.Donors Row314OwnOneFullGradeTable.grade
        (Offset24210Muse.cc t)
      = Row314FlexiblePrice.price S Row314LocalizedFootprints.LowDonors
        Row314TwoFamilyIndependentFootprints.Donors Row314OwnOneFullGradeTable.grade
        (Offset24210Muse.cc t) := by
  have h1 : (Offset24210Muse.cc t) % 4608 ≠ 946 := by
    unfold Offset24210Muse.cc; omega
  rw [Row314TwoFamilyPrice.off_six _ h1]

/-- Stratified fee at `C` under `LowDonors C`: the floor branch, fee `1`. -/
theorem fee_CC_of_LD (t : ℕ)
    (hit : Row314LocalizedFootprints.LowDonors (Offset24210Muse.CC t)) :
    Row314StratifiedPrice.price Row314LocalizedFootprints.LowDonors
        Row314TwoFamilyIndependentFootprints.Donors Row314OwnOneFullGradeTable.grade
        (Offset24210Muse.CC t) = 1 :=
  Row314StratifiedPrice.of_A _ (by unfold Offset24210Muse.CC; omega)
    (not_raised_CC t) hit

/-- Under `¬LowDonors C`, the stratified floor at `C` fails: its first image
would force `C = parent (127 + 288s)` and its second `C = parent (1007 +
1728s)`, both Diophantine-impossible on this class. -/
theorem not_floor_CC (t : ℕ)
    (hit : ¬ Row314LocalizedFootprints.LowDonors (Offset24210Muse.CC t)) :
    ¬ Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors
      (Offset24210Muse.CC t) := by
  intro hf
  unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at hf
  rcases hf with hd | ⟨s, hs, _⟩ | ⟨s, hs, _⟩
  · exact hit hd
  · unfold Offset24210Muse.CC Row314StratifiedPrice.parent Row314JointPrice.parent at hs
    omega
  · unfold Offset24210Muse.CC Row314StratifiedPrice.parent Row314JointPrice.parent at hs
    omega

/-- Stratified fee at `C` under Keep, `Foot C`, `¬LowDonors C`: the middle
branch, fee `2^65`. -/
theorem fee_CC_of_foot (t : ℕ)
    (keep : Row314StratifiedPrice.Keep Row314LocalizedFootprints.LowDonors
      Row314TwoFamilyIndependentFootprints.Donors (Offset24210Muse.CC t))
    (hit : ¬ Row314LocalizedFootprints.LowDonors (Offset24210Muse.CC t))
    (foot : Row314FootRank.Foot (Offset24210Muse.CC t)) :
    Row314StratifiedPrice.price Row314LocalizedFootprints.LowDonors
        Row314TwoFamilyIndependentFootprints.Donors Row314OwnOneFullGradeTable.grade
        (Offset24210Muse.CC t) = 2^65 := by
  classical
  have hfive : (Offset24210Muse.CC t) % 2304 = 2098 := by
    unfold Offset24210Muse.CC; omega
  have hmid : Row314StratifiedPrice.Middle (Offset24210Muse.CC t) := Or.inl foot
  calc Row314StratifiedPrice.price Row314LocalizedFootprints.LowDonors
        Row314TwoFamilyIndependentFootprints.Donors Row314OwnOneFullGradeTable.grade
        (Offset24210Muse.CC t)
      = Row314StratifiedPrice.middleCharge := by
        rw [Row314StratifiedPrice.price, if_pos ⟨hfive, not_raised_CC t⟩,
          if_neg (not_not_intro keep), if_neg (not_floor_CC t hit), if_pos hmid]
    _ = 2^65 := rfl

/-- Flexible fee at `c` under `Shield c`: the low branch, fee `2^30`. -/
theorem fee_cc_of_shield (S : ℕ → Prop) (t : ℕ)
    (hit : S (Offset24210Muse.cc t)) :
    Row314FlexiblePrice.price S Row314LocalizedFootprints.LowDonors
        Row314TwoFamilyIndependentFootprints.Donors Row314OwnOneFullGradeTable.grade
        (Offset24210Muse.cc t) = 2^30 := by
  calc Row314FlexiblePrice.price S Row314LocalizedFootprints.LowDonors
        Row314TwoFamilyIndependentFootprints.Donors Row314OwnOneFullGradeTable.grade
        (Offset24210Muse.cc t)
      = Row314FootRank.low :=
        Row314FlexiblePrice.at_low _ (by unfold Offset24210Muse.cc; omega) hit
    _ = 2^30 := rfl

/-- Flexible fee at `c` without `Shield c`: the grade branch, at least `2^96`. -/
theorem fee_cc_ge_of_not (S : ℕ → Prop) (t : ℕ)
    (hit : ¬ S (Offset24210Muse.cc t)) :
    2^96 ≤ Row314FlexiblePrice.price S Row314LocalizedFootprints.LowDonors
        Row314TwoFamilyIndependentFootprints.Donors Row314OwnOneFullGradeTable.grade
        (Offset24210Muse.cc t) := by
  rw [Row314FlexiblePrice.at_grade _ (by unfold Offset24210Muse.cc; omega) hit]
  unfold Row314FootRank.factor
  apply Nat.pow_le_pow_right (by decide)
  omega

/-- Old weight at the live caller `C` is `fee * C`. -/
theorem oldWeight_CC (R S : ℕ → Prop) (t : ℕ) :
    Row314CostedPointed.oldWeight Row314FootRank.high
        (Row314TwoFamilyPrice.price R S Row314LocalizedFootprints.LowDonors
          Row314TwoFamilyIndependentFootprints.Donors Row314OwnOneFullGradeTable.grade)
        (Offset24210Muse.CC t)
      = Row314TwoFamilyPrice.price R S Row314LocalizedFootprints.LowDonors
          Row314TwoFamilyIndependentFootprints.Donors Row314OwnOneFullGradeTable.grade
          (Offset24210Muse.CC t) * Offset24210Muse.CC t :=
  ThreeRow314Price.at_open314 (live_CC t) (by unfold Offset24210Muse.CC; omega)

/-- Old weight at the live caller `c` is `fee * c`. -/
theorem oldWeight_cc (R S : ℕ → Prop) (t : ℕ) :
    Row314CostedPointed.oldWeight Row314FootRank.high
        (Row314TwoFamilyPrice.price R S Row314LocalizedFootprints.LowDonors
          Row314TwoFamilyIndependentFootprints.Donors Row314OwnOneFullGradeTable.grade)
        (Offset24210Muse.cc t)
      = Row314TwoFamilyPrice.price R S Row314LocalizedFootprints.LowDonors
          Row314TwoFamilyIndependentFootprints.Donors Row314OwnOneFullGradeTable.grade
          (Offset24210Muse.cc t) * Offset24210Muse.cc t :=
  ThreeRow314Price.at_open314 (live_cc t) (by unfold Offset24210Muse.cc; omega)

/-- (iii) Under Keep at `C`, the old-weight comparison at `c` holds iff it is
not the case that `Shield c` holds while `LowDonors C` fails. The fee of `C`
is `1` under `LowDonors C` and `2^65` under `Foot C` without `LowDonors C`;
the fee of `c` is `2^30` under `Shield c` and at least `2^96` otherwise. -/
theorem oldWeight_le_iff (R S : ℕ → Prop) (t : ℕ)
    (keep : Row314StratifiedPrice.Keep Row314LocalizedFootprints.LowDonors
      Row314TwoFamilyIndependentFootprints.Donors (Offset24210Muse.CC t)) :
    Row314CostedPointed.oldWeight Row314FootRank.high
        (Row314TwoFamilyPrice.price R S Row314LocalizedFootprints.LowDonors
          Row314TwoFamilyIndependentFootprints.Donors Row314OwnOneFullGradeTable.grade)
        (Offset24210Muse.CC t)
      ≤ Row314CostedPointed.oldWeight Row314FootRank.high
        (Row314TwoFamilyPrice.price R S Row314LocalizedFootprints.LowDonors
          Row314TwoFamilyIndependentFootprints.Donors Row314OwnOneFullGradeTable.grade)
        (Offset24210Muse.cc t)
    ↔ ¬ (S (Offset24210Muse.cc t)
      ∧ ¬ Row314LocalizedFootprints.LowDonors (Offset24210Muse.CC t)) := by
  rw [oldWeight_CC, oldWeight_cc, fee_CC_strat, fee_cc_flex]
  have hle1 : Offset24210Muse.CC t ≤ Offset24210Muse.cc t := by
    unfold Offset24210Muse.CC Offset24210Muse.cc; omega
  have hlt2 : Offset24210Muse.cc t < 2 * Offset24210Muse.CC t := by
    unfold Offset24210Muse.CC Offset24210Muse.cc; omega
  have hpos : 0 < Offset24210Muse.CC t := by
    unfold Offset24210Muse.CC; omega
  by_cases hS : S (Offset24210Muse.cc t)
  · by_cases hLD : Row314LocalizedFootprints.LowDonors (Offset24210Muse.CC t)
    · rw [fee_CC_of_LD t hLD, fee_cc_of_shield S t hS]
      constructor
      · intro _ hbad; exact hbad.2 hLD
      · intro _; omega
    · have foot : Row314FootRank.Foot (Offset24210Muse.CC t) := by
        rcases (Offset24210Muse.keep_iff_cc t).mp keep with f | l
        · exact f
        · exact absurd l hLD
      rw [fee_CC_of_foot t keep hLD foot, fee_cc_of_shield S t hS]
      constructor
      · intro hle _; omega
      · intro hg; exact (hg ⟨hS, hLD⟩).elim
  · have hfeec := fee_cc_ge_of_not S t hS
    have hfeeC : Row314StratifiedPrice.price Row314LocalizedFootprints.LowDonors
          Row314TwoFamilyIndependentFootprints.Donors Row314OwnOneFullGradeTable.grade
          (Offset24210Muse.CC t) ≤ 2^65 := by
      rcases (Offset24210Muse.keep_iff_cc t).mp keep with foot | ld
      · by_cases hLD : Row314LocalizedFootprints.LowDonors (Offset24210Muse.CC t)
        · have h1 := fee_CC_of_LD t hLD; omega
        · have h1 := fee_CC_of_foot t keep hLD foot; omega
      · have h1 := fee_CC_of_LD t ld; omega
    constructor
    · intro _ hbad; exact hS hbad.1
    · intro _
      have step1 : Row314StratifiedPrice.price Row314LocalizedFootprints.LowDonors
            Row314TwoFamilyIndependentFootprints.Donors Row314OwnOneFullGradeTable.grade
            (Offset24210Muse.CC t) * Offset24210Muse.CC t
          ≤ 2^65 * Offset24210Muse.CC t := Nat.mul_le_mul_right _ hfeeC
      have step2 : (2 : ℕ)^65 * Offset24210Muse.CC t
          ≤ 2^96 * Offset24210Muse.cc t := by
        calc (2 : ℕ)^65 * Offset24210Muse.CC t
            ≤ 2^65 * Offset24210Muse.cc t := Nat.mul_le_mul_left _ hle1
          _ ≤ 2^96 * Offset24210Muse.cc t := Nat.mul_le_mul_right _ (by norm_num)
      have step3 : (2 : ℕ)^96 * Offset24210Muse.cc t
          ≤ Row314FlexiblePrice.price S Row314LocalizedFootprints.LowDonors
            Row314TwoFamilyIndependentFootprints.Donors Row314OwnOneFullGradeTable.grade
            (Offset24210Muse.cc t) * Offset24210Muse.cc t :=
        Nat.mul_le_mul_right _ hfeec
      exact step1.trans (step2.trans step3)

#print axioms fee_le_iff
#print axioms chart_iff
#print axioms oldWeight_le_iff

end CollatzConjecture.Node2007Muse
