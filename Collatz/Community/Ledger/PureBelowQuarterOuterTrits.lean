import Collatz.Community.Ledger.PureBelowQuarterZeroPrefix

namespace CollatzConjecture.PureBelowQuarterOuterTrits
open Function Zero81RankPurchases Zero81HeightThreeCells Original54HeightOneBook TriplingNineStackedThree
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
open private power_phase from Collatz.Community.Ledger.PureBelowQuarterZeroPrefix

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

def period : ℕ := 150094635296999121
def firstCrossed : ℕ := 1647192722857551
def firstDirect : ℕ := 17284733807419926

def parentCrossed (q : ℕ) : ℕ := 2212421659747139058663412 + 2832941381421350705430528 * q
def donorCrossed (q : ℕ) : ℕ := 531070885655982652576411 + 680020773533228910772224 * q
def parentDirect (q : ℕ) : ℕ := 165391316525933950708 + 345818039724285974784 * q
def donorDirect (q : ℕ) : ℕ := 39700620611929571995 + 83010348331692982272 * q

private theorem physical (first b m : ℕ) (small : b + 12 < m)
    (initial : Nat.powMod 2 (812 + 66 * first) m = b + 12)
    (step : ((b + 12) * Nat.powMod 2 (66 * period) m) % m = b + 12)
    (u : ℕ) : ∃ q, 2 ^ (812 + 66 * (first + period * u)) - 12 = b + m * q := by
  let y := (2 : ℕ) ^ (812 + 66 * (first + period * u))
  have residue : y % m = b + 12 := by
    change 2 ^ (812 + 66 * (first + period * u)) % m = _
    rw [show 812 + 66 * (first + period * u) = 812 + 66 * first + (66 * period) * u by ring]
    exact power_phase m (b + 12) (812 + 66 * first) (66 * period) u small initial step
  have eq := Nat.mod_add_div y m
  rw [residue] at eq
  refine ⟨y / m, ?_⟩
  change y - 12 = b + m * (y / m)
  omega

theorem physical_crossed (u : ℕ) :
    ∃ q, 2 ^ (812 + 66 * (firstCrossed + period * u)) - 12 = parentCrossed q :=
  physical firstCrossed 2212421659747139058663412 2832941381421350705430528
    (by decide +kernel) (by decide +kernel) (by decide +kernel) u

theorem physical_direct (u : ℕ) :
    ∃ q, 2 ^ (812 + 66 * (firstDirect + period * u)) - 12 = parentDirect q :=
  physical firstDirect 165391316525933950708 345818039724285974784
    (by decide +kernel) (by decide +kernel) (by decide +kernel) u

private theorem upper_affine (b d q : ℕ) (pos : 0 < b) :
    9 * (b + d * q) - 1 = (9 * b - 1) + (9 * d) * q := by
  rw [Nat.mul_add, Nat.mul_assoc]
  omega

theorem contacts_crossed (q : ℕ) :
    shortcutStep^[61] (9 * donorCrossed q - 1) = shortcutStep^[6] (parentCrossed q) ∧
    shortcutStep^[76] (donorCrossed q) = shortcutStep^[21] (9 * parentCrossed q - 1) := by
  have lower : pair 61 6 (9 * 531070885655982652576411 - 1) 2212421659747139058663412
      (9 * 680020773533228910772224) 2832941381421350705430528 := by decide +kernel
  have upper : pair 76 21 531070885655982652576411 (9 * 2212421659747139058663412 - 1)
      680020773533228910772224 (9 * 2832941381421350705430528) := by decide +kernel
  unfold donorCrossed parentCrossed
  rw [upper_affine _ _ _ (by decide : 0 < (531070885655982652576411 : ℕ)),
    upper_affine _ _ _ (by decide : 0 < (2212421659747139058663412 : ℕ))]
  exact ⟨lift lower q, lift upper q⟩

theorem contacts_direct (q : ℕ) :
    shortcutStep^[60] (donorDirect q) = shortcutStep^[5] (parentDirect q) ∧
    shortcutStep^[63] (9 * donorDirect q - 1) = shortcutStep^[8] (9 * parentDirect q - 1) := by
  have lower : pair 60 5 39700620611929571995 165391316525933950708
      83010348331692982272 345818039724285974784 := by decide +kernel
  have upper : pair 63 8 (9 * 39700620611929571995 - 1) (9 * 165391316525933950708 - 1)
      (9 * 83010348331692982272) (9 * 345818039724285974784) := by decide +kernel
  unfold donorDirect parentDirect
  rw [upper_affine _ _ _ (by decide : 0 < (39700620611929571995 : ℕ)),
    upper_affine _ _ _ (by decide : 0 < (165391316525933950708 : ℕ))]
  exact ⟨lift lower q, lift upper q⟩

private theorem safe {c : ℕ} (residue : c % 1024 = 667) : Safe c := by
  constructor
  · intro mark
    have rem := congrArg (fun n : ℕ => n % 1024) mark
    rw [Nat.mod_mod_of_dvd _ (by decide : 1024 ∣ 82944), residue] at rem
    omega
  · intro mark
    change c % 248832 ∈ [1819,11035,57115,66331,93979,158491,167707,176923,241435] at mark
    simp at mark
    rcases mark with h|h|h|h|h|h|h|h|h <;>
      have rem := congrArg (fun n : ℕ => n % 1024) h <;>
      rw [Nat.mod_mod_of_dvd _ (by decide : 1024 ∣ 248832), residue] at rem <;>
      omega

private theorem affine_mod (b d q m : ℕ) (stride : d % m = 0) :
    (b + d * q) % m = b % m := by
  rw [Nat.add_mod, Nat.mul_mod, stride]
  simp

private theorem crossed_residue (q : ℕ) : donorCrossed q % 1152 = 667 ∧ Safe (donorCrossed q) :=
  ⟨(affine_mod 531070885655982652576411 680020773533228910772224 q 1152
      (by decide +kernel)).trans (by decide +kernel),
    safe ((affine_mod 531070885655982652576411 680020773533228910772224 q 1024
      (by decide +kernel)).trans (by decide +kernel))⟩

private theorem direct_residue (q : ℕ) : donorDirect q % 1152 = 667 ∧ Safe (donorDirect q) :=
  ⟨(affine_mod 39700620611929571995 83010348331692982272 q 1152
      (by decide +kernel)).trans (by decide +kernel),
    safe ((affine_mod 39700620611929571995 83010348331692982272 q 1024
      (by decide +kernel)).trans (by decide +kernel))⟩

private theorem crossed_shape (q : ℕ) :
    parentCrossed q = 244 + 576 * (3841009825949894199068 + 4918301009412067196928 * q) := by
  unfold parentCrossed
  omega

private theorem direct_shape (q : ℕ) :
    parentDirect q = 244 + 576 * (287137702301968664 + 600378541187996484 * q) := by
  unfold parentDirect
  omega

theorem crossed_bounds (q : ℕ) : 0 < donorCrossed q ∧ 4 * donorCrossed q < parentCrossed q ∧
    237 * ThreeHeightSixRank.W (donorCrossed q) < ThreeHeightSixRank.W (parentCrossed q) ∧
    ThreeHeightSixRank.W (parentCrossed q) < 238 * ThreeHeightSixRank.W (donorCrossed q) := by
  have phase := crossed_residue q
  have price : ThreeHeightSixRank.W (parentCrossed q) = 4617 * parentCrossed q := by
    rw [crossed_shape]
    exact SuccessorExactEvenGate.callerPrice _
  rw [successorPrice _ (Or.inr phase.1) phase.2, price]
  unfold donorCrossed parentCrossed
  omega

theorem direct_bounds (q : ℕ) : 0 < donorDirect q ∧ 4 * donorDirect q < parentDirect q ∧
    237 * ThreeHeightSixRank.W (donorDirect q) < ThreeHeightSixRank.W (parentDirect q) ∧
    ThreeHeightSixRank.W (parentDirect q) < 238 * ThreeHeightSixRank.W (donorDirect q) := by
  have phase := direct_residue q
  have price : ThreeHeightSixRank.W (parentDirect q) = 4617 * parentDirect q := by
    rw [direct_shape]
    exact SuccessorExactEvenGate.callerPrice _
  rw [successorPrice _ (Or.inr phase.1) phase.2, price]
  unfold donorDirect parentDirect
  omega

theorem donor_formula_crossed (q : ℕ) :
    period * donorCrossed q + 652959543843171701 = 2 ^ 55 * (parentCrossed q + 12) := by
  unfold period donorCrossed parentCrossed
  norm_num
  ring

theorem donor_formula_direct (q : ℕ) :
    period * donorDirect q + 781254630146440565 = 2 ^ 55 * (parentDirect q + 12) := by
  unfold period donorDirect parentDirect
  norm_num
  ring

private theorem original_price_lt {b c v : ℕ} (shape : b = 244 + 576 * v)
    (phase : c % 1152 = 667) (gap : 4 * c < b) :
    EvenCoverActualParent.W c < EvenCoverActualParent.W b := by
  have row := (donorRow c (Or.inr phase)).1
  have parentRow : MersenneFiveWords.normal b := by rw [shape]; exact (height _).1
  rw [MersenneAdjacentPrice.exact_fee row, MersenneAdjacentPrice.exact_fee parentRow]
  exact Nat.mul_lt_mul_of_pos_left (show c < b by omega) (by decide : 0 < 81000)

private theorem labels_contact {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {i j c b : ℕ} (contact : shortcutStep^[i] c = shortcutStep^[j] b) : P b ↔ P c := by
  have donorLabel := OriginalGate54Contacts.labels inv i c
  rw [contact] at donorLabel
  exact (OriginalGate54Contacts.labels inv j b).trans donorLabel.symm

private theorem crossed_transfer {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (q : ℕ) (paid : P (donorCrossed q) ↔ P (9 * donorCrossed q - 1)) :
    P (parentCrossed q) ↔ P (9 * parentCrossed q - 1) := by
  obtain ⟨lower, upper⟩ := contacts_crossed q
  exact (labels_contact inv lower).trans (paid.symm.trans (labels_contact inv upper).symm)

private theorem direct_transfer {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (q : ℕ) (paid : P (donorDirect q) ↔ P (9 * donorDirect q - 1)) :
    P (parentDirect q) ↔ P (9 * parentDirect q - 1) := by
  obtain ⟨lower, upper⟩ := contacts_direct q
  exact (labels_contact inv lower).trans (paid.trans (labels_contact inv upper).symm)

theorem pure_crossed {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (u : ℕ)
    (B : ℕ) (hB : B = 2 ^ (812 + 66 * (firstCrossed + period * u)) - 12) :
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9 * B - 1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9 * B - 1))) := by
  obtain ⟨q, eq⟩ := physical_crossed u
  rw [hB, eq]
  obtain ⟨pos, gap, budget, _⟩ := crossed_bounds q
  have phase := (crossed_residue q).1
  have unit := (donorRow _ (Or.inr phase)).2
  constructor <;> intro below <;> apply crossed_transfer inv q <;> apply below _ pos unit
  · exact original_price_lt (crossed_shape q) phase gap
  · exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 237)).trans_lt budget

theorem pure_direct {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (u : ℕ)
    (B : ℕ) (hB : B = 2 ^ (812 + 66 * (firstDirect + period * u)) - 12) :
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9 * B - 1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9 * B - 1))) := by
  obtain ⟨q, eq⟩ := physical_direct u
  rw [hB, eq]
  obtain ⟨pos, gap, budget, _⟩ := direct_bounds q
  have phase := (direct_residue q).1
  have unit := (donorRow _ (Or.inr phase)).2
  constructor <;> intro below <;> apply direct_transfer inv q <;> apply below _ pos unit
  · exact original_price_lt (direct_shape q) phase gap
  · exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 237)).trans_lt budget

#print axioms pure_crossed
#print axioms pure_direct
#print axioms crossed_bounds
#print axioms direct_bounds
#print axioms donor_formula_crossed
#print axioms donor_formula_direct
end CollatzConjecture.PureBelowQuarterOuterTrits
