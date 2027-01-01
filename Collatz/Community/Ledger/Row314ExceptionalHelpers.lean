import Collatz.Community.Ledger.Row314ExceptionalBatchFloor
import Collatz.Community.Ledger.Original54CrossedRank

namespace CollatzConjecture.Row314ExceptionalHelpers
open Function
open Row314CommonRank (parent Below Paid)
open Row314BatchPointed (Discounted weight)
open Row314BatchCrossedShield (buyer)
open Row314CrossedFamilyPurchases (index)
open Row314ExceptionalBatchFloor (u sourceForm caller_shield)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314TwoFamilyIndependentPointed (fee)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314StratifiedPrice (Floor Keep)
open ThreeHeightSixGateCertificates (Form value upper endpoint Safe safe_at)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeRow224Closed (scale)
open private affine_contact from Collatz.Community.Ledger.Row314ExceptionalBatchFloor
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private ordinary_price marked_price shield_stock stock
  from Collatz.Community.Ledger.Row314BatchCrossedShield

set_option maxRecDepth 17000
set_option maxHeartbeats 4500000

def B (w : ℕ) : ℕ := 16126576134864274 + 16231265527136256 * w
def H1 (w : ℕ) : ℕ := 815487109239554866 + 820781032088272896 * w
def H2 (w : ℕ) : ℕ := 15101613134065810 + 15199648742375424 * w

private def formH1 : Form := ⟨815487109239554866, 820781032088272896⟩
private def formH2 : Form := ⟨15101613134065810, 15199648742375424⟩

theorem B_eq_buyer (w : ℕ) : B w = buyer (u w) := by
  change 16126576134864274 + 16231265527136256 * w =
    1069882424722 + 5566277615616 * (2897 + 2916 * w)
  omega

private theorem B_value (w : ℕ) : B w = value sourceForm w := rfl
private theorem H1_value (w : ℕ) : H1 w = value formH1 w := rfl
private theorem H2_value (w : ℕ) : H2 w = value formH2 w := rfl

theorem h1_contacts (w : ℕ) :
    shortcutStep^[34] (B w) = shortcutStep^[46] (H1 w) ∧
    shortcutStep^[17] (9 * B w - 1) = shortcutStep^[29] (9 * H1 w - 1) := by
  constructor
  · rw [B_value, H1_value]
    exact affine_contact (by decide +kernel) (by decide +kernel) (by decide +kernel) w
  · have h := affine_contact (a := upper sourceForm) (b := upper formH1) (i := 17) (j := 29)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) w
    rw [upper_value _ _ (by decide : 0 < sourceForm.constant),
      upper_value _ _ (by decide : 0 < formH1.constant)] at h
    exact h

theorem h2_contacts (w : ℕ) :
    shortcutStep^[15] (9 * B w - 1) = shortcutStep^[26] (H2 w) ∧
    shortcutStep^[17] (B w) = shortcutStep^[28] (9 * H2 w - 1) := by
  constructor
  · have h := affine_contact (a := upper sourceForm) (b := formH2) (i := 15) (j := 26)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) w
    rw [upper_value _ _ (by decide : 0 < sourceForm.constant), ← H2_value] at h
    exact h
  · have h := affine_contact (a := sourceForm) (b := upper formH2) (i := 17) (j := 28)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) w
    rw [← B_value, upper_value _ _ (by decide : 0 < formH2.constant), ← H2_value] at h
    exact h

theorem h1_residues (w : ℕ) :
    H1 w % 2304 = 2098 ∧ H1 w % 9216 = 9010 ∧ H1 w % 82944 = 36658 ∧
    H1 w % 9 = 1 ∧ H1 w % 288 = 82 ∧ H1 w % 576 = 370 ∧
    H1 w % 4608 = 4402 ∧ H1 w % 9437184 = 5391154 := by
  unfold H1
  omega

theorem h2_residues (w : ℕ) :
    H2 w % 576 = 82 ∧ H2 w % 9 = 1 ∧ H2 w % 288 = 82 := by
  unfold H2
  omega

theorem b_residues (w : ℕ) : B w % 576 = 82 ∧ B w % 9 = 1 ∧ B w % 288 = 82 := by
  unfold B
  omega

theorem h1_lt (w : ℕ) : H1 w < 51 * B w := by
  unfold H1 B
  omega

theorem h2_lt (w : ℕ) : H2 w < B w := by
  unfold H2 B
  omega

private theorem safeH1 : Safe formH1 := by decide +kernel

theorem h1_live (w : ℕ) : Live (H1 w) := by
  apply ThreeRow224Price.live_of_cheap _ (Or.inr (h1_residues w).2.2.2.2.1)
  rw [H1_value]
  exact (safe_at safeH1 w).1

theorem h1_not_discounted (w : ℕ) : ¬ Discounted (H1 w) := by
  intro hit
  have own := hit.1
  unfold Row314OwnTwoLift.OwnOne at own
  rw [(h1_residues w).2.2.2.2.2.1] at own
  exact absurd own.1 (by decide)

theorem h1_weight {w : ℕ} (low : Floor LowDonors (H1 w)) :
    weight (H1 w) = Row314CostedPointed.K * H1 w := by
  obtain ⟨five, _, _, _, row, notOne, notSix, notSpecial⟩ := h1_residues w
  have ordinary : ¬ Row314OwnThreeFourFive.Raised (H1 w) := by
    rintro (own3 | own4 | own5 | special) <;> omega
  have keep : Keep LowDonors Donors (H1 w) :=
    (Row314TwoFamilyIndependentFootprints.protected_five_iff _).2 (Or.inl low)
  have stock_eq : stock (H1 w) = H1 w := by
    change ThreeRow314Price.weight scale fee
      (Row314TariffBottom.ceiling Row314FootRank.high) (H1 w) = H1 w
    rw [ThreeRow314Price.at_open314 (h1_live w) row]
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (H1 w) * H1 w = H1 w
    rw [Row314TwoFamilyPrice.off_six grade (by omega : H1 w % 4608 ≠ 946),
      Row314FlexiblePrice.at_not_one grade (by omega : H1 w % 576 ≠ 82),
      Row314StratifiedPrice.at_floor grade five ordinary keep low, Nat.one_mul]
  rw [ordinary_price (h1_not_discounted w), stock_eq]

theorem b_weight (w : ℕ) :
    weight (B w) = Row314CostedPointed.K * (2 ^ 30 * B w) := by
  rw [B_eq_buyer, ordinary_price (Row314WideBatchFrontier.unmarked _),
    shield_stock (by change (1069882424722 + 5566277615616 * u w) % 576 = 82; omega)
      (caller_shield w)]

theorem h1_weight_lt {w : ℕ} (low : Floor LowDonors (H1 w)) :
    weight (H1 w) < weight (B w) := by
  rw [h1_weight low, b_weight]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.succ_pos _)
  calc H1 w < 51 * B w := h1_lt w
    _ < 2 ^ 30 * B w := by
        apply Nat.mul_lt_mul_of_pos_right _ (by unfold B; omega)
        decide

/-- Conditional straight purchase: Floor membership of H1 pays the exceptional
caller. Membership is a hypothesis, not proved here. -/
theorem h1_paid {w : ℕ} (low : Floor LowDonors (H1 w)) :
    Paid weight (index (u w)) := by
  have physical : parent (index (u w)) = B w := by
    rw [Row314CrossedFamilyPurchases.physical, ← B_eq_buyer]
  refine Or.inr (Or.inr (Or.inl ⟨H1 w, by unfold H1; omega, (h1_residues w).2.2.2.1, ?_, ?_, ?_⟩))
  · rw [physical]
    exact h1_weight_lt low
  · rw [physical]
    exact ⟨34, 46, (h1_contacts w).1⟩
  · rw [physical]
    exact ⟨17, 29, (h1_contacts w).2⟩

theorem h1_q {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {w : ℕ}
    (low : Floor LowDonors (H1 w))
    (below : Below weight P (parent (index (u w)))) :
    Q P (parent (index (u w))) :=
  Row314CommonRank.pay inv (h1_paid low) below

theorem h2_weight_lt {w : ℕ} (hit : Shield (H2 w) ∨ Discounted (H2 w)) :
    weight (H2 w) < weight (B w) := by
  rw [b_weight]
  rcases hit with shield | marked
  · by_cases disc : Discounted (H2 w)
    · rw [marked_price disc]
      calc H2 w < B w := h2_lt w
        _ ≤ Row314CostedPointed.K * (2 ^ 30 * B w) :=
            (Nat.le_mul_of_pos_left _ (by decide : 0 < 2 ^ 30)).trans
              (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    · rw [ordinary_price disc, shield_stock (h2_residues w).1 shield]
      exact Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_left (h2_lt w) (by decide : 0 < 2 ^ 30)) (Nat.succ_pos _)
  · rw [marked_price marked]
    calc H2 w < B w := h2_lt w
      _ ≤ Row314CostedPointed.K * (2 ^ 30 * B w) :=
          (Nat.le_mul_of_pos_left _ (by decide : 0 < 2 ^ 30)).trans
            (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-- Conditional crossed purchase: Shield or Discounted membership of H2 gives
the Swapped certificate for the exceptional caller. Membership is a
hypothesis, not proved here. -/
theorem h2_swapped {w : ℕ} (hit : Shield (H2 w) ∨ Discounted (H2 w)) :
    Original54CrossedRank.Swapped weight (B w) :=
  ⟨H2 w, 15, 26, 17, 28, by unfold H2; omega, (h2_residues w).2.1,
    h2_weight_lt hit, (h2_contacts w).1, (h2_contacts w).2⟩

theorem h2_q {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {w : ℕ}
    (hit : Shield (H2 w) ∨ Discounted (H2 w))
    (below : Below weight P (parent (index (u w)))) :
    Q P (parent (index (u w))) := by
  rw [Row314CrossedFamilyPurchases.physical, ← B_eq_buyer] at below ⊢
  exact Original54CrossedRank.buy inv (h2_swapped hit) below

#print axioms h1_contacts
#print axioms h2_contacts
#print axioms h1_weight
#print axioms h1_paid
#print axioms h2_swapped
#print axioms h2_q
#print axioms h1_q
end CollatzConjecture.Row314ExceptionalHelpers
