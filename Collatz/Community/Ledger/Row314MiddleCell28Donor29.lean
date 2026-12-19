import Collatz.Community.Ledger.Row314MiddleFootprints

/-! Fee test for the j=29 crossed cell-28 donor `C = T^11(H)` at `Row314MiddleFootprints.weight L`.
On the whole progression `B z`, `C z` (see `B_eq`, `C_eq`): `2^30 * C z < B z < 2^31 * C z`,
`B z ≡ 2098 (mod 2304)`, `C z ≡ 82 (mod 576)`, `idx (C z) = 296` (own-one grade 1), so the donor fee
is `2^30` on the Middle `Shield` and `2^128` off it. Hence the donor is strictly cheaper than a `Kept`
caller exactly when `C z ∈ Shield` (`cheaper_of_shield`, `not_cheaper_off_shield`). -/

namespace CollatzConjecture.Row314MiddleCell28Donor29
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314OwnOneFullGradeTable (grade)
set_option exponentiation.threshold 2048
set_option maxRecDepth 10000

abbrev E := Row314MiddleFootprints.Allowed

def B (z : ℕ) : ℕ := 24090730414255088434735221886324328515992790203442 +
  319991318884412448109943858672431982951692933005312 * z
def C (z : ℕ) : ℕ := 20257674038708875158870823959759078508690 +
  269077762347182623067856368446820438654976 * z

theorem B_eq (z : ℕ) : B z = 19051242651603663922 + 2^45*3^15*(47717902123148089787549874855 + 2^99*z) := by
  unfold B; ring
theorem C_eq (z : ℕ) : C z = 22612114 + 11943936*(1696063511953586753886727453978241 + 3^72*z) := by
  unfold C; ring

theorem ratio (z : ℕ) : 2^30 * C z < B z ∧ B z < 2^31 * C z := by
  unfold B C; constructor <;> omega

theorem residues (z : ℕ) : B z % 2304 = 2098 ∧ B z % 9437184 ≠ 6010930 ∧ C z % 576 = 82 ∧
    C z % 4608 ≠ 946 ∧ C z % 419904 = 170578 := by
  unfold B C; omega

theorem donor_fee_off {z : ℕ} (off : ¬Shield (C z)) : Row314MiddleRaise.price E (C z) = 2^128 := by
  obtain ⟨_, _, one, six, r⟩ := residues z
  rw [Row314MiddleRaise.non_five (by omega), Row314MiddleRaise.old,
    Row314TwoFamilyPrice.off_six grade six, Row314FlexiblePrice.at_grade grade one off]
  have : Row314FootRank.idx (C z) = 296 := by unfold Row314FootRank.idx; rw [r]
  rw [this]; rfl

theorem donor_fee_on {z : ℕ} (hit : Shield (C z)) : Row314MiddleRaise.price E (C z) = 2^30 := by
  obtain ⟨_, _, one, six, _⟩ := residues z
  rw [Row314MiddleRaise.non_five (by omega), Row314MiddleRaise.old,
    Row314TwoFamilyPrice.off_six grade six, Row314FlexiblePrice.at_low grade one hit]
  rfl

theorem kept_cap {z : ℕ} (keep : Row314MiddleFootprints.Kept (B z)) :
    Row314MiddleRaise.price E (B z) ≤ 2^94 := by
  obtain ⟨five, ns, _, _, _⟩ := residues z
  have nr : ¬Row314OwnThreeFourFive.Raised (B z) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  rw [Row314MiddleRaise.off keep.2, Row314MiddleRaise.old,
    Row314TwoFamilyPrice.off_six grade (by omega), Row314FlexiblePrice.at_not_one grade (by omega)]
  exact Row314StratifiedPrice.at_kept grade five nr keep.1

theorem cheaper_of_shield {z : ℕ} (hit : Shield (C z)) (pos : 0 < Row314MiddleRaise.price E (B z)) :
    Row314MiddleRaise.price E (C z) * C z < Row314MiddleRaise.price E (B z) * B z := by
  rw [donor_fee_on hit]
  have := (ratio z).1
  exact lt_of_lt_of_le this (Nat.le_mul_of_pos_left _ pos)

theorem not_cheaper_off_shield {z : ℕ} (keep : Row314MiddleFootprints.Kept (B z)) (off : ¬Shield (C z)) :
    ¬ Row314MiddleRaise.price E (C z) * C z < Row314MiddleRaise.price E (B z) * B z := by
  rw [donor_fee_off off]
  have cap := Nat.mul_le_mul_right (B z) (kept_cap keep)
  have r := (ratio z).2
  intro lt
  have : 2^94 * B z ≤ 2^128 * C z := by
    have : 2^94 * B z ≤ 2^94 * (2^31 * C z) := Nat.mul_le_mul_left _ r.le
    calc 2^94 * B z ≤ 2^94 * (2^31 * C z) := this
      _ = 2^125 * C z := by ring
      _ ≤ 2^128 * C z := Nat.mul_le_mul_right _ (by norm_num)
  exact absurd (lt.trans_le cap) (not_lt.mpr this)

#print axioms ratio
#print axioms donor_fee_off
#print axioms cheaper_of_shield
#print axioms not_cheaper_off_shield
end CollatzConjecture.Row314MiddleCell28Donor29
