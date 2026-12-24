import Collatz.Community.Ledger.Row314ShieldFloor

/-!
# Cheap `Live` row-314 points are exactly stratum `Floor` points

Proves the exact characterization of fee-1 `Live` points on row 314 (`b = 82 + 288*h`) for
`Row314TwoFamilyPrice.price R S A X G` (in particular
`fee = Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade`), as well as
`Row314MiddleRaise.price E` and `Row314ShieldFloor.price' E`:

For `b = 82 + 288*h` with `Live b`, `fee b = 1` holds **if and only if**:
`h % 8 = 7` (equivalently `b % 2304 = 2098`), `b % 9437184 ≠ 6010930` (`¬Raised b`), and
`Floor LowDonors b`.

Every non-stratum residue class is excluded explicitly:
- `h` even (`b % 576 = 82`): `2^30 ≤ fee b` (`fee_ge_even`).
- `h % 8 = 5` (`b % 2304 = 1522`): `Raised b`, so `2^640 ≤ fee b` (`fee_ge_raised`).
- `h % 8 = 1`: either `h % 16 = 1` (`b % 4608 = 370`, `Raised`) or `h % 32 = 9`
  (`b % 9216 = 2674`, `Raised`), or `h % 32 = 25`, which forces `2^6 ∣ 46 + 162*h` and hence
  `¬ThreeLowPairRank.Open b` and `¬Live b` (`not_live_of_mod32_25`).
- `h % 8 = 3`: either `h % 16 = 3` (`b % 4608 = 946`, so `2^94 ≤ fee b` by `fee_ge_six`),
  or `h % 16 = 11`, which forces `2^7 ∣ 56 + 216*h` and hence `¬Open b` and `¬Live b`
  (`not_live_of_mod16_11`).
- `h % 8 = 7`: either special `Raised` (`b % 9437184 = 6010930`, `2^640 ≤ fee b`), or
  `¬Floor LowDonors b` (`2^65 ≤ fee b` by `fee_ge_nonfloor`), or `Floor LowDonors b` (`fee b = 1`).

Concludes (`no_non_stratum_donor_point`, `no_non_stratum_donor_line`) that no non-stratum affine
donor line on row 314 can be fee-1 on a `Live` row class.
-/

namespace CollatzConjecture.Row314CheapLiveFloor
open ThreeRow224Price (Live)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314StratifiedPrice (Keep Floor Middle)
open ThreeHeightSixGateCertificates (Form value)
set_option exponentiation.threshold 2048

/-- The canonical two-family row-314 fee function. -/
noncomputable abbrev fee : ℕ → ℕ :=
  Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade

/-! ## Non-`Live` exclusions for `h ≡ 25 (mod 32)` and `h ≡ 11 (mod 16)` -/

theorem not_live_of_mod32_25 {h : ℕ} (h25 : h % 32 = 25) : ¬Live (82 + 288 * h) := by
  intro hl
  rcases hl.1 with ⟨k, eq, _⟩ | ⟨i, eq, _, _, _⟩ | ⟨h', eq, bad⟩
  · omega
  · omega
  · have hh : h' = h := by omega
    rw [hh] at bad
    exact bad (Or.inl ⟨(46 + 162 * h) / 64, by omega⟩)

theorem not_live_of_mod16_11 {h : ℕ} (h11 : h % 16 = 11) : ¬Live (82 + 288 * h) := by
  intro hl
  rcases hl.1 with ⟨k, eq, _⟩ | ⟨i, eq, _, _, _⟩ | ⟨h', eq, bad⟩
  · omega
  · omega
  · have hh : h' = h := by omega
    rw [hh] at bad
    exact bad (Or.inr (Or.inl ⟨(56 + 216 * h) / 128, by omega⟩))

/-! ## Structural inclusion `Floor A b → Keep A X b` and residue lower bounds -/

theorem floor_imp_keep {A X : ℕ → Prop} {b : ℕ} (hf : Floor A b) : Keep A X b := by
  rcases hf with hA | h127 | ⟨t, eq, hA⟩
  · exact Or.inl (Or.inr (Or.inl hA))
  · exact Or.inr (Or.inl h127)
  · exact Or.inr (Or.inr ⟨t, eq, Or.inr (Or.inl hA)⟩)

/-- Even `h` (`b % 576 = 82`) always has fee at least `2^30`. -/
theorem fee_ge_even {R S A X : ℕ → Prop} (G : ℕ → ℕ) {b : ℕ} (one : b % 576 = 82) :
    2^30 ≤ Row314TwoFamilyPrice.price R S A X G b := by
  rw [Row314TwoFamilyPrice.off_six G (by omega)]
  by_cases hs : S b
  · rw [Row314FlexiblePrice.at_low G one hs]; decide
  · rw [Row314FlexiblePrice.at_grade G one hs]
    exact (by decide : 2^30 ≤ Row314FootRank.low * Row314CompSixRank.scale).trans
      (Row314FootRank.factor_ge _)

/-- Companion-six (`b % 4608 = 946`, i.e. `h % 16 = 3`) always has fee at least `2^94`. -/
theorem fee_ge_six {R S A X : ℕ → Prop} (G : ℕ → ℕ) {b : ℕ} (six : b % 4608 = 946) :
    2^94 ≤ Row314TwoFamilyPrice.price R S A X G b := by
  by_cases hr : R b
  · rw [Row314TwoFamilyPrice.low_six G six hr]; decide
  · rw [Row314TwoFamilyPrice.high_six G six hr]; decide

/-- Every `Raised` point (`b % 2304 = 1522`, `b % 4608 = 370`, `b % 9216 = 2674`, or special
`b % 9437184 = 6010930`) has fee at least `2^640`. -/
theorem fee_ge_raised {R S A X : ℕ → Prop} (G : ℕ → ℕ) {b : ℕ}
    (hr : Row314OwnThreeFourFive.Raised b) :
    2^640 ≤ Row314TwoFamilyPrice.price R S A X G b := by
  have h6 : b % 4608 ≠ 946 := by rcases hr with h | h | h | h <;> omega
  have h1 : b % 576 ≠ 82 := by rcases hr with h | h | h | h <;> omega
  rw [Row314TwoFamilyPrice.off_six G h6, Row314FlexiblePrice.at_not_one G h1,
    Row314StratifiedPrice.at_protected G hr]
  dsimp only [Row314FootRank.price]
  split_ifs
  have hpos : 0 < Row314CompSixRank.price b := by
    dsimp only [Row314CompSixRank.price, Row314OwnThreeFourFive.price, Row314OwnFourFive.price]
    split_ifs <;> decide
  exact (by decide : 2^640 ≤ Row314FootRank.high).trans (Nat.le_mul_of_pos_right _ hpos)

/-- Non-`Raised` companion-five points outside `Floor A` always have fee at least `2^65`. -/
theorem fee_ge_nonfloor {R S A X : ℕ → Prop} (G : ℕ → ℕ) {b : ℕ}
    (five : b % 2304 = 2098) (nr : ¬Row314OwnThreeFourFive.Raised b) (nf : ¬Floor A b) :
    2^65 ≤ Row314TwoFamilyPrice.price R S A X G b := by
  have h5nr : b % 2304 = 2098 ∧ ¬Row314OwnThreeFourFive.Raised b := ⟨five, nr⟩
  rw [Row314TwoFamilyPrice.off_six G (by omega), Row314FlexiblePrice.at_not_one G (by omega)]
  dsimp only [Row314StratifiedPrice.price]
  split_ifs <;> decide

/-! ## Exact characterization of cheap (`fee = 1`) `Live` row-314 points -/

theorem cheap_live_implies_general {R S A X : ℕ → Prop} (G : ℕ → ℕ) {h : ℕ}
    (live : Live (82 + 288 * h)) (cheap : Row314TwoFamilyPrice.price R S A X G (82 + 288 * h) = 1) :
    h % 8 = 7 ∧ (82 + 288 * h) % 2304 = 2098 ∧ (82 + 288 * h) % 9437184 ≠ 6010930 ∧
      ¬Row314OwnThreeFourFive.Raised (82 + 288 * h) ∧ Floor A (82 + 288 * h) := by
  have nr : ¬Row314OwnThreeFourFive.Raised (82 + 288 * h) := by
    intro hr
    have hge := fee_ge_raised (R := R) (S := S) (A := A) (X := X) G hr
    exact absurd (cheap ▸ hge) (by decide)
  have hmod8 : h % 8 = 7 := by
    have hcases : h % 2 = 0 ∨ h % 8 = 1 ∨ h % 8 = 3 ∨ h % 8 = 5 ∨ h % 8 = 7 := by omega
    rcases hcases with heven | h1 | h3 | h5 | h7
    · have hge := fee_ge_even (R := R) (S := S) (A := A) (X := X) G (b := 82 + 288 * h) (by omega)
      exact absurd (cheap ▸ hge) (by decide)
    · have hsub : h % 16 = 1 ∨ h % 32 = 9 ∨ h % 32 = 25 := by omega
      rcases hsub with ha | hb | hc
      · exact False.elim (nr (Or.inr (Or.inl (by omega))))
      · exact False.elim (nr (Or.inr (Or.inr (Or.inl (by omega)))))
      · exact False.elim (not_live_of_mod32_25 hc live)
    · have hsub : h % 16 = 3 ∨ h % 16 = 11 := by omega
      rcases hsub with ha | hb
      · have hge := fee_ge_six (R := R) (S := S) (A := A) (X := X) G (b := 82 + 288 * h) (by omega)
        exact absurd (cheap ▸ hge) (by decide)
      · exact False.elim (not_live_of_mod16_11 hb live)
    · exact False.elim (nr (Or.inl (by omega)))
    · exact h7
  have hfive : (82 + 288 * h) % 2304 = 2098 := by omega
  have hns : (82 + 288 * h) % 9437184 ≠ 6010930 := fun hs => nr (Or.inr (Or.inr (Or.inr hs)))
  have hfl : Floor A (82 + 288 * h) := by
    by_contra nf
    have hge := fee_ge_nonfloor (R := R) (S := S) (A := A) (X := X) G hfive nr nf
    exact absurd (cheap ▸ hge) (by decide)
  exact ⟨hmod8, hfive, hns, nr, hfl⟩

theorem cheap_live_iff_general {R S A X : ℕ → Prop} (G : ℕ → ℕ) {h : ℕ}
    (live : Live (82 + 288 * h)) :
    Row314TwoFamilyPrice.price R S A X G (82 + 288 * h) = 1 ↔
      h % 8 = 7 ∧ (82 + 288 * h) % 9437184 ≠ 6010930 ∧ Floor A (82 + 288 * h) := by
  constructor
  · intro cheap
    obtain ⟨h7, _, hns, _, hfl⟩ := cheap_live_implies_general G live cheap
    exact ⟨h7, hns, hfl⟩
  · rintro ⟨h7, hns, hfl⟩
    have hfive : (82 + 288 * h) % 2304 = 2098 := by omega
    have nr : ¬Row314OwnThreeFourFive.Raised (82 + 288 * h) := by
      rintro (a | a | a | a) <;> omega
    rw [Row314TwoFamilyPrice.off_six G (by omega), Row314FlexiblePrice.at_not_one G (by omega)]
    exact Row314StratifiedPrice.at_floor G hfive nr (floor_imp_keep hfl) hfl

/-- Specialized forward statement for `fee = Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade`. -/
theorem cheap_live_row_implies {h : ℕ} (live : Live (82 + 288 * h)) (cheap : fee (82 + 288 * h) = 1) :
    h % 8 = 7 ∧ (82 + 288 * h) % 2304 = 2098 ∧ (82 + 288 * h) % 9437184 ≠ 6010930 ∧
      Floor LowDonors (82 + 288 * h) := by
  obtain ⟨h7, h5, hns, _, hfl⟩ := cheap_live_implies_general grade live cheap
  exact ⟨h7, h5, hns, hfl⟩

/-- Exact equivalence for `fee` on `Live` row-314 points. -/
theorem cheap_live_row_iff {h : ℕ} (live : Live (82 + 288 * h)) :
    fee (82 + 288 * h) = 1 ↔
      h % 8 = 7 ∧ (82 + 288 * h) % 9437184 ≠ 6010930 ∧ Floor LowDonors (82 + 288 * h) :=
  cheap_live_iff_general grade live

/-- Exact equivalence for `Row314MiddleRaise.price E` on `Live` row-314 points. -/
theorem middle_cheap_live_iff (E : ℕ → Prop) {h : ℕ} (live : Live (82 + 288 * h)) :
    Row314MiddleRaise.price E (82 + 288 * h) = 1 ↔
      h % 8 = 7 ∧ (82 + 288 * h) % 9437184 ≠ 6010930 ∧ Floor LowDonors (82 + 288 * h) := by
  constructor
  · intro cheap
    have hle := Row314MiddleRaise.old_le E (82 + 288 * h)
    rw [cheap] at hle
    have hpos := Row314TwoFamilyPrice.positive CheapSix Shield LowDonors Donors grade (82 + 288 * h)
    have hold : fee (82 + 288 * h) = 1 := Nat.le_antisymm hle hpos
    exact (cheap_live_row_iff live).mp hold
  · rintro ⟨h7, hns, hfl⟩
    rw [Row314MiddleRaise.at_floor hfl]
    exact (cheap_live_row_iff live).mpr ⟨h7, hns, hfl⟩

/-- Forward implication for `Row314ShieldFloor.price' E` on `Live` row-314 points. -/
theorem shieldFloor_cheap_live_implies (E : ℕ → Prop) {h : ℕ} (live : Live (82 + 288 * h))
    (cheap : Row314ShieldFloor.price' E (82 + 288 * h) = 1) :
    h % 8 = 7 ∧ (82 + 288 * h) % 2304 = 2098 ∧ (82 + 288 * h) % 9437184 ≠ 6010930 ∧
      Floor LowDonors (82 + 288 * h) := by
  have hle := Row314ShieldFloor.old_le E (82 + 288 * h)
  rw [cheap] at hle
  have hpos := Row314TwoFamilyPrice.positive CheapSix Shield LowDonors Donors grade (82 + 288 * h)
  have hold : fee (82 + 288 * h) = 1 := Nat.le_antisymm hle hpos
  exact cheap_live_row_implies live hold

/-! ## Non-stratum donor line exclusions -/

/-- Any `Live` fee-1 point on a row-314 affine donor line `f` must lie in the non-special
companion-five stratum (`≡ 2098 mod 2304`, `≢ 6010930 mod 9437184`) and in `Floor LowDonors`. -/
theorem no_non_stratum_donor_point {f : Form}
    (hc : f.constant % 288 = 82) (hs : f.slope % 288 = 0) {t : ℕ}
    (live : Live (value f t)) (cheap : fee (value f t) = 1) :
    value f t % 2304 = 2098 ∧ value f t % 9437184 ≠ 6010930 ∧ Floor LowDonors (value f t) := by
  have hrow : value f t % 288 = 82 := by
    dsimp only [value]
    have h1 : (f.slope * t) % 288 = 0 := by rw [Nat.mul_mod, hs]; norm_num
    omega
  let h := value f t / 288
  have heq : value f t = 82 + 288 * h := by dsimp only [h]; omega
  rw [heq] at live cheap ⊢
  obtain ⟨_, h5, hns, hfl⟩ := cheap_live_row_implies live cheap
  exact ⟨h5, hns, hfl⟩

/-- No non-stratum row-314 affine donor line can be `Live` and fee-1 across its whole progression:
every price-valid row-314 donor line has `f.constant ≡ 2098 (mod 2304)`, `2304 ∣ f.slope`,
avoids `6010930 (mod 9437184)`, and lies pointwise inside `Floor LowDonors`. -/
theorem no_non_stratum_donor_line {f : Form}
    (hc : f.constant % 288 = 82) (hs : f.slope % 288 = 0)
    (valid : ∀ t, Live (value f t) ∧ fee (value f t) = 1) :
    f.constant % 2304 = 2098 ∧ f.slope % 2304 = 0 ∧
      ∀ t, value f t % 9437184 ≠ 6010930 ∧ Floor LowDonors (value f t) := by
  have h0 := no_non_stratum_donor_point hc hs (valid 0).1 (valid 0).2
  have h1 := no_non_stratum_donor_point hc hs (valid 1).1 (valid 1).2
  have hc2304 : f.constant % 2304 = 2098 := by
    have : value f 0 = f.constant := by dsimp only [value]; ring
    rw [this] at h0; exact h0.1
  have hs2304 : f.slope % 2304 = 0 := by
    have : value f 1 = f.constant + f.slope := by dsimp only [value]; ring
    rw [this] at h1; omega
  refine ⟨hc2304, hs2304, fun t => ?_⟩
  have ht := no_non_stratum_donor_point hc hs (valid t).1 (valid t).2
  exact ⟨ht.2.1, ht.2.2⟩

#print axioms not_live_of_mod32_25
#print axioms not_live_of_mod16_11
#print axioms fee_ge_even
#print axioms fee_ge_six
#print axioms fee_ge_raised
#print axioms fee_ge_nonfloor
#print axioms cheap_live_implies_general
#print axioms cheap_live_iff_general
#print axioms cheap_live_row_implies
#print axioms cheap_live_row_iff
#print axioms middle_cheap_live_iff
#print axioms shieldFloor_cheap_live_implies
#print axioms no_non_stratum_donor_point
#print axioms no_non_stratum_donor_line

end CollatzConjecture.Row314CheapLiveFloor
