import Collatz.Ledger.TriplingLowSecondaryWidthOneRetimed

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1600000

private theorem widthOneTotalEight_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Binary and ternary factors can share the same eight units of signed
precision. The helper prices and their residue conditions depend only on `r`. -/
theorem triplingAgreement_of_lowSecondaryWidthOneRetimedTotalEight {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w r a m : ℕ} (hindex : a + m = 8) (hshape : w + 1 = 2 ^ a * (3 ^ m * r))
    (hr16 : r % 27 ≠ 16) (hr21 : r % 27 ≠ 21)
    (hbudget : 165888 * r - 26 < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (1 + 2 * w) ↔ P w := by
  let u := 576 * r - 1
  have hr : 0 < r := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hshape
  have hu : u + 1 = 576 * r := by dsimp [u]; omega
  have hpaid := triplingAgreement_of_lowSecondaryWidthOneRetimedSix hp hW hu hr16 hr21
    (by rw [hu, ← mul_assoc]; exact hbudget) hbelow
  have hl₁ := adaptive_odd_shift (a + 1) (3 ^ m * r) (by positivity)
  have hr₁ := adaptive_odd_shift a (3 ^ m * r) (by positivity)
  have hl₂ := adaptive_odd_shift 7 (9 * r) (by positivity)
  have hr₂ := adaptive_odd_shift 6 (9 * r) (by positivity)
  rw [show 2 ^ (a + 1) * (3 ^ m * r) - 1 = 1 + 2 * w by rw [pow_succ', mul_assoc]; omega,
    ← mul_assoc, ← pow_add, show a + 1 + m = 9 by omega] at hl₁
  rw [show 2 ^ a * (3 ^ m * r) - 1 = w by omega,
    ← mul_assoc, ← pow_add, hindex] at hr₁
  rw [show 2 ^ 7 * (9 * r) - 1 = 1 + 2 * u by norm_num; omega,
    show 3 ^ 7 * (9 * r) = 3 ^ 9 * r by ring] at hl₂
  rw [show 2 ^ 6 * (9 * r) - 1 = u by norm_num; omega,
    show 3 ^ 6 * (9 * r) = 3 ^ 8 * r by ring] at hr₂
  exact (widthOneTotalEight_label hp hl₁).trans ((widthOneTotalEight_label hp hl₂).symm.trans
    (hpaid.trans ((widthOneTotalEight_label hp hr₂).trans (widthOneTotalEight_label hp hr₁).symm)))

/-- The clock-two effective-width-one row has seven binary factors and one
ternary factor at every base in this progression. -/
theorem triplingAgreement_of_clockTwoPhaseTwoH1DepthSeven {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hguard : b % 147456 = 138349) (hcharged : 1048576 * b ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  let j := b / 147456
  let k := 60 + 64 * j
  let r := 76 + 81 * j
  let w := 29183 + 31104 * j
  have hb : b = 138349 + 147456 * j := by dsimp [j]; omega
  have hw : w + 1 = 2 ^ 7 * (3 ^ 1 * r) := by dsimp [w, r]; omega
  have hrs : r % 27 = 22 := by dsimp [r]; omega
  have hbudget : 165888 * r - 26 < W b := by dsimp [r]; omega
  have htarget := triplingAgreement_of_lowSecondaryWidthOneRetimedTotalEight hp hW
    (by decide : 7 + 1 = 8) hw (by omega) (by omega) hbudget hbelow
  have hl : shortcutStep^[6] b = 1 + 2 * w := by
    rw [show b = 109 + 2 ^ 6 * (36 * k) by rw [hb]; dsimp [k]; ring, shortcutIterate_add_pow,
      show shortcutStep^[6] 109 = 47 by decide, show shortcutSlope 6 109 = 27 by decide]
    dsimp [w, k]
    ring
  have hr : shortcutStep^[7] (9 * b - 1) = w := by
    rw [show 9 * b - 1 = 980 + 2 ^ 7 * (162 * k) by rw [hb]; dsimp [k]; omega,
      shortcutIterate_add_pow, show shortcutStep^[7] 980 = 23 by decide,
      show shortcutSlope 7 980 = 3 by decide]
    dsimp [w, k]
    ring
  exact (widthOneTotalEight_label hp hl).trans (htarget.trans (widthOneTotalEight_label hp hr).symm)

#print axioms triplingAgreement_of_lowSecondaryWidthOneRetimedTotalEight
#print axioms triplingAgreement_of_clockTwoPhaseTwoH1DepthSeven

end CollatzConjecture
