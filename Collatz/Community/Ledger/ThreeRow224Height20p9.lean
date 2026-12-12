import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 224 at the original Three wallet, exact height 20: class theorems, part 9 of 14

Generated chain certificates consumed by `ThreeRow224Height20.q224_height20`; see that file. -/

namespace CollatzConjecture.ThreeRow224Height20p9
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeOriginalPrices

theorem mod_fact (α β m q : ℕ) (hβ : β % q = 0) : (α + β*m) % q = α % q := by
  rw [Nat.add_mod, Nat.mul_mod, hβ, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]

theorem nine (α β α9 β9 m : ℕ) (h1 : 1 ≤ α) (ha : α9 = 9*α - 1) (hb : β9 = 9*β) :
    9*(α + β*m) - 1 = α9 + β9*m := by
  subst ha hb
  have e : 9*β*m = 9*(β*m) := by ring
  rw [e]; omega

/-- A bottom parent below a bottom parent is bought at the original rank. -/
theorem buy {P : ℕ → Prop} (Bv c : ℕ) (hB : Bottom Bv) (hc : Bottom c) (m9 : c % 9 = 1) (hlt : c < Bv)
    (below : TriplingAgreementBelowWith rank P Bv) : P c ↔ P (9*c - 1) := by
  apply below c (by omega) m9
  rw [rank_bottom _ hc, rank_bottom _ hB]; exact hlt

/-- `a` shortcut steps on `c + 2^a 3^b m` end at `ρ + 3^(o+b) m`. -/
theorem form_run {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (c a o ρ b β γ m : ℕ)
    (hr : shortcutStep^[a] c = ρ) (ho : oddc a c = o) (hβ : β = 2^a*3^b) (hγ : γ = 3^(o+b)) :
    P (c + β*m) ↔ P (ρ + γ*m) := by
  subst hβ hγ
  have e1 : c + 2^a*3^b*m = c + 2^a*(3^b*m) := by ring
  have e2 : ρ + 3^(o+b)*m = ρ + 3^o*(3^b*m) := by ring
  rw [e1, e2, affine_run hp a, hr, ho]

/-! ### Class n = 8105 mod 9216  (B = 33994833940 + 38654705664 m), 2 helpers -/
namespace c9216_8105
theorem r849 : shortcutStep^[32] 33994833940 = 37857388 ∧ oddc 32 33994833940 = 14 := by decide
theorem r850 : shortcutStep^[32] 305953505459 = 340716482 ∧ oddc 32 305953505459 = 14 := by decide
theorem r851 : shortcutStep^[29] 4249354258 = 37857388 ∧ oddc 29 4249354258 = 14 := by decide
theorem r852 : shortcutStep^[29] 38244188321 = 3066448319 ∧ oddc 29 38244188321 = 16 := by decide
theorem r853 : shortcutStep^[28] 19122094171 = 3066448319 ∧ oddc 28 19122094171 = 16 := by decide
theorem r854 : shortcutStep^[28] 172098847538 = 340716482 ∧ oddc 28 172098847538 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (33994833940 + 38654705664*m)) :
    P (33994833940 + 38654705664*m) ↔ P (9*(33994833940 + 38654705664*m) - 1) := by
  have hB : Bottom (33994833940 + 38654705664*m) := Or.inl ((mod_fact 33994833940 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (33994833940 + 38654705664*m) ↔ P (37857388 + 43046721*m) := form_run hp 33994833940 32 14 37857388 2 38654705664 43046721 m r849.1 r849.2 (by norm_num) (by norm_num)
  have s9 : P (305953505459 + 347892350976*m) ↔ P (340716482 + 387420489*m) := form_run hp 305953505459 32 14 340716482 4 347892350976 387420489 m r850.1 r850.2 (by norm_num) (by norm_num)
  have q1 : P (4249354258 + 4831838208*m) ↔ P (38244188321 + 43486543872*m) := by
    rw [← nine 4249354258 4831838208 38244188321 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 4249354258 4831838208 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 4249354258 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (4249354258 + 4831838208*m) ↔ P (37857388 + 43046721*m) := form_run hp 4249354258 29 14 37857388 2 4831838208 43046721 m r851.1 r851.2 (by norm_num) (by norm_num)
  have up1 : P (38244188321 + 43486543872*m) ↔ P (3066448319 + 3486784401*m) := form_run hp 38244188321 29 16 3066448319 4 43486543872 3486784401 m r852.1 r852.2 (by norm_num) (by norm_num)
  have t1 : P (37857388 + 43046721*m) ↔ P (3066448319 + 3486784401*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (19122094171 + 21743271936*m) ↔ P (172098847538 + 195689447424*m) := by
    rw [← nine 19122094171 21743271936 172098847538 195689447424 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 19122094171 21743271936 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 19122094171 21743271936 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (19122094171 + 21743271936*m) ↔ P (3066448319 + 3486784401*m) := form_run hp 19122094171 28 16 3066448319 4 21743271936 3486784401 m r853.1 r853.2 (by norm_num) (by norm_num)
  have up2 : P (172098847538 + 195689447424*m) ↔ P (340716482 + 387420489*m) := form_run hp 172098847538 28 12 340716482 6 195689447424 387420489 m r854.1 r854.2 (by norm_num) (by norm_num)
  have t2 : P (3066448319 + 3486784401*m) ↔ P (340716482 + 387420489*m) := lo2.symm.trans (q2.trans up2)
  rw [nine 33994833940 38654705664 305953505459 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c9216_8105

/-! ### Class n = 8249 mod 9216  (B = 34598813716 + 38654705664 m), 2 helpers -/
namespace c9216_8249
theorem r855 : shortcutStep^[32] 34598813716 = 12843332 ∧ oddc 32 34598813716 = 13 := by decide
theorem r856 : shortcutStep^[32] 311389323443 = 115589975 ∧ oddc 32 311389323443 = 13 := by decide
theorem r857 : shortcutStep^[23] 1824546772 = 12843332 ∧ oddc 23 1824546772 = 10 := by decide
theorem r858 : shortcutStep^[23] 16420920947 = 38529992 ∧ oddc 23 16420920947 = 9 := by decide
theorem r859 : shortcutStep^[32] 34598813707 = 38529992 ∧ oddc 32 34598813707 = 14 := by decide
theorem r860 : shortcutStep^[32] 311389323362 = 115589975 ∧ oddc 32 311389323362 = 13 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (34598813716 + 38654705664*m)) :
    P (34598813716 + 38654705664*m) ↔ P (9*(34598813716 + 38654705664*m) - 1) := by
  have hB : Bottom (34598813716 + 38654705664*m) := Or.inl ((mod_fact 34598813716 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (34598813716 + 38654705664*m) ↔ P (12843332 + 14348907*m) := form_run hp 34598813716 32 13 12843332 2 38654705664 14348907 m r855.1 r855.2 (by norm_num) (by norm_num)
  have s9 : P (311389323443 + 347892350976*m) ↔ P (115589975 + 129140163*m) := form_run hp 311389323443 32 13 115589975 4 347892350976 129140163 m r856.1 r856.2 (by norm_num) (by norm_num)
  have q1 : P (1824546772 + 2038431744*m) ↔ P (16420920947 + 18345885696*m) := by
    rw [← nine 1824546772 2038431744 16420920947 18345885696 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1824546772 2038431744 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1824546772 2038431744 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (1824546772 + 2038431744*m) ↔ P (12843332 + 14348907*m) := form_run hp 1824546772 23 10 12843332 5 2038431744 14348907 m r857.1 r857.2 (by norm_num) (by norm_num)
  have up1 : P (16420920947 + 18345885696*m) ↔ P (38529992 + 43046721*m) := form_run hp 16420920947 23 9 38529992 7 18345885696 43046721 m r858.1 r858.2 (by norm_num) (by norm_num)
  have t1 : P (12843332 + 14348907*m) ↔ P (38529992 + 43046721*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (34598813707 + 38654705664*m) ↔ P (311389323362 + 347892350976*m) := by
    rw [← nine 34598813707 38654705664 311389323362 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 34598813707 38654705664 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 34598813707 38654705664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (34598813707 + 38654705664*m) ↔ P (38529992 + 43046721*m) := form_run hp 34598813707 32 14 38529992 2 38654705664 43046721 m r859.1 r859.2 (by norm_num) (by norm_num)
  have up2 : P (311389323362 + 347892350976*m) ↔ P (115589975 + 129140163*m) := form_run hp 311389323362 32 13 115589975 4 347892350976 129140163 m r860.1 r860.2 (by norm_num) (by norm_num)
  have t2 : P (38529992 + 43046721*m) ↔ P (115589975 + 129140163*m) := lo2.symm.trans (q2.trans up2)
  rw [nine 34598813716 38654705664 311389323443 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c9216_8249

/-! ### Class n = 8483 mod 9216  (B = 35580280852 + 38654705664 m), 3 helpers -/
namespace c9216_8483
theorem r861 : shortcutStep^[32] 35580280852 = 4402553 ∧ oddc 32 35580280852 = 12 := by decide
theorem r862 : shortcutStep^[32] 320222527667 = 1069820318 ∧ oddc 32 320222527667 = 15 := by decide
theorem r863 : shortcutStep^[30] 26685210763 = 1069820324 ∧ oddc 30 26685210763 = 16 := by decide
theorem r864 : shortcutStep^[30] 240166896866 = 4402553 ∧ oddc 30 240166896866 = 9 := by decide
theorem r865 : shortcutStep^[24] 11257823323 = 1069820324 ∧ oddc 24 11257823323 = 13 := by decide
theorem r866 : shortcutStep^[24] 101320409906 = 39622975 ∧ oddc 24 101320409906 = 8 := by decide
theorem r867 : shortcutStep^[32] 35580280843 = 39622975 ∧ oddc 32 35580280843 = 14 := by decide
theorem r868 : shortcutStep^[32] 320222527586 = 1069820318 ∧ oddc 32 320222527586 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (35580280852 + 38654705664*m)) :
    P (35580280852 + 38654705664*m) ↔ P (9*(35580280852 + 38654705664*m) - 1) := by
  have hB : Bottom (35580280852 + 38654705664*m) := Or.inl ((mod_fact 35580280852 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (35580280852 + 38654705664*m) ↔ P (4402553 + 4782969*m) := form_run hp 35580280852 32 12 4402553 2 38654705664 4782969 m r861.1 r861.2 (by norm_num) (by norm_num)
  have s9 : P (320222527667 + 347892350976*m) ↔ P (1069820318 + 1162261467*m) := form_run hp 320222527667 32 15 1069820318 4 347892350976 1162261467 m r862.1 r862.2 (by norm_num) (by norm_num)
  have q1 : P (26685210763 + 28991029248*m) ↔ P (240166896866 + 260919263232*m) := by
    rw [← nine 26685210763 28991029248 240166896866 260919263232 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 26685210763 28991029248 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 26685210763 28991029248 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (26685210763 + 28991029248*m) ↔ P (1069820324 + 1162261467*m) := form_run hp 26685210763 30 16 1069820324 3 28991029248 1162261467 m r863.1 r863.2 (by norm_num) (by norm_num)
  have up1 : P (240166896866 + 260919263232*m) ↔ P (4402553 + 4782969*m) := form_run hp 240166896866 30 9 4402553 5 260919263232 4782969 m r864.1 r864.2 (by norm_num) (by norm_num)
  have t1 : P (4402553 + 4782969*m) ↔ P (1069820324 + 1162261467*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (11257823323 + 12230590464*m) ↔ P (101320409906 + 110075314176*m) := by
    rw [← nine 11257823323 12230590464 101320409906 110075314176 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 11257823323 12230590464 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 11257823323 12230590464 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (11257823323 + 12230590464*m) ↔ P (1069820324 + 1162261467*m) := form_run hp 11257823323 24 13 1069820324 6 12230590464 1162261467 m r865.1 r865.2 (by norm_num) (by norm_num)
  have up2 : P (101320409906 + 110075314176*m) ↔ P (39622975 + 43046721*m) := form_run hp 101320409906 24 8 39622975 8 110075314176 43046721 m r866.1 r866.2 (by norm_num) (by norm_num)
  have t2 : P (1069820324 + 1162261467*m) ↔ P (39622975 + 43046721*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (35580280843 + 38654705664*m) ↔ P (320222527586 + 347892350976*m) := by
    rw [← nine 35580280843 38654705664 320222527586 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 35580280843 38654705664 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 35580280843 38654705664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (35580280843 + 38654705664*m) ↔ P (39622975 + 43046721*m) := form_run hp 35580280843 32 14 39622975 2 38654705664 43046721 m r867.1 r867.2 (by norm_num) (by norm_num)
  have up3 : P (320222527586 + 347892350976*m) ↔ P (1069820318 + 1162261467*m) := form_run hp 320222527586 32 15 1069820318 4 347892350976 1162261467 m r868.1 r868.2 (by norm_num) (by norm_num)
  have t3 : P (39622975 + 43046721*m) ↔ P (1069820318 + 1162261467*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 35580280852 38654705664 320222527667 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c9216_8483

/-! ### Class n = 1571 mod 18432  (B = 6589251604 + 77309411328 m), 4 helpers -/
namespace c18432_1571
theorem r869 : shortcutStep^[33] 6589251604 = 3668969 ∧ oddc 33 6589251604 = 14 := by decide
theorem r870 : shortcutStep^[33] 59303264435 = 2674676942 ∧ oddc 33 59303264435 = 18 := by decide
theorem r871 : shortcutStep^[31] 4941938827 = 33020704 ∧ oddc 31 4941938827 = 15 := by decide
theorem r872 : shortcutStep^[31] 44477449442 = 3668969 ∧ oddc 31 44477449442 = 11 := by decide
theorem r873 : shortcutStep^[13] 3339575371 = 33020704 ∧ oddc 13 3339575371 = 4 := by decide
theorem r874 : shortcutStep^[13] 30056178338 = 8024031011 ∧ oddc 13 30056178338 = 7 := by decide
theorem r875 : shortcutStep^[14] 742127860 = 33020705 ∧ oddc 14 742127860 = 6 := by decide
theorem r876 : shortcutStep^[14] 6679150739 = 8024031011 ∧ oddc 14 6679150739 = 9 := by decide
theorem r877 : shortcutStep^[33] 6589251595 = 33020705 ∧ oddc 33 6589251595 = 16 := by decide
theorem r878 : shortcutStep^[33] 59303264354 = 2674676942 ∧ oddc 33 59303264354 = 18 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (6589251604 + 77309411328*m)) :
    P (6589251604 + 77309411328*m) ↔ P (9*(6589251604 + 77309411328*m) - 1) := by
  have hB : Bottom (6589251604 + 77309411328*m) := Or.inl ((mod_fact 6589251604 77309411328 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (6589251604 + 77309411328*m) ↔ P (3668969 + 43046721*m) := form_run hp 6589251604 33 14 3668969 2 77309411328 43046721 m r869.1 r869.2 (by norm_num) (by norm_num)
  have s9 : P (59303264435 + 695784701952*m) ↔ P (2674676942 + 31381059609*m) := form_run hp 59303264435 33 18 2674676942 4 695784701952 31381059609 m r870.1 r870.2 (by norm_num) (by norm_num)
  have q1 : P (4941938827 + 57982058496*m) ↔ P (44477449442 + 521838526464*m) := by
    rw [← nine 4941938827 57982058496 44477449442 521838526464 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 4941938827 57982058496 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 4941938827 57982058496 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (4941938827 + 57982058496*m) ↔ P (33020704 + 387420489*m) := form_run hp 4941938827 31 15 33020704 3 57982058496 387420489 m r871.1 r871.2 (by norm_num) (by norm_num)
  have up1 : P (44477449442 + 521838526464*m) ↔ P (3668969 + 43046721*m) := form_run hp 44477449442 31 11 3668969 5 521838526464 43046721 m r872.1 r872.2 (by norm_num) (by norm_num)
  have t1 : P (3668969 + 43046721*m) ↔ P (33020704 + 387420489*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (3339575371 + 39182082048*m) ↔ P (30056178338 + 352638738432*m) := by
    rw [← nine 3339575371 39182082048 30056178338 352638738432 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 3339575371 39182082048 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 3339575371 39182082048 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (3339575371 + 39182082048*m) ↔ P (33020704 + 387420489*m) := form_run hp 3339575371 13 4 33020704 14 39182082048 387420489 m r873.1 r873.2 (by norm_num) (by norm_num)
  have up2 : P (30056178338 + 352638738432*m) ↔ P (8024031011 + 94143178827*m) := form_run hp 30056178338 13 7 8024031011 16 352638738432 94143178827 m r874.1 r874.2 (by norm_num) (by norm_num)
  have t2 : P (33020704 + 387420489*m) ↔ P (8024031011 + 94143178827*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (742127860 + 8707129344*m) ↔ P (6679150739 + 78364164096*m) := by
    rw [← nine 742127860 8707129344 6679150739 78364164096 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 742127860 8707129344 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 742127860 8707129344 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (742127860 + 8707129344*m) ↔ P (33020705 + 387420489*m) := form_run hp 742127860 14 6 33020705 12 8707129344 387420489 m r875.1 r875.2 (by norm_num) (by norm_num)
  have up3 : P (6679150739 + 78364164096*m) ↔ P (8024031011 + 94143178827*m) := form_run hp 6679150739 14 9 8024031011 14 78364164096 94143178827 m r876.1 r876.2 (by norm_num) (by norm_num)
  have t3 : P (8024031011 + 94143178827*m) ↔ P (33020705 + 387420489*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (6589251595 + 77309411328*m) ↔ P (59303264354 + 695784701952*m) := by
    rw [← nine 6589251595 77309411328 59303264354 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 6589251595 77309411328 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 6589251595 77309411328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (6589251595 + 77309411328*m) ↔ P (33020705 + 387420489*m) := form_run hp 6589251595 33 16 33020705 2 77309411328 387420489 m r877.1 r877.2 (by norm_num) (by norm_num)
  have up4 : P (59303264354 + 695784701952*m) ↔ P (2674676942 + 31381059609*m) := form_run hp 59303264354 33 18 2674676942 4 695784701952 31381059609 m r878.1 r878.2 (by norm_num) (by norm_num)
  have t4 : P (33020705 + 387420489*m) ↔ P (2674676942 + 31381059609*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 6589251604 77309411328 59303264435 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c18432_1571

/-! ### Class n = 2723 mod 18432  (B = 11421089812 + 77309411328 m), 2 helpers -/
namespace c18432_2723
theorem r879 : shortcutStep^[33] 11421089812 = 6359390 ∧ oddc 33 11421089812 = 14 := by decide
theorem r880 : shortcutStep^[33] 102789808307 = 171703451 ∧ oddc 33 102789808307 = 15 := by decide
theorem r881 : shortcutStep^[31] 8565817483 = 57234485 ∧ oddc 31 8565817483 = 15 := by decide
theorem r882 : shortcutStep^[31] 77092357346 = 6359390 ∧ oddc 31 77092357346 = 11 := by decide
theorem r883 : shortcutStep^[33] 11421089803 = 57234485 ∧ oddc 33 11421089803 = 16 := by decide
theorem r884 : shortcutStep^[33] 102789808226 = 171703451 ∧ oddc 33 102789808226 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (11421089812 + 77309411328*m)) :
    P (11421089812 + 77309411328*m) ↔ P (9*(11421089812 + 77309411328*m) - 1) := by
  have hB : Bottom (11421089812 + 77309411328*m) := Or.inl ((mod_fact 11421089812 77309411328 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (11421089812 + 77309411328*m) ↔ P (6359390 + 43046721*m) := form_run hp 11421089812 33 14 6359390 2 77309411328 43046721 m r879.1 r879.2 (by norm_num) (by norm_num)
  have s9 : P (102789808307 + 695784701952*m) ↔ P (171703451 + 1162261467*m) := form_run hp 102789808307 33 15 171703451 4 695784701952 1162261467 m r880.1 r880.2 (by norm_num) (by norm_num)
  have q1 : P (8565817483 + 57982058496*m) ↔ P (77092357346 + 521838526464*m) := by
    rw [← nine 8565817483 57982058496 77092357346 521838526464 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 8565817483 57982058496 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 8565817483 57982058496 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (8565817483 + 57982058496*m) ↔ P (57234485 + 387420489*m) := form_run hp 8565817483 31 15 57234485 3 57982058496 387420489 m r881.1 r881.2 (by norm_num) (by norm_num)
  have up1 : P (77092357346 + 521838526464*m) ↔ P (6359390 + 43046721*m) := form_run hp 77092357346 31 11 6359390 5 521838526464 43046721 m r882.1 r882.2 (by norm_num) (by norm_num)
  have t1 : P (6359390 + 43046721*m) ↔ P (57234485 + 387420489*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (11421089803 + 77309411328*m) ↔ P (102789808226 + 695784701952*m) := by
    rw [← nine 11421089803 77309411328 102789808226 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 11421089803 77309411328 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 11421089803 77309411328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (11421089803 + 77309411328*m) ↔ P (57234485 + 387420489*m) := form_run hp 11421089803 33 16 57234485 2 77309411328 387420489 m r883.1 r883.2 (by norm_num) (by norm_num)
  have up2 : P (102789808226 + 695784701952*m) ↔ P (171703451 + 1162261467*m) := form_run hp 102789808226 33 15 171703451 4 695784701952 1162261467 m r884.1 r884.2 (by norm_num) (by norm_num)
  have t2 : P (57234485 + 387420489*m) ↔ P (171703451 + 1162261467*m) := lo2.symm.trans (q2.trans up2)
  rw [nine 11421089812 77309411328 102789808307 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c18432_2723

/-! ### Class n = 2921 mod 18432  (B = 12251562004 + 77309411328 m), 4 helpers -/
namespace c18432_2921
theorem r885 : shortcutStep^[33] 12251562004 = 6821804 ∧ oddc 33 12251562004 = 14 := by decide
theorem r886 : shortcutStep^[33] 110264058035 = 61396228 ∧ oddc 33 110264058035 = 14 := by decide
theorem r887 : shortcutStep^[29] 765722674 = 2273935 ∧ oddc 29 765722674 = 13 := by decide
theorem r888 : shortcutStep^[29] 6891504065 = 6821804 ∧ oddc 29 6891504065 = 12 := by decide
theorem r889 : shortcutStep^[25] 11629412596 = 2273935 ∧ oddc 25 11629412596 = 8 := by decide
theorem r890 : shortcutStep^[25] 104664713363 = 1657698155 ∧ oddc 25 104664713363 = 12 := by decide
theorem r891 : shortcutStep^[22] 4361029723 = 552566051 ∧ oddc 22 4361029723 = 12 := by decide
theorem r892 : shortcutStep^[22] 39249267506 = 1657698155 ∧ oddc 22 39249267506 = 11 := by decide
theorem r893 : shortcutStep^[25] 11629412587 = 61396228 ∧ oddc 25 11629412587 = 11 := by decide
theorem r894 : shortcutStep^[25] 104664713282 = 552566051 ∧ oddc 25 104664713282 = 11 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (12251562004 + 77309411328*m)) :
    P (12251562004 + 77309411328*m) ↔ P (9*(12251562004 + 77309411328*m) - 1) := by
  have hB : Bottom (12251562004 + 77309411328*m) := Or.inl ((mod_fact 12251562004 77309411328 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (12251562004 + 77309411328*m) ↔ P (6821804 + 43046721*m) := form_run hp 12251562004 33 14 6821804 2 77309411328 43046721 m r885.1 r885.2 (by norm_num) (by norm_num)
  have s9 : P (110264058035 + 695784701952*m) ↔ P (61396228 + 387420489*m) := form_run hp 110264058035 33 14 61396228 4 695784701952 387420489 m r886.1 r886.2 (by norm_num) (by norm_num)
  have q1 : P (765722674 + 4831838208*m) ↔ P (6891504065 + 43486543872*m) := by
    rw [← nine 765722674 4831838208 6891504065 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 765722674 4831838208 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 765722674 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (765722674 + 4831838208*m) ↔ P (2273935 + 14348907*m) := form_run hp 765722674 29 13 2273935 2 4831838208 14348907 m r887.1 r887.2 (by norm_num) (by norm_num)
  have up1 : P (6891504065 + 43486543872*m) ↔ P (6821804 + 43046721*m) := form_run hp 6891504065 29 12 6821804 4 43486543872 43046721 m r888.1 r888.2 (by norm_num) (by norm_num)
  have t1 : P (6821804 + 43046721*m) ↔ P (2273935 + 14348907*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (11629412596 + 73383542784*m) ↔ P (104664713363 + 660451885056*m) := by
    rw [← nine 11629412596 73383542784 104664713363 660451885056 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 11629412596 73383542784 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 11629412596 73383542784 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (11629412596 + 73383542784*m) ↔ P (2273935 + 14348907*m) := form_run hp 11629412596 25 8 2273935 7 73383542784 14348907 m r889.1 r889.2 (by norm_num) (by norm_num)
  have up2 : P (104664713363 + 660451885056*m) ↔ P (1657698155 + 10460353203*m) := form_run hp 104664713363 25 12 1657698155 9 660451885056 10460353203 m r890.1 r890.2 (by norm_num) (by norm_num)
  have t2 : P (2273935 + 14348907*m) ↔ P (1657698155 + 10460353203*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (4361029723 + 27518828544*m) ↔ P (39249267506 + 247669456896*m) := by
    rw [← nine 4361029723 27518828544 39249267506 247669456896 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 4361029723 27518828544 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 4361029723 27518828544 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (4361029723 + 27518828544*m) ↔ P (552566051 + 3486784401*m) := form_run hp 4361029723 22 12 552566051 8 27518828544 3486784401 m r891.1 r891.2 (by norm_num) (by norm_num)
  have up3 : P (39249267506 + 247669456896*m) ↔ P (1657698155 + 10460353203*m) := form_run hp 39249267506 22 11 1657698155 10 247669456896 10460353203 m r892.1 r892.2 (by norm_num) (by norm_num)
  have t3 : P (1657698155 + 10460353203*m) ↔ P (552566051 + 3486784401*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (11629412587 + 73383542784*m) ↔ P (104664713282 + 660451885056*m) := by
    rw [← nine 11629412587 73383542784 104664713282 660451885056 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 11629412587 73383542784 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 11629412587 73383542784 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (11629412587 + 73383542784*m) ↔ P (61396228 + 387420489*m) := form_run hp 11629412587 25 11 61396228 7 73383542784 387420489 m r893.1 r893.2 (by norm_num) (by norm_num)
  have up4 : P (104664713282 + 660451885056*m) ↔ P (552566051 + 3486784401*m) := form_run hp 104664713282 25 11 552566051 9 660451885056 3486784401 m r894.1 r894.2 (by norm_num) (by norm_num)
  have t4 : P (552566051 + 3486784401*m) ↔ P (61396228 + 387420489*m) := up4.symm.trans (q4.symm.trans lo4)
  rw [nine 12251562004 77309411328 110264058035 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c18432_2921

/-! ### Class n = 3587 mod 18432  (B = 15044968468 + 77309411328 m), 6 helpers -/
namespace c18432_3587
theorem r895 : shortcutStep^[33] 15044968468 = 310267 ∧ oddc 33 15044968468 = 11 := by decide
theorem r896 : shortcutStep^[33] 135404716211 = 75394819 ∧ oddc 33 135404716211 = 14 := by decide
theorem r897 : shortcutStep^[18] 3012391252 = 310267 ∧ oddc 18 3012391252 = 3 := by decide
theorem r898 : shortcutStep^[18] 27111521267 = 678553357 ∧ oddc 18 27111521267 = 8 := by decide
theorem r899 : shortcutStep^[25] 176308219 = 678553357 ∧ oddc 25 176308219 = 17 := by decide
theorem r900 : shortcutStep^[25] 1586773970 = 75394820 ∧ oddc 25 1586773970 = 13 := by decide
theorem r901 : shortcutStep^[28] 12694192363 = 6106980413 ∧ oddc 28 12694192363 = 17 := by decide
theorem r902 : shortcutStep^[28] 114247731266 = 75394820 ∧ oddc 28 114247731266 = 11 := by decide
theorem r903 : shortcutStep^[12] 11437673419 = 2035660139 ∧ oddc 12 11437673419 = 6 := by decide
theorem r904 : shortcutStep^[12] 102939060770 = 6106980413 ∧ oddc 12 102939060770 = 5 := by decide
theorem r905 : shortcutStep^[25] 4760322139 = 2035660139 ∧ oddc 25 4760322139 = 15 := by decide
theorem r906 : shortcutStep^[25] 42842899250 = 678553382 ∧ oddc 25 42842899250 = 12 := by decide
theorem r907 : shortcutStep^[33] 15044968459 = 678553382 ∧ oddc 33 15044968459 = 18 := by decide
theorem r908 : shortcutStep^[33] 135404716130 = 75394819 ∧ oddc 33 135404716130 = 14 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (15044968468 + 77309411328*m)) :
    P (15044968468 + 77309411328*m) ↔ P (9*(15044968468 + 77309411328*m) - 1) := by
  have hB : Bottom (15044968468 + 77309411328*m) := Or.inl ((mod_fact 15044968468 77309411328 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (15044968468 + 77309411328*m) ↔ P (310267 + 1594323*m) := form_run hp 15044968468 33 11 310267 2 77309411328 1594323 m r895.1 r895.2 (by norm_num) (by norm_num)
  have s9 : P (135404716211 + 695784701952*m) ↔ P (75394819 + 387420489*m) := form_run hp 135404716211 33 14 75394819 4 695784701952 387420489 m r896.1 r896.2 (by norm_num) (by norm_num)
  have q1 : P (3012391252 + 15479341056*m) ↔ P (27111521267 + 139314069504*m) := by
    rw [← nine 3012391252 15479341056 27111521267 139314069504 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 3012391252 15479341056 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 3012391252 15479341056 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (3012391252 + 15479341056*m) ↔ P (310267 + 1594323*m) := form_run hp 3012391252 18 3 310267 10 15479341056 1594323 m r897.1 r897.2 (by norm_num) (by norm_num)
  have up1 : P (27111521267 + 139314069504*m) ↔ P (678553357 + 3486784401*m) := form_run hp 27111521267 18 8 678553357 12 139314069504 3486784401 m r898.1 r898.2 (by norm_num) (by norm_num)
  have t1 : P (310267 + 1594323*m) ↔ P (678553357 + 3486784401*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (176308219 + 905969664*m) ↔ P (1586773970 + 8153726976*m) := by
    rw [← nine 176308219 905969664 1586773970 8153726976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 176308219 905969664 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 176308219 905969664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (176308219 + 905969664*m) ↔ P (678553357 + 3486784401*m) := form_run hp 176308219 25 17 678553357 3 905969664 3486784401 m r899.1 r899.2 (by norm_num) (by norm_num)
  have up2 : P (1586773970 + 8153726976*m) ↔ P (75394820 + 387420489*m) := form_run hp 1586773970 25 13 75394820 5 8153726976 387420489 m r900.1 r900.2 (by norm_num) (by norm_num)
  have t2 : P (678553357 + 3486784401*m) ↔ P (75394820 + 387420489*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (12694192363 + 65229815808*m) ↔ P (114247731266 + 587068342272*m) := by
    rw [← nine 12694192363 65229815808 114247731266 587068342272 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 12694192363 65229815808 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 12694192363 65229815808 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (12694192363 + 65229815808*m) ↔ P (6106980413 + 31381059609*m) := form_run hp 12694192363 28 17 6106980413 5 65229815808 31381059609 m r901.1 r901.2 (by norm_num) (by norm_num)
  have up3 : P (114247731266 + 587068342272*m) ↔ P (75394820 + 387420489*m) := form_run hp 114247731266 28 11 75394820 7 587068342272 387420489 m r902.1 r902.2 (by norm_num) (by norm_num)
  have t3 : P (75394820 + 387420489*m) ↔ P (6106980413 + 31381059609*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (11437673419 + 58773123072*m) ↔ P (102939060770 + 528958107648*m) := by
    rw [← nine 11437673419 58773123072 102939060770 528958107648 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 11437673419 58773123072 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 11437673419 58773123072 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (11437673419 + 58773123072*m) ↔ P (2035660139 + 10460353203*m) := form_run hp 11437673419 12 6 2035660139 15 58773123072 10460353203 m r903.1 r903.2 (by norm_num) (by norm_num)
  have up4 : P (102939060770 + 528958107648*m) ↔ P (6106980413 + 31381059609*m) := form_run hp 102939060770 12 5 6106980413 17 528958107648 31381059609 m r904.1 r904.2 (by norm_num) (by norm_num)
  have t4 : P (6106980413 + 31381059609*m) ↔ P (2035660139 + 10460353203*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (4760322139 + 24461180928*m) ↔ P (42842899250 + 220150628352*m) := by
    rw [← nine 4760322139 24461180928 42842899250 220150628352 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 4760322139 24461180928 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 4760322139 24461180928 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (4760322139 + 24461180928*m) ↔ P (2035660139 + 10460353203*m) := form_run hp 4760322139 25 15 2035660139 6 24461180928 10460353203 m r905.1 r905.2 (by norm_num) (by norm_num)
  have up5 : P (42842899250 + 220150628352*m) ↔ P (678553382 + 3486784401*m) := form_run hp 42842899250 25 12 678553382 8 220150628352 3486784401 m r906.1 r906.2 (by norm_num) (by norm_num)
  have t5 : P (2035660139 + 10460353203*m) ↔ P (678553382 + 3486784401*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (15044968459 + 77309411328*m) ↔ P (135404716130 + 695784701952*m) := by
    rw [← nine 15044968459 77309411328 135404716130 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 15044968459 77309411328 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 15044968459 77309411328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (15044968459 + 77309411328*m) ↔ P (678553382 + 3486784401*m) := form_run hp 15044968459 33 18 678553382 2 77309411328 3486784401 m r907.1 r907.2 (by norm_num) (by norm_num)
  have up6 : P (135404716130 + 695784701952*m) ↔ P (75394819 + 387420489*m) := form_run hp 135404716130 33 14 75394819 4 695784701952 387420489 m r908.1 r908.2 (by norm_num) (by norm_num)
  have t6 : P (678553382 + 3486784401*m) ↔ P (75394819 + 387420489*m) := lo6.symm.trans (q6.trans up6)
  rw [nine 15044968468 77309411328 135404716211 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (s9.symm)))))))
end c18432_3587

/-! ### Class n = 5315 mod 18432  (B = 22292725780 + 77309411328 m), 2 helpers -/
namespace c18432_5315
theorem r909 : shortcutStep^[33] 22292725780 = 12412835 ∧ oddc 33 22292725780 = 14 := by decide
theorem r910 : shortcutStep^[33] 200634532019 = 111715490 ∧ oddc 33 200634532019 = 14 := by decide
theorem r911 : shortcutStep^[30] 8359772491 = 12412835 ∧ oddc 30 8359772491 = 13 := by decide
theorem r912 : shortcutStep^[30] 75237952418 = 37238498 ∧ oddc 30 75237952418 = 12 := by decide
theorem r913 : shortcutStep^[31] 16719544180 = 111715490 ∧ oddc 31 16719544180 = 15 := by decide
theorem r914 : shortcutStep^[31] 150475897619 = 37238498 ∧ oddc 31 150475897619 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (22292725780 + 77309411328*m)) :
    P (22292725780 + 77309411328*m) ↔ P (9*(22292725780 + 77309411328*m) - 1) := by
  have hB : Bottom (22292725780 + 77309411328*m) := Or.inl ((mod_fact 22292725780 77309411328 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (22292725780 + 77309411328*m) ↔ P (12412835 + 43046721*m) := form_run hp 22292725780 33 14 12412835 2 77309411328 43046721 m r909.1 r909.2 (by norm_num) (by norm_num)
  have s9 : P (200634532019 + 695784701952*m) ↔ P (111715490 + 387420489*m) := form_run hp 200634532019 33 14 111715490 4 695784701952 387420489 m r910.1 r910.2 (by norm_num) (by norm_num)
  have q1 : P (8359772491 + 28991029248*m) ↔ P (75237952418 + 260919263232*m) := by
    rw [← nine 8359772491 28991029248 75237952418 260919263232 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 8359772491 28991029248 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 8359772491 28991029248 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (8359772491 + 28991029248*m) ↔ P (12412835 + 43046721*m) := form_run hp 8359772491 30 13 12412835 3 28991029248 43046721 m r911.1 r911.2 (by norm_num) (by norm_num)
  have up1 : P (75237952418 + 260919263232*m) ↔ P (37238498 + 129140163*m) := form_run hp 75237952418 30 12 37238498 5 260919263232 129140163 m r912.1 r912.2 (by norm_num) (by norm_num)
  have t1 : P (12412835 + 43046721*m) ↔ P (37238498 + 129140163*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (16719544180 + 57982058496*m) ↔ P (150475897619 + 521838526464*m) := by
    rw [← nine 16719544180 57982058496 150475897619 521838526464 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 16719544180 57982058496 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 16719544180 57982058496 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (16719544180 + 57982058496*m) ↔ P (111715490 + 387420489*m) := form_run hp 16719544180 31 15 111715490 3 57982058496 387420489 m r913.1 r913.2 (by norm_num) (by norm_num)
  have up2 : P (150475897619 + 521838526464*m) ↔ P (37238498 + 129140163*m) := form_run hp 150475897619 31 12 37238498 5 521838526464 129140163 m r914.1 r914.2 (by norm_num) (by norm_num)
  have t2 : P (37238498 + 129140163*m) ↔ P (111715490 + 387420489*m) := up2.symm.trans (q2.symm.trans lo2)
  rw [nine 22292725780 77309411328 200634532019 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c18432_5315

/-! ### Class n = 5801 mod 18432  (B = 24331157524 + 77309411328 m), 2 helpers -/
namespace c18432_5801
theorem r915 : shortcutStep^[33] 24331157524 = 13547854 ∧ oddc 33 24331157524 = 14 := by decide
theorem r916 : shortcutStep^[33] 218980417715 = 40643560 ∧ oddc 33 218980417715 = 13 := by decide
theorem r917 : shortcutStep^[32] 12165578866 = 13547854 ∧ oddc 32 12165578866 = 14 := by decide
theorem r918 : shortcutStep^[32] 109490209793 = 365792039 ∧ oddc 32 109490209793 = 15 := by decide
theorem r919 : shortcutStep^[28] 6843138139 = 365792039 ∧ oddc 28 6843138139 = 15 := by decide
theorem r920 : shortcutStep^[28] 61588243250 = 40643560 ∧ oddc 28 61588243250 = 11 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (24331157524 + 77309411328*m)) :
    P (24331157524 + 77309411328*m) ↔ P (9*(24331157524 + 77309411328*m) - 1) := by
  have hB : Bottom (24331157524 + 77309411328*m) := Or.inl ((mod_fact 24331157524 77309411328 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (24331157524 + 77309411328*m) ↔ P (13547854 + 43046721*m) := form_run hp 24331157524 33 14 13547854 2 77309411328 43046721 m r915.1 r915.2 (by norm_num) (by norm_num)
  have s9 : P (218980417715 + 695784701952*m) ↔ P (40643560 + 129140163*m) := form_run hp 218980417715 33 13 40643560 4 695784701952 129140163 m r916.1 r916.2 (by norm_num) (by norm_num)
  have q1 : P (12165578866 + 38654705664*m) ↔ P (109490209793 + 347892350976*m) := by
    rw [← nine 12165578866 38654705664 109490209793 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 12165578866 38654705664 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 12165578866 38654705664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (12165578866 + 38654705664*m) ↔ P (13547854 + 43046721*m) := form_run hp 12165578866 32 14 13547854 2 38654705664 43046721 m r917.1 r917.2 (by norm_num) (by norm_num)
  have up1 : P (109490209793 + 347892350976*m) ↔ P (365792039 + 1162261467*m) := form_run hp 109490209793 32 15 365792039 4 347892350976 1162261467 m r918.1 r918.2 (by norm_num) (by norm_num)
  have t1 : P (13547854 + 43046721*m) ↔ P (365792039 + 1162261467*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (6843138139 + 21743271936*m) ↔ P (61588243250 + 195689447424*m) := by
    rw [← nine 6843138139 21743271936 61588243250 195689447424 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 6843138139 21743271936 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 6843138139 21743271936 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (6843138139 + 21743271936*m) ↔ P (365792039 + 1162261467*m) := form_run hp 6843138139 28 15 365792039 4 21743271936 1162261467 m r919.1 r919.2 (by norm_num) (by norm_num)
  have up2 : P (61588243250 + 195689447424*m) ↔ P (40643560 + 129140163*m) := form_run hp 61588243250 28 11 40643560 6 195689447424 129140163 m r920.1 r920.2 (by norm_num) (by norm_num)
  have t2 : P (365792039 + 1162261467*m) ↔ P (40643560 + 129140163*m) := lo2.symm.trans (q2.trans up2)
  rw [nine 24331157524 77309411328 218980417715 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c18432_5801

end CollatzConjecture.ThreeRow224Height20p9
