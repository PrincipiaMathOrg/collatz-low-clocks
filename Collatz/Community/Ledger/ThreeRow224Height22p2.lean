import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 224 at the original Three wallet, exact height 22: class theorems, part 2 of 3

Generated chain certificates consumed by `ThreeRow224Height22.q224_height22`; see that file. -/

namespace CollatzConjecture.ThreeRow224Height22p2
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

/-! ### Class n = 737 mod 1152  (B = 12364808212 + 19327352832 m), 4 helpers -/
namespace c1152_737
theorem r125 : shortcutStep^[31] 12364808212 = 3059938 ∧ oddc 31 12364808212 = 12 := by decide
theorem r126 : shortcutStep^[31] 111283273907 = 743564852 ∧ oddc 31 111283273907 = 15 := by decide
theorem r127 : shortcutStep^[27] 6955205140 = 3059938 ∧ oddc 27 6955205140 = 10 := by decide
theorem r128 : shortcutStep^[27] 62596846259 = 247854968 ∧ oddc 27 62596846259 = 12 := by decide
theorem r129 : shortcutStep^[28] 4636803403 = 3059939 ∧ oddc 28 4636803403 = 11 := by decide
theorem r130 : shortcutStep^[28] 41731230626 = 247854968 ∧ oddc 28 41731230626 = 13 := by decide
theorem r131 : shortcutStep^[27] 6955204852 = 3059939 ∧ oddc 27 6955204852 = 10 := by decide
theorem r132 : shortcutStep^[27] 62596843667 = 82618319 ∧ oddc 27 62596843667 = 11 := by decide
theorem r133 : shortcutStep^[31] 12364808203 = 82618319 ∧ oddc 31 12364808203 = 15 := by decide
theorem r134 : shortcutStep^[31] 111283273826 = 743564852 ∧ oddc 31 111283273826 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (12364808212 + 19327352832*m)) :
    P (12364808212 + 19327352832*m) ↔ P (9*(12364808212 + 19327352832*m) - 1) := by
  have hB : Bottom (12364808212 + 19327352832*m) := Or.inl ((mod_fact 12364808212 19327352832 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (12364808212 + 19327352832*m) ↔ P (3059938 + 4782969*m) := form_run hp 12364808212 31 12 3059938 2 19327352832 4782969 m r125.1 r125.2 (by norm_num) (by norm_num)
  have s9 : P (111283273907 + 173946175488*m) ↔ P (743564852 + 1162261467*m) := form_run hp 111283273907 31 15 743564852 4 173946175488 1162261467 m r126.1 r126.2 (by norm_num) (by norm_num)
  have q1 : P (6955205140 + 10871635968*m) ↔ P (62596846259 + 97844723712*m) := by
    rw [← nine 6955205140 10871635968 62596846259 97844723712 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 6955205140 10871635968 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 6955205140 10871635968 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (6955205140 + 10871635968*m) ↔ P (3059938 + 4782969*m) := form_run hp 6955205140 27 10 3059938 4 10871635968 4782969 m r127.1 r127.2 (by norm_num) (by norm_num)
  have up1 : P (62596846259 + 97844723712*m) ↔ P (247854968 + 387420489*m) := form_run hp 62596846259 27 12 247854968 6 97844723712 387420489 m r128.1 r128.2 (by norm_num) (by norm_num)
  have t1 : P (3059938 + 4782969*m) ↔ P (247854968 + 387420489*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (4636803403 + 7247757312*m) ↔ P (41731230626 + 65229815808*m) := by
    rw [← nine 4636803403 7247757312 41731230626 65229815808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 4636803403 7247757312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 4636803403 7247757312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (4636803403 + 7247757312*m) ↔ P (3059939 + 4782969*m) := form_run hp 4636803403 28 11 3059939 3 7247757312 4782969 m r129.1 r129.2 (by norm_num) (by norm_num)
  have up2 : P (41731230626 + 65229815808*m) ↔ P (247854968 + 387420489*m) := form_run hp 41731230626 28 13 247854968 5 65229815808 387420489 m r130.1 r130.2 (by norm_num) (by norm_num)
  have t2 : P (247854968 + 387420489*m) ↔ P (3059939 + 4782969*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (6955204852 + 10871635968*m) ↔ P (62596843667 + 97844723712*m) := by
    rw [← nine 6955204852 10871635968 62596843667 97844723712 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 6955204852 10871635968 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 6955204852 10871635968 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (6955204852 + 10871635968*m) ↔ P (3059939 + 4782969*m) := form_run hp 6955204852 27 10 3059939 4 10871635968 4782969 m r131.1 r131.2 (by norm_num) (by norm_num)
  have up3 : P (62596843667 + 97844723712*m) ↔ P (82618319 + 129140163*m) := form_run hp 62596843667 27 11 82618319 6 97844723712 129140163 m r132.1 r132.2 (by norm_num) (by norm_num)
  have t3 : P (3059939 + 4782969*m) ↔ P (82618319 + 129140163*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (12364808203 + 19327352832*m) ↔ P (111283273826 + 173946175488*m) := by
    rw [← nine 12364808203 19327352832 111283273826 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 12364808203 19327352832 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 12364808203 19327352832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (12364808203 + 19327352832*m) ↔ P (82618319 + 129140163*m) := form_run hp 12364808203 31 15 82618319 2 19327352832 129140163 m r133.1 r133.2 (by norm_num) (by norm_num)
  have up4 : P (111283273826 + 173946175488*m) ↔ P (743564852 + 1162261467*m) := form_run hp 111283273826 31 15 743564852 4 173946175488 1162261467 m r134.1 r134.2 (by norm_num) (by norm_num)
  have t4 : P (82618319 + 129140163*m) ↔ P (743564852 + 1162261467*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 12364808212 19327352832 111283273907 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c1152_737

/-! ### Class n = 899 mod 1152  (B = 15082717204 + 19327352832 m), 3 helpers -/
namespace c1152_899
theorem r135 : shortcutStep^[31] 15082717204 = 100778660 ∧ oddc 31 15082717204 = 15 := by decide
theorem r136 : shortcutStep^[31] 135744454835 = 11197628 ∧ oddc 31 135744454835 = 11 := by decide
theorem r137 : shortcutStep^[25] 6363021844 = 414727 ∧ oddc 25 6363021844 = 7 := by decide
theorem r138 : shortcutStep^[25] 57267196595 = 100778660 ∧ oddc 25 57267196595 = 10 := by decide
theorem r139 : shortcutStep^[14] 754987348 = 414727 ∧ oddc 14 754987348 = 2 := by decide
theorem r140 : shortcutStep^[14] 6794886131 = 302335937 ∧ oddc 14 6794886131 = 6 := by decide
theorem r141 : shortcutStep^[30] 7541358139 = 11197628 ∧ oddc 30 7541358139 = 13 := by decide
theorem r142 : shortcutStep^[30] 67872223250 = 302335937 ∧ oddc 30 67872223250 = 14 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (15082717204 + 19327352832*m)) :
    P (15082717204 + 19327352832*m) ↔ P (9*(15082717204 + 19327352832*m) - 1) := by
  have hB : Bottom (15082717204 + 19327352832*m) := Or.inl ((mod_fact 15082717204 19327352832 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (15082717204 + 19327352832*m) ↔ P (100778660 + 129140163*m) := form_run hp 15082717204 31 15 100778660 2 19327352832 129140163 m r135.1 r135.2 (by norm_num) (by norm_num)
  have s9 : P (135744454835 + 173946175488*m) ↔ P (11197628 + 14348907*m) := form_run hp 135744454835 31 11 11197628 4 173946175488 14348907 m r136.1 r136.2 (by norm_num) (by norm_num)
  have q1 : P (6363021844 + 8153726976*m) ↔ P (57267196595 + 73383542784*m) := by
    rw [← nine 6363021844 8153726976 57267196595 73383542784 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 6363021844 8153726976 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 6363021844 8153726976 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (6363021844 + 8153726976*m) ↔ P (414727 + 531441*m) := form_run hp 6363021844 25 7 414727 5 8153726976 531441 m r137.1 r137.2 (by norm_num) (by norm_num)
  have up1 : P (57267196595 + 73383542784*m) ↔ P (100778660 + 129140163*m) := form_run hp 57267196595 25 10 100778660 7 73383542784 129140163 m r138.1 r138.2 (by norm_num) (by norm_num)
  have t1 : P (100778660 + 129140163*m) ↔ P (414727 + 531441*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (754987348 + 967458816*m) ↔ P (6794886131 + 8707129344*m) := by
    rw [← nine 754987348 967458816 6794886131 8707129344 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 754987348 967458816 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 754987348 967458816 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (754987348 + 967458816*m) ↔ P (414727 + 531441*m) := form_run hp 754987348 14 2 414727 10 967458816 531441 m r139.1 r139.2 (by norm_num) (by norm_num)
  have up2 : P (6794886131 + 8707129344*m) ↔ P (302335937 + 387420489*m) := form_run hp 6794886131 14 6 302335937 12 8707129344 387420489 m r140.1 r140.2 (by norm_num) (by norm_num)
  have t2 : P (414727 + 531441*m) ↔ P (302335937 + 387420489*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (7541358139 + 9663676416*m) ↔ P (67872223250 + 86973087744*m) := by
    rw [← nine 7541358139 9663676416 67872223250 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 7541358139 9663676416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 7541358139 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (7541358139 + 9663676416*m) ↔ P (11197628 + 14348907*m) := form_run hp 7541358139 30 13 11197628 2 9663676416 14348907 m r141.1 r141.2 (by norm_num) (by norm_num)
  have up3 : P (67872223250 + 86973087744*m) ↔ P (302335937 + 387420489*m) := form_run hp 67872223250 30 14 302335937 4 86973087744 387420489 m r142.1 r142.2 (by norm_num) (by norm_num)
  have t3 : P (302335937 + 387420489*m) ↔ P (11197628 + 14348907*m) := up3.symm.trans (q3.symm.trans lo3)
  rw [nine 15082717204 19327352832 135744454835 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c1152_899

/-! ### Class n = 449 mod 2304  (B = 7532970004 + 38654705664 m), 3 helpers -/
namespace c2304_449
theorem r143 : shortcutStep^[32] 7532970004 = 932098 ∧ oddc 32 7532970004 = 12 := by decide
theorem r144 : shortcutStep^[32] 67796730035 = 25166638 ∧ oddc 32 67796730035 = 13 := by decide
theorem r145 : shortcutStep^[21] 297934795 = 932098 ∧ oddc 21 297934795 = 8 := by decide
theorem r146 : shortcutStep^[21] 2681413154 = 8388878 ∧ oddc 21 2681413154 = 8 := by decide
theorem r147 : shortcutStep^[24] 264830932 = 25166639 ∧ oddc 24 264830932 = 13 := by decide
theorem r148 : shortcutStep^[24] 2383478387 = 8388878 ∧ oddc 24 2383478387 = 10 := by decide
theorem r149 : shortcutStep^[32] 7532969995 = 25166639 ∧ oddc 32 7532969995 = 15 := by decide
theorem r150 : shortcutStep^[32] 67796729954 = 25166638 ∧ oddc 32 67796729954 = 13 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (7532970004 + 38654705664*m)) :
    P (7532970004 + 38654705664*m) ↔ P (9*(7532970004 + 38654705664*m) - 1) := by
  have hB : Bottom (7532970004 + 38654705664*m) := Or.inl ((mod_fact 7532970004 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (7532970004 + 38654705664*m) ↔ P (932098 + 4782969*m) := form_run hp 7532970004 32 12 932098 2 38654705664 4782969 m r143.1 r143.2 (by norm_num) (by norm_num)
  have s9 : P (67796730035 + 347892350976*m) ↔ P (25166638 + 129140163*m) := form_run hp 67796730035 32 13 25166638 4 347892350976 129140163 m r144.1 r144.2 (by norm_num) (by norm_num)
  have q1 : P (297934795 + 1528823808*m) ↔ P (2681413154 + 13759414272*m) := by
    rw [← nine 297934795 1528823808 2681413154 13759414272 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 297934795 1528823808 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 297934795 1528823808 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (297934795 + 1528823808*m) ↔ P (932098 + 4782969*m) := form_run hp 297934795 21 8 932098 6 1528823808 4782969 m r145.1 r145.2 (by norm_num) (by norm_num)
  have up1 : P (2681413154 + 13759414272*m) ↔ P (8388878 + 43046721*m) := form_run hp 2681413154 21 8 8388878 8 13759414272 43046721 m r146.1 r146.2 (by norm_num) (by norm_num)
  have t1 : P (932098 + 4782969*m) ↔ P (8388878 + 43046721*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (264830932 + 1358954496*m) ↔ P (2383478387 + 12230590464*m) := by
    rw [← nine 264830932 1358954496 2383478387 12230590464 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 264830932 1358954496 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 264830932 1358954496 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (264830932 + 1358954496*m) ↔ P (25166639 + 129140163*m) := form_run hp 264830932 24 13 25166639 4 1358954496 129140163 m r147.1 r147.2 (by norm_num) (by norm_num)
  have up2 : P (2383478387 + 12230590464*m) ↔ P (8388878 + 43046721*m) := form_run hp 2383478387 24 10 8388878 6 12230590464 43046721 m r148.1 r148.2 (by norm_num) (by norm_num)
  have t2 : P (8388878 + 43046721*m) ↔ P (25166639 + 129140163*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (7532969995 + 38654705664*m) ↔ P (67796729954 + 347892350976*m) := by
    rw [← nine 7532969995 38654705664 67796729954 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 7532969995 38654705664 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 7532969995 38654705664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (7532969995 + 38654705664*m) ↔ P (25166639 + 129140163*m) := form_run hp 7532969995 32 15 25166639 2 38654705664 129140163 m r149.1 r149.2 (by norm_num) (by norm_num)
  have up3 : P (67796729954 + 347892350976*m) ↔ P (25166638 + 129140163*m) := form_run hp 67796729954 32 13 25166638 4 347892350976 129140163 m r150.1 r150.2 (by norm_num) (by norm_num)
  have t3 : P (25166639 + 129140163*m) ↔ P (25166638 + 129140163*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 7532970004 38654705664 67796730035 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c2304_449

/-! ### Class n = 467 mod 2304  (B = 7834959892 + 38654705664 m), 2 helpers -/
namespace c2304_467
theorem r151 : shortcutStep^[32] 7834959892 = 8725184 ∧ oddc 32 7834959892 = 14 := by decide
theorem r152 : shortcutStep^[32] 70514639027 = 235579913 ∧ oddc 32 70514639027 = 15 := by decide
theorem r153 : shortcutStep^[21] 309878740 = 8725184 ∧ oddc 21 309878740 = 10 := by decide
theorem r154 : shortcutStep^[21] 2788908659 = 2908394 ∧ oddc 21 2788908659 = 7 := by decide
theorem r155 : shortcutStep^[32] 7834959883 = 2908394 ∧ oddc 32 7834959883 = 13 := by decide
theorem r156 : shortcutStep^[32] 70514638946 = 235579913 ∧ oddc 32 70514638946 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (7834959892 + 38654705664*m)) :
    P (7834959892 + 38654705664*m) ↔ P (9*(7834959892 + 38654705664*m) - 1) := by
  have hB : Bottom (7834959892 + 38654705664*m) := Or.inl ((mod_fact 7834959892 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (7834959892 + 38654705664*m) ↔ P (8725184 + 43046721*m) := form_run hp 7834959892 32 14 8725184 2 38654705664 43046721 m r151.1 r151.2 (by norm_num) (by norm_num)
  have s9 : P (70514639027 + 347892350976*m) ↔ P (235579913 + 1162261467*m) := form_run hp 70514639027 32 15 235579913 4 347892350976 1162261467 m r152.1 r152.2 (by norm_num) (by norm_num)
  have q1 : P (309878740 + 1528823808*m) ↔ P (2788908659 + 13759414272*m) := by
    rw [← nine 309878740 1528823808 2788908659 13759414272 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 309878740 1528823808 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 309878740 1528823808 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (309878740 + 1528823808*m) ↔ P (8725184 + 43046721*m) := form_run hp 309878740 21 10 8725184 6 1528823808 43046721 m r153.1 r153.2 (by norm_num) (by norm_num)
  have up1 : P (2788908659 + 13759414272*m) ↔ P (2908394 + 14348907*m) := form_run hp 2788908659 21 7 2908394 8 13759414272 14348907 m r154.1 r154.2 (by norm_num) (by norm_num)
  have t1 : P (8725184 + 43046721*m) ↔ P (2908394 + 14348907*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (7834959883 + 38654705664*m) ↔ P (70514638946 + 347892350976*m) := by
    rw [← nine 7834959883 38654705664 70514638946 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 7834959883 38654705664 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 7834959883 38654705664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (7834959883 + 38654705664*m) ↔ P (2908394 + 14348907*m) := form_run hp 7834959883 32 13 2908394 2 38654705664 14348907 m r155.1 r155.2 (by norm_num) (by norm_num)
  have up2 : P (70514638946 + 347892350976*m) ↔ P (235579913 + 1162261467*m) := form_run hp 70514638946 32 15 235579913 4 347892350976 1162261467 m r156.1 r156.2 (by norm_num) (by norm_num)
  have t2 : P (2908394 + 14348907*m) ↔ P (235579913 + 1162261467*m) := lo2.symm.trans (q2.trans up2)
  rw [nine 7834959892 38654705664 70514639027 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c2304_467

/-! ### Class n = 1025 mod 2304  (B = 17196646420 + 38654705664 m), 7 helpers -/
namespace c2304_1025
theorem r157 : shortcutStep^[32] 17196646420 = 709280 ∧ oddc 32 17196646420 = 11 := by decide
theorem r158 : shortcutStep^[32] 154769817779 = 517065110 ∧ oddc 32 154769817779 = 15 := by decide
theorem r159 : shortcutStep^[21] 680140747 = 709280 ∧ oddc 21 680140747 = 7 := by decide
theorem r160 : shortcutStep^[21] 6121266722 = 57451675 ∧ oddc 21 6121266722 = 9 := by decide
theorem r161 : shortcutStep^[24] 604569556 = 172355039 ∧ oddc 24 604569556 = 14 := by decide
theorem r162 : shortcutStep^[24] 5441126003 = 57451675 ∧ oddc 24 5441126003 = 11 := by decide
theorem r163 : shortcutStep^[9] 3268362196 = 172355039 ∧ oddc 9 3268362196 = 3 := by decide
theorem r164 : shortcutStep^[9] 29415259763 = 13960758053 ∧ oddc 9 29415259763 = 5 := by decide
theorem r165 : shortcutStep^[21] 6121267282 = 13960758053 ∧ oddc 21 6121267282 = 14 := by decide
theorem r166 : shortcutStep^[21] 55091405537 = 13960758044 ∧ oddc 21 55091405537 = 12 := by decide
theorem r167 : shortcutStep^[29] 2149580827 = 13960758044 ∧ oddc 29 2149580827 = 20 := by decide
theorem r168 : shortcutStep^[29] 19346227442 = 13960758035 ∧ oddc 29 19346227442 = 18 := by decide
theorem r169 : shortcutStep^[26] 7254835291 = 13960758035 ∧ oddc 26 7254835291 = 17 := by decide
theorem r170 : shortcutStep^[26] 65293517618 = 517065119 ∧ oddc 26 65293517618 = 12 := by decide
theorem r171 : shortcutStep^[32] 17196646411 = 517065119 ∧ oddc 32 17196646411 = 17 := by decide
theorem r172 : shortcutStep^[32] 154769817698 = 517065110 ∧ oddc 32 154769817698 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (17196646420 + 38654705664*m)) :
    P (17196646420 + 38654705664*m) ↔ P (9*(17196646420 + 38654705664*m) - 1) := by
  have hB : Bottom (17196646420 + 38654705664*m) := Or.inl ((mod_fact 17196646420 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (17196646420 + 38654705664*m) ↔ P (709280 + 1594323*m) := form_run hp 17196646420 32 11 709280 2 38654705664 1594323 m r157.1 r157.2 (by norm_num) (by norm_num)
  have s9 : P (154769817779 + 347892350976*m) ↔ P (517065110 + 1162261467*m) := form_run hp 154769817779 32 15 517065110 4 347892350976 1162261467 m r158.1 r158.2 (by norm_num) (by norm_num)
  have q1 : P (680140747 + 1528823808*m) ↔ P (6121266722 + 13759414272*m) := by
    rw [← nine 680140747 1528823808 6121266722 13759414272 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 680140747 1528823808 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 680140747 1528823808 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (680140747 + 1528823808*m) ↔ P (709280 + 1594323*m) := form_run hp 680140747 21 7 709280 6 1528823808 1594323 m r159.1 r159.2 (by norm_num) (by norm_num)
  have up1 : P (6121266722 + 13759414272*m) ↔ P (57451675 + 129140163*m) := form_run hp 6121266722 21 9 57451675 8 13759414272 129140163 m r160.1 r160.2 (by norm_num) (by norm_num)
  have t1 : P (709280 + 1594323*m) ↔ P (57451675 + 129140163*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (604569556 + 1358954496*m) ↔ P (5441126003 + 12230590464*m) := by
    rw [← nine 604569556 1358954496 5441126003 12230590464 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 604569556 1358954496 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 604569556 1358954496 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (604569556 + 1358954496*m) ↔ P (172355039 + 387420489*m) := form_run hp 604569556 24 14 172355039 4 1358954496 387420489 m r161.1 r161.2 (by norm_num) (by norm_num)
  have up2 : P (5441126003 + 12230590464*m) ↔ P (57451675 + 129140163*m) := form_run hp 5441126003 24 11 57451675 6 12230590464 129140163 m r162.1 r162.2 (by norm_num) (by norm_num)
  have t2 : P (57451675 + 129140163*m) ↔ P (172355039 + 387420489*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (3268362196 + 7346640384*m) ↔ P (29415259763 + 66119763456*m) := by
    rw [← nine 3268362196 7346640384 29415259763 66119763456 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 3268362196 7346640384 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 3268362196 7346640384 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (3268362196 + 7346640384*m) ↔ P (172355039 + 387420489*m) := form_run hp 3268362196 9 3 172355039 15 7346640384 387420489 m r163.1 r163.2 (by norm_num) (by norm_num)
  have up3 : P (29415259763 + 66119763456*m) ↔ P (13960758053 + 31381059609*m) := form_run hp 29415259763 9 5 13960758053 17 66119763456 31381059609 m r164.1 r164.2 (by norm_num) (by norm_num)
  have t3 : P (172355039 + 387420489*m) ↔ P (13960758053 + 31381059609*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (6121267282 + 13759414272*m) ↔ P (55091405537 + 123834728448*m) := by
    rw [← nine 6121267282 13759414272 55091405537 123834728448 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 6121267282 13759414272 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 6121267282 13759414272 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (6121267282 + 13759414272*m) ↔ P (13960758053 + 31381059609*m) := form_run hp 6121267282 21 14 13960758053 8 13759414272 31381059609 m r165.1 r165.2 (by norm_num) (by norm_num)
  have up4 : P (55091405537 + 123834728448*m) ↔ P (13960758044 + 31381059609*m) := form_run hp 55091405537 21 12 13960758044 10 123834728448 31381059609 m r166.1 r166.2 (by norm_num) (by norm_num)
  have t4 : P (13960758053 + 31381059609*m) ↔ P (13960758044 + 31381059609*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (2149580827 + 4831838208*m) ↔ P (19346227442 + 43486543872*m) := by
    rw [← nine 2149580827 4831838208 19346227442 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2149580827 4831838208 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2149580827 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (2149580827 + 4831838208*m) ↔ P (13960758044 + 31381059609*m) := form_run hp 2149580827 29 20 13960758044 2 4831838208 31381059609 m r167.1 r167.2 (by norm_num) (by norm_num)
  have up5 : P (19346227442 + 43486543872*m) ↔ P (13960758035 + 31381059609*m) := form_run hp 19346227442 29 18 13960758035 4 43486543872 31381059609 m r168.1 r168.2 (by norm_num) (by norm_num)
  have t5 : P (13960758044 + 31381059609*m) ↔ P (13960758035 + 31381059609*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (7254835291 + 16307453952*m) ↔ P (65293517618 + 146767085568*m) := by
    rw [← nine 7254835291 16307453952 65293517618 146767085568 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 7254835291 16307453952 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 7254835291 16307453952 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (7254835291 + 16307453952*m) ↔ P (13960758035 + 31381059609*m) := form_run hp 7254835291 26 17 13960758035 5 16307453952 31381059609 m r169.1 r169.2 (by norm_num) (by norm_num)
  have up6 : P (65293517618 + 146767085568*m) ↔ P (517065119 + 1162261467*m) := form_run hp 65293517618 26 12 517065119 7 146767085568 1162261467 m r170.1 r170.2 (by norm_num) (by norm_num)
  have t6 : P (13960758035 + 31381059609*m) ↔ P (517065119 + 1162261467*m) := lo6.symm.trans (q6.trans up6)
  have q7 : P (17196646411 + 38654705664*m) ↔ P (154769817698 + 347892350976*m) := by
    rw [← nine 17196646411 38654705664 154769817698 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 17196646411 38654705664 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 17196646411 38654705664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (17196646411 + 38654705664*m) ↔ P (517065119 + 1162261467*m) := form_run hp 17196646411 32 17 517065119 2 38654705664 1162261467 m r171.1 r171.2 (by norm_num) (by norm_num)
  have up7 : P (154769817698 + 347892350976*m) ↔ P (517065110 + 1162261467*m) := form_run hp 154769817698 32 15 517065110 4 347892350976 1162261467 m r172.1 r172.2 (by norm_num) (by norm_num)
  have t7 : P (517065119 + 1162261467*m) ↔ P (517065110 + 1162261467*m) := lo7.symm.trans (q7.trans up7)
  rw [nine 17196646420 38654705664 154769817779 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (s9.symm))))))))
end c2304_1025

/-! ### Class n = 1043 mod 2304  (B = 17498636308 + 38654705664 m), 5 helpers -/
namespace c2304_1043
theorem r173 : shortcutStep^[32] 17498636308 = 2165207 ∧ oddc 32 17498636308 = 12 := by decide
theorem r174 : shortcutStep^[32] 157487726771 = 175381760 ∧ oddc 32 157487726771 = 14 := by decide
theorem r175 : shortcutStep^[26] 2460745819 = 14205922922 ∧ oddc 26 2460745819 = 18 := by decide
theorem r176 : shortcutStep^[26] 22146712370 = 2165207 ∧ oddc 26 22146712370 = 8 := by decide
theorem r177 : shortcutStep^[28] 9842983282 = 526145296 ∧ oddc 28 9842983282 = 15 := by decide
theorem r178 : shortcutStep^[28] 88586849537 = 14205922922 ∧ oddc 28 88586849537 = 16 := by decide
theorem r179 : shortcutStep^[19] 14014716436 = 526145296 ∧ oddc 19 14014716436 = 9 := by decide
theorem r180 : shortcutStep^[19] 126132447923 = 526145294 ∧ oddc 19 126132447923 = 7 := by decide
theorem r181 : shortcutStep^[17] 10511037298 = 526145294 ∧ oddc 17 10511037298 = 8 := by decide
theorem r182 : shortcutStep^[17] 94599335681 = 58460588 ∧ oddc 17 94599335681 = 4 := by decide
theorem r183 : shortcutStep^[32] 17498636299 = 58460588 ∧ oddc 32 17498636299 = 15 := by decide
theorem r184 : shortcutStep^[32] 157487726690 = 175381760 ∧ oddc 32 157487726690 = 14 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (17498636308 + 38654705664*m)) :
    P (17498636308 + 38654705664*m) ↔ P (9*(17498636308 + 38654705664*m) - 1) := by
  have hB : Bottom (17498636308 + 38654705664*m) := Or.inl ((mod_fact 17498636308 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (17498636308 + 38654705664*m) ↔ P (2165207 + 4782969*m) := form_run hp 17498636308 32 12 2165207 2 38654705664 4782969 m r173.1 r173.2 (by norm_num) (by norm_num)
  have s9 : P (157487726771 + 347892350976*m) ↔ P (175381760 + 387420489*m) := form_run hp 157487726771 32 14 175381760 4 347892350976 387420489 m r174.1 r174.2 (by norm_num) (by norm_num)
  have q1 : P (2460745819 + 5435817984*m) ↔ P (22146712370 + 48922361856*m) := by
    rw [← nine 2460745819 5435817984 22146712370 48922361856 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2460745819 5435817984 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2460745819 5435817984 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (2460745819 + 5435817984*m) ↔ P (14205922922 + 31381059609*m) := form_run hp 2460745819 26 18 14205922922 4 5435817984 31381059609 m r175.1 r175.2 (by norm_num) (by norm_num)
  have up1 : P (22146712370 + 48922361856*m) ↔ P (2165207 + 4782969*m) := form_run hp 22146712370 26 8 2165207 6 48922361856 4782969 m r176.1 r176.2 (by norm_num) (by norm_num)
  have t1 : P (2165207 + 4782969*m) ↔ P (14205922922 + 31381059609*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (9842983282 + 21743271936*m) ↔ P (88586849537 + 195689447424*m) := by
    rw [← nine 9842983282 21743271936 88586849537 195689447424 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 9842983282 21743271936 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 9842983282 21743271936 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (9842983282 + 21743271936*m) ↔ P (526145296 + 1162261467*m) := form_run hp 9842983282 28 15 526145296 4 21743271936 1162261467 m r177.1 r177.2 (by norm_num) (by norm_num)
  have up2 : P (88586849537 + 195689447424*m) ↔ P (14205922922 + 31381059609*m) := form_run hp 88586849537 28 16 14205922922 6 195689447424 31381059609 m r178.1 r178.2 (by norm_num) (by norm_num)
  have t2 : P (14205922922 + 31381059609*m) ↔ P (526145296 + 1162261467*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (14014716436 + 30958682112*m) ↔ P (126132447923 + 278628139008*m) := by
    rw [← nine 14014716436 30958682112 126132447923 278628139008 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 14014716436 30958682112 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 14014716436 30958682112 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (14014716436 + 30958682112*m) ↔ P (526145296 + 1162261467*m) := form_run hp 14014716436 19 9 526145296 10 30958682112 1162261467 m r179.1 r179.2 (by norm_num) (by norm_num)
  have up3 : P (126132447923 + 278628139008*m) ↔ P (526145294 + 1162261467*m) := form_run hp 126132447923 19 7 526145294 12 278628139008 1162261467 m r180.1 r180.2 (by norm_num) (by norm_num)
  have t3 : P (526145296 + 1162261467*m) ↔ P (526145294 + 1162261467*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (10511037298 + 23219011584*m) ↔ P (94599335681 + 208971104256*m) := by
    rw [← nine 10511037298 23219011584 94599335681 208971104256 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 10511037298 23219011584 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 10511037298 23219011584 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (10511037298 + 23219011584*m) ↔ P (526145294 + 1162261467*m) := form_run hp 10511037298 17 8 526145294 11 23219011584 1162261467 m r181.1 r181.2 (by norm_num) (by norm_num)
  have up4 : P (94599335681 + 208971104256*m) ↔ P (58460588 + 129140163*m) := form_run hp 94599335681 17 4 58460588 13 208971104256 129140163 m r182.1 r182.2 (by norm_num) (by norm_num)
  have t4 : P (526145294 + 1162261467*m) ↔ P (58460588 + 129140163*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (17498636299 + 38654705664*m) ↔ P (157487726690 + 347892350976*m) := by
    rw [← nine 17498636299 38654705664 157487726690 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 17498636299 38654705664 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 17498636299 38654705664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (17498636299 + 38654705664*m) ↔ P (58460588 + 129140163*m) := form_run hp 17498636299 32 15 58460588 2 38654705664 129140163 m r183.1 r183.2 (by norm_num) (by norm_num)
  have up5 : P (157487726690 + 347892350976*m) ↔ P (175381760 + 387420489*m) := form_run hp 157487726690 32 14 175381760 4 347892350976 387420489 m r184.1 r184.2 (by norm_num) (by norm_num)
  have t5 : P (58460588 + 129140163*m) ↔ P (175381760 + 387420489*m) := lo5.symm.trans (q5.trans up5)
  rw [nine 17498636308 38654705664 157487726771 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (s9.symm))))))
end c2304_1043

/-! ### Class n = 1601 mod 2304  (B = 26860322836 + 38654705664 m), 5 helpers -/
namespace c2304_1601
theorem r185 : shortcutStep^[32] 26860322836 = 9970748 ∧ oddc 32 26860322836 = 13 := by decide
theorem r186 : shortcutStep^[32] 241742905523 = 269210159 ∧ oddc 32 241742905523 = 14 := by decide
theorem r187 : shortcutStep^[29] 3357540820 = 1107863 ∧ oddc 29 3357540820 = 11 := by decide
theorem r188 : shortcutStep^[29] 30217867379 = 9970748 ∧ oddc 29 30217867379 = 11 := by decide
theorem r189 : shortcutStep^[23] 157384468 = 1107863 ∧ oddc 23 157384468 = 10 := by decide
theorem r190 : shortcutStep^[23] 1416460211 = 369287 ∧ oddc 23 1416460211 = 7 := by decide
theorem r191 : shortcutStep^[26] 419692555 = 369287 ∧ oddc 26 419692555 = 10 := by decide
theorem r192 : shortcutStep^[26] 3777232994 = 29912246 ∧ oddc 26 3777232994 = 12 := by decide
theorem r193 : shortcutStep^[28] 15108931828 = 29912246 ∧ oddc 28 15108931828 = 12 := by decide
theorem r194 : shortcutStep^[28] 135980386451 = 269210162 ∧ oddc 28 135980386451 = 12 := by decide
theorem r195 : shortcutStep^[32] 26860322827 = 269210162 ∧ oddc 32 26860322827 = 16 := by decide
theorem r196 : shortcutStep^[32] 241742905442 = 269210159 ∧ oddc 32 241742905442 = 14 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (26860322836 + 38654705664*m)) :
    P (26860322836 + 38654705664*m) ↔ P (9*(26860322836 + 38654705664*m) - 1) := by
  have hB : Bottom (26860322836 + 38654705664*m) := Or.inl ((mod_fact 26860322836 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (26860322836 + 38654705664*m) ↔ P (9970748 + 14348907*m) := form_run hp 26860322836 32 13 9970748 2 38654705664 14348907 m r185.1 r185.2 (by norm_num) (by norm_num)
  have s9 : P (241742905523 + 347892350976*m) ↔ P (269210159 + 387420489*m) := form_run hp 241742905523 32 14 269210159 4 347892350976 387420489 m r186.1 r186.2 (by norm_num) (by norm_num)
  have q1 : P (3357540820 + 4831838208*m) ↔ P (30217867379 + 43486543872*m) := by
    rw [← nine 3357540820 4831838208 30217867379 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 3357540820 4831838208 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 3357540820 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (3357540820 + 4831838208*m) ↔ P (1107863 + 1594323*m) := form_run hp 3357540820 29 11 1107863 2 4831838208 1594323 m r187.1 r187.2 (by norm_num) (by norm_num)
  have up1 : P (30217867379 + 43486543872*m) ↔ P (9970748 + 14348907*m) := form_run hp 30217867379 29 11 9970748 4 43486543872 14348907 m r188.1 r188.2 (by norm_num) (by norm_num)
  have t1 : P (9970748 + 14348907*m) ↔ P (1107863 + 1594323*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (157384468 + 226492416*m) ↔ P (1416460211 + 2038431744*m) := by
    rw [← nine 157384468 226492416 1416460211 2038431744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 157384468 226492416 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 157384468 226492416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (157384468 + 226492416*m) ↔ P (1107863 + 1594323*m) := form_run hp 157384468 23 10 1107863 3 226492416 1594323 m r189.1 r189.2 (by norm_num) (by norm_num)
  have up2 : P (1416460211 + 2038431744*m) ↔ P (369287 + 531441*m) := form_run hp 1416460211 23 7 369287 5 2038431744 531441 m r190.1 r190.2 (by norm_num) (by norm_num)
  have t2 : P (1107863 + 1594323*m) ↔ P (369287 + 531441*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (419692555 + 603979776*m) ↔ P (3777232994 + 5435817984*m) := by
    rw [← nine 419692555 603979776 3777232994 5435817984 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 419692555 603979776 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 419692555 603979776 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (419692555 + 603979776*m) ↔ P (369287 + 531441*m) := form_run hp 419692555 26 10 369287 2 603979776 531441 m r191.1 r191.2 (by norm_num) (by norm_num)
  have up3 : P (3777232994 + 5435817984*m) ↔ P (29912246 + 43046721*m) := form_run hp 3777232994 26 12 29912246 4 5435817984 43046721 m r192.1 r192.2 (by norm_num) (by norm_num)
  have t3 : P (369287 + 531441*m) ↔ P (29912246 + 43046721*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (15108931828 + 21743271936*m) ↔ P (135980386451 + 195689447424*m) := by
    rw [← nine 15108931828 21743271936 135980386451 195689447424 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 15108931828 21743271936 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 15108931828 21743271936 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (15108931828 + 21743271936*m) ↔ P (29912246 + 43046721*m) := form_run hp 15108931828 28 12 29912246 4 21743271936 43046721 m r193.1 r193.2 (by norm_num) (by norm_num)
  have up4 : P (135980386451 + 195689447424*m) ↔ P (269210162 + 387420489*m) := form_run hp 135980386451 28 12 269210162 6 195689447424 387420489 m r194.1 r194.2 (by norm_num) (by norm_num)
  have t4 : P (29912246 + 43046721*m) ↔ P (269210162 + 387420489*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (26860322827 + 38654705664*m) ↔ P (241742905442 + 347892350976*m) := by
    rw [← nine 26860322827 38654705664 241742905442 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 26860322827 38654705664 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 26860322827 38654705664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (26860322827 + 38654705664*m) ↔ P (269210162 + 387420489*m) := form_run hp 26860322827 32 16 269210162 2 38654705664 387420489 m r195.1 r195.2 (by norm_num) (by norm_num)
  have up5 : P (241742905442 + 347892350976*m) ↔ P (269210159 + 387420489*m) := form_run hp 241742905442 32 14 269210159 4 347892350976 387420489 m r196.1 r196.2 (by norm_num) (by norm_num)
  have t5 : P (269210162 + 387420489*m) ↔ P (269210159 + 387420489*m) := lo5.symm.trans (q5.trans up5)
  rw [nine 26860322836 38654705664 241742905523 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (s9.symm))))))
end c2304_1601

/-! ### Class n = 1619 mod 2304  (B = 27162312724 + 38654705664 m), 5 helpers -/
namespace c2304_1619
theorem r197 : shortcutStep^[32] 27162312724 = 10082848 ∧ oddc 32 27162312724 = 13 := by decide
theorem r198 : shortcutStep^[32] 244460814515 = 272236882 ∧ oddc 32 244460814515 = 14 := by decide
theorem r199 : shortcutStep^[26] 3819700315 = 66153563473 ∧ oddc 26 3819700315 = 19 := by decide
theorem r200 : shortcutStep^[26] 34377302834 = 10082848 ∧ oddc 26 34377302834 = 9 := by decide
theorem r201 : shortcutStep^[28] 15278801266 = 816710663 ∧ oddc 28 15278801266 = 15 := by decide
theorem r202 : shortcutStep^[28] 137509211393 = 66153563473 ∧ oddc 28 137509211393 = 17 := by decide
theorem r203 : shortcutStep^[20] 14502924658 = 816710663 ∧ oddc 20 14502924658 = 10 := by decide
theorem r204 : shortcutStep^[20] 130526321921 = 7350395951 ∧ oddc 20 130526321921 = 10 := by decide
theorem r205 : shortcutStep^[18] 3625731163 = 7350395951 ∧ oddc 18 3625731163 = 12 := by decide
theorem r206 : shortcutStep^[18] 32631580466 = 30248543 ∧ oddc 18 32631580466 = 5 := by decide
theorem r207 : shortcutStep^[32] 27162312715 = 30248543 ∧ oddc 32 27162312715 = 14 := by decide
theorem r208 : shortcutStep^[32] 244460814434 = 272236882 ∧ oddc 32 244460814434 = 14 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (27162312724 + 38654705664*m)) :
    P (27162312724 + 38654705664*m) ↔ P (9*(27162312724 + 38654705664*m) - 1) := by
  have hB : Bottom (27162312724 + 38654705664*m) := Or.inl ((mod_fact 27162312724 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (27162312724 + 38654705664*m) ↔ P (10082848 + 14348907*m) := form_run hp 27162312724 32 13 10082848 2 38654705664 14348907 m r197.1 r197.2 (by norm_num) (by norm_num)
  have s9 : P (244460814515 + 347892350976*m) ↔ P (272236882 + 387420489*m) := form_run hp 244460814515 32 14 272236882 4 347892350976 387420489 m r198.1 r198.2 (by norm_num) (by norm_num)
  have q1 : P (3819700315 + 5435817984*m) ↔ P (34377302834 + 48922361856*m) := by
    rw [← nine 3819700315 5435817984 34377302834 48922361856 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 3819700315 5435817984 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 3819700315 5435817984 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (3819700315 + 5435817984*m) ↔ P (66153563473 + 94143178827*m) := form_run hp 3819700315 26 19 66153563473 4 5435817984 94143178827 m r199.1 r199.2 (by norm_num) (by norm_num)
  have up1 : P (34377302834 + 48922361856*m) ↔ P (10082848 + 14348907*m) := form_run hp 34377302834 26 9 10082848 6 48922361856 14348907 m r200.1 r200.2 (by norm_num) (by norm_num)
  have t1 : P (10082848 + 14348907*m) ↔ P (66153563473 + 94143178827*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (15278801266 + 21743271936*m) ↔ P (137509211393 + 195689447424*m) := by
    rw [← nine 15278801266 21743271936 137509211393 195689447424 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 15278801266 21743271936 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 15278801266 21743271936 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (15278801266 + 21743271936*m) ↔ P (816710663 + 1162261467*m) := form_run hp 15278801266 28 15 816710663 4 21743271936 1162261467 m r201.1 r201.2 (by norm_num) (by norm_num)
  have up2 : P (137509211393 + 195689447424*m) ↔ P (66153563473 + 94143178827*m) := form_run hp 137509211393 28 17 66153563473 6 195689447424 94143178827 m r202.1 r202.2 (by norm_num) (by norm_num)
  have t2 : P (66153563473 + 94143178827*m) ↔ P (816710663 + 1162261467*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (14502924658 + 20639121408*m) ↔ P (130526321921 + 185752092672*m) := by
    rw [← nine 14502924658 20639121408 130526321921 185752092672 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 14502924658 20639121408 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 14502924658 20639121408 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (14502924658 + 20639121408*m) ↔ P (816710663 + 1162261467*m) := form_run hp 14502924658 20 10 816710663 9 20639121408 1162261467 m r203.1 r203.2 (by norm_num) (by norm_num)
  have up3 : P (130526321921 + 185752092672*m) ↔ P (7350395951 + 10460353203*m) := form_run hp 130526321921 20 10 7350395951 11 185752092672 10460353203 m r204.1 r204.2 (by norm_num) (by norm_num)
  have t3 : P (816710663 + 1162261467*m) ↔ P (7350395951 + 10460353203*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (3625731163 + 5159780352*m) ↔ P (32631580466 + 46438023168*m) := by
    rw [← nine 3625731163 5159780352 32631580466 46438023168 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 3625731163 5159780352 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 3625731163 5159780352 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (3625731163 + 5159780352*m) ↔ P (7350395951 + 10460353203*m) := form_run hp 3625731163 18 12 7350395951 9 5159780352 10460353203 m r205.1 r205.2 (by norm_num) (by norm_num)
  have up4 : P (32631580466 + 46438023168*m) ↔ P (30248543 + 43046721*m) := form_run hp 32631580466 18 5 30248543 11 46438023168 43046721 m r206.1 r206.2 (by norm_num) (by norm_num)
  have t4 : P (7350395951 + 10460353203*m) ↔ P (30248543 + 43046721*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (27162312715 + 38654705664*m) ↔ P (244460814434 + 347892350976*m) := by
    rw [← nine 27162312715 38654705664 244460814434 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 27162312715 38654705664 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 27162312715 38654705664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (27162312715 + 38654705664*m) ↔ P (30248543 + 43046721*m) := form_run hp 27162312715 32 14 30248543 2 38654705664 43046721 m r207.1 r207.2 (by norm_num) (by norm_num)
  have up5 : P (244460814434 + 347892350976*m) ↔ P (272236882 + 387420489*m) := form_run hp 244460814434 32 14 272236882 4 347892350976 387420489 m r208.1 r208.2 (by norm_num) (by norm_num)
  have t5 : P (30248543 + 43046721*m) ↔ P (272236882 + 387420489*m) := lo5.symm.trans (q5.trans up5)
  rw [nine 27162312724 38654705664 244460814515 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (s9.symm))))))
end c2304_1619

/-! ### Class n = 1907 mod 2304  (B = 31994150932 + 38654705664 m), 1 helpers -/
namespace c2304_1907
theorem r209 : shortcutStep^[32] 31994150932 = 35629384 ∧ oddc 32 31994150932 = 14 := by decide
theorem r210 : shortcutStep^[32] 287947358387 = 106888148 ∧ oddc 32 287947358387 = 13 := by decide
theorem r211 : shortcutStep^[31] 15997075570 = 35629384 ∧ oddc 31 15997075570 = 14 := by decide
theorem r212 : shortcutStep^[31] 143973680129 = 106888148 ∧ oddc 31 143973680129 = 13 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (31994150932 + 38654705664*m)) :
    P (31994150932 + 38654705664*m) ↔ P (9*(31994150932 + 38654705664*m) - 1) := by
  have hB : Bottom (31994150932 + 38654705664*m) := Or.inl ((mod_fact 31994150932 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (31994150932 + 38654705664*m) ↔ P (35629384 + 43046721*m) := form_run hp 31994150932 32 14 35629384 2 38654705664 43046721 m r209.1 r209.2 (by norm_num) (by norm_num)
  have s9 : P (287947358387 + 347892350976*m) ↔ P (106888148 + 129140163*m) := form_run hp 287947358387 32 13 106888148 4 347892350976 129140163 m r210.1 r210.2 (by norm_num) (by norm_num)
  have q1 : P (15997075570 + 19327352832*m) ↔ P (143973680129 + 173946175488*m) := by
    rw [← nine 15997075570 19327352832 143973680129 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 15997075570 19327352832 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 15997075570 19327352832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (15997075570 + 19327352832*m) ↔ P (35629384 + 43046721*m) := form_run hp 15997075570 31 14 35629384 2 19327352832 43046721 m r211.1 r211.2 (by norm_num) (by norm_num)
  have up1 : P (143973680129 + 173946175488*m) ↔ P (106888148 + 129140163*m) := form_run hp 143973680129 31 13 106888148 4 173946175488 129140163 m r212.1 r212.2 (by norm_num) (by norm_num)
  have t1 : P (35629384 + 43046721*m) ↔ P (106888148 + 129140163*m) := lo1.symm.trans (q1.trans up1)
  rw [nine 31994150932 38654705664 287947358387 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (s9.symm))
end c2304_1907

end CollatzConjecture.ThreeRow224Height22p2
