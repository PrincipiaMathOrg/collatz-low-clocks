import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 224 at the original Three wallet, exact height 20: class theorems, part 4 of 14

Generated chain certificates consumed by `ThreeRow224Height20.q224_height20`; see that file. -/

namespace CollatzConjecture.ThreeRow224Height20p4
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

/-! ### Class n = 689 mod 2304  (B = 2889875476 + 9663676416 m), 7 helpers -/
namespace c2304_689
theorem r329 : shortcutStep^[30] 2889875476 = 4290974 ∧ oddc 30 2889875476 = 13 := by decide
theorem r330 : shortcutStep^[30] 26008879283 = 4290971 ∧ oddc 30 26008879283 = 11 := by decide
theorem r331 : shortcutStep^[16] 128584027 = 4290974 ∧ oddc 16 128584027 = 7 := by decide
theorem r332 : shortcutStep^[16] 1157256242 = 347568893 ∧ oddc 16 1157256242 = 9 := by decide
theorem r333 : shortcutStep^[7] 20342395 = 38618768 ∧ oddc 7 20342395 = 5 := by decide
theorem r334 : shortcutStep^[7] 183081554 = 347568893 ∧ oddc 7 183081554 = 5 := by decide
theorem r335 : shortcutStep^[22] 304791787 = 12872924 ∧ oddc 22 304791787 = 11 := by decide
theorem r336 : shortcutStep^[22] 2743126082 = 38618768 ∧ oddc 22 2743126082 = 10 := by decide
theorem r337 : shortcutStep^[29] 1444937995 = 12872924 ∧ oddc 29 1444937995 = 14 := by decide
theorem r338 : shortcutStep^[29] 13004441954 = 115856237 ∧ oddc 29 13004441954 = 14 := by decide
theorem r339 : shortcutStep^[20] 2057343346 = 115856237 ∧ oddc 20 2057343346 = 10 := by decide
theorem r340 : shortcutStep^[20] 18516090113 = 3128118344 ∧ oddc 20 18516090113 = 11 := by decide
theorem r341 : shortcutStep^[18] 514335835 = 3128118344 ∧ oddc 18 514335835 = 13 := by decide
theorem r342 : shortcutStep^[18] 4629022514 = 12872915 ∧ oddc 18 4629022514 = 6 := by decide
theorem r343 : shortcutStep^[30] 2889875467 = 12872915 ∧ oddc 30 2889875467 = 14 := by decide
theorem r344 : shortcutStep^[30] 26008879202 = 4290971 ∧ oddc 30 26008879202 = 11 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (2889875476 + 9663676416*m)) :
    P (2889875476 + 9663676416*m) ↔ P (9*(2889875476 + 9663676416*m) - 1) := by
  have hB : Bottom (2889875476 + 9663676416*m) := Or.inl ((mod_fact 2889875476 9663676416 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (2889875476 + 9663676416*m) ↔ P (4290974 + 14348907*m) := form_run hp 2889875476 30 13 4290974 2 9663676416 14348907 m r329.1 r329.2 (by norm_num) (by norm_num)
  have s9 : P (26008879283 + 86973087744*m) ↔ P (4290971 + 14348907*m) := form_run hp 26008879283 30 11 4290971 4 86973087744 14348907 m r330.1 r330.2 (by norm_num) (by norm_num)
  have q1 : P (128584027 + 429981696*m) ↔ P (1157256242 + 3869835264*m) := by
    rw [← nine 128584027 429981696 1157256242 3869835264 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 128584027 429981696 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 128584027 429981696 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (128584027 + 429981696*m) ↔ P (4290974 + 14348907*m) := form_run hp 128584027 16 7 4290974 8 429981696 14348907 m r331.1 r331.2 (by norm_num) (by norm_num)
  have up1 : P (1157256242 + 3869835264*m) ↔ P (347568893 + 1162261467*m) := form_run hp 1157256242 16 9 347568893 10 3869835264 1162261467 m r332.1 r332.2 (by norm_num) (by norm_num)
  have t1 : P (4290974 + 14348907*m) ↔ P (347568893 + 1162261467*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (20342395 + 68024448*m) ↔ P (183081554 + 612220032*m) := by
    rw [← nine 20342395 68024448 183081554 612220032 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 20342395 68024448 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 20342395 68024448 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (20342395 + 68024448*m) ↔ P (38618768 + 129140163*m) := form_run hp 20342395 7 5 38618768 12 68024448 129140163 m r333.1 r333.2 (by norm_num) (by norm_num)
  have up2 : P (183081554 + 612220032*m) ↔ P (347568893 + 1162261467*m) := form_run hp 183081554 7 5 347568893 14 612220032 1162261467 m r334.1 r334.2 (by norm_num) (by norm_num)
  have t2 : P (347568893 + 1162261467*m) ↔ P (38618768 + 129140163*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (304791787 + 1019215872*m) ↔ P (2743126082 + 9172942848*m) := by
    rw [← nine 304791787 1019215872 2743126082 9172942848 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 304791787 1019215872 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 304791787 1019215872 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (304791787 + 1019215872*m) ↔ P (12872924 + 43046721*m) := form_run hp 304791787 22 11 12872924 5 1019215872 43046721 m r335.1 r335.2 (by norm_num) (by norm_num)
  have up3 : P (2743126082 + 9172942848*m) ↔ P (38618768 + 129140163*m) := form_run hp 2743126082 22 10 38618768 7 9172942848 129140163 m r336.1 r336.2 (by norm_num) (by norm_num)
  have t3 : P (38618768 + 129140163*m) ↔ P (12872924 + 43046721*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (1444937995 + 4831838208*m) ↔ P (13004441954 + 43486543872*m) := by
    rw [← nine 1444937995 4831838208 13004441954 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1444937995 4831838208 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1444937995 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (1444937995 + 4831838208*m) ↔ P (12872924 + 43046721*m) := form_run hp 1444937995 29 14 12872924 2 4831838208 43046721 m r337.1 r337.2 (by norm_num) (by norm_num)
  have up4 : P (13004441954 + 43486543872*m) ↔ P (115856237 + 387420489*m) := form_run hp 13004441954 29 14 115856237 4 43486543872 387420489 m r338.1 r338.2 (by norm_num) (by norm_num)
  have t4 : P (12872924 + 43046721*m) ↔ P (115856237 + 387420489*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (2057343346 + 6879707136*m) ↔ P (18516090113 + 61917364224*m) := by
    rw [← nine 2057343346 6879707136 18516090113 61917364224 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 2057343346 6879707136 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2057343346 6879707136 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (2057343346 + 6879707136*m) ↔ P (115856237 + 387420489*m) := form_run hp 2057343346 20 10 115856237 8 6879707136 387420489 m r339.1 r339.2 (by norm_num) (by norm_num)
  have up5 : P (18516090113 + 61917364224*m) ↔ P (3128118344 + 10460353203*m) := form_run hp 18516090113 20 11 3128118344 10 61917364224 10460353203 m r340.1 r340.2 (by norm_num) (by norm_num)
  have t5 : P (115856237 + 387420489*m) ↔ P (3128118344 + 10460353203*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (514335835 + 1719926784*m) ↔ P (4629022514 + 15479341056*m) := by
    rw [← nine 514335835 1719926784 4629022514 15479341056 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 514335835 1719926784 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 514335835 1719926784 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (514335835 + 1719926784*m) ↔ P (3128118344 + 10460353203*m) := form_run hp 514335835 18 13 3128118344 8 1719926784 10460353203 m r341.1 r341.2 (by norm_num) (by norm_num)
  have up6 : P (4629022514 + 15479341056*m) ↔ P (12872915 + 43046721*m) := form_run hp 4629022514 18 6 12872915 10 15479341056 43046721 m r342.1 r342.2 (by norm_num) (by norm_num)
  have t6 : P (3128118344 + 10460353203*m) ↔ P (12872915 + 43046721*m) := lo6.symm.trans (q6.trans up6)
  have q7 : P (2889875467 + 9663676416*m) ↔ P (26008879202 + 86973087744*m) := by
    rw [← nine 2889875467 9663676416 26008879202 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2889875467 9663676416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2889875467 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (2889875467 + 9663676416*m) ↔ P (12872915 + 43046721*m) := form_run hp 2889875467 30 14 12872915 2 9663676416 43046721 m r343.1 r343.2 (by norm_num) (by norm_num)
  have up7 : P (26008879202 + 86973087744*m) ↔ P (4290971 + 14348907*m) := form_run hp 26008879202 30 11 4290971 4 86973087744 14348907 m r344.1 r344.2 (by norm_num) (by norm_num)
  have t7 : P (12872915 + 43046721*m) ↔ P (4290971 + 14348907*m) := lo7.symm.trans (q7.trans up7)
  rw [nine 2889875476 9663676416 26008879283 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (s9.symm))))))))
end c2304_689

/-! ### Class n = 743 mod 2304  (B = 3116367892 + 9663676416 m), 4 helpers -/
namespace c2304_743
theorem r345 : shortcutStep^[30] 3116367892 = 13881824 ∧ oddc 30 3116367892 = 14 := by decide
theorem r346 : shortcutStep^[30] 28047311027 = 374809153 ∧ oddc 30 28047311027 = 15 := by decide
theorem r347 : shortcutStep^[23] 1972077067 = 13881824 ∧ oddc 23 1972077067 = 10 := by decide
theorem r348 : shortcutStep^[23] 17748693602 = 1542425 ∧ oddc 23 17748693602 = 6 := by decide
theorem r349 : shortcutStep^[9] 3249883 = 4627277 ∧ oddc 9 3249883 = 6 := by decide
theorem r350 : shortcutStep^[9] 29248946 = 1542425 ∧ oddc 9 29248946 = 3 := by decide
theorem r351 : shortcutStep^[11] 12999538 = 514142 ∧ oddc 11 12999538 = 4 := by decide
theorem r352 : shortcutStep^[11] 116995841 = 4627277 ∧ oddc 11 116995841 = 4 := by decide
theorem r353 : shortcutStep^[30] 3116367883 = 514142 ∧ oddc 30 3116367883 = 11 := by decide
theorem r354 : shortcutStep^[30] 28047310946 = 374809153 ∧ oddc 30 28047310946 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (3116367892 + 9663676416*m)) :
    P (3116367892 + 9663676416*m) ↔ P (9*(3116367892 + 9663676416*m) - 1) := by
  have hB : Bottom (3116367892 + 9663676416*m) := Or.inl ((mod_fact 3116367892 9663676416 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (3116367892 + 9663676416*m) ↔ P (13881824 + 43046721*m) := form_run hp 3116367892 30 14 13881824 2 9663676416 43046721 m r345.1 r345.2 (by norm_num) (by norm_num)
  have s9 : P (28047311027 + 86973087744*m) ↔ P (374809153 + 1162261467*m) := form_run hp 28047311027 30 15 374809153 4 86973087744 1162261467 m r346.1 r346.2 (by norm_num) (by norm_num)
  have q1 : P (1972077067 + 6115295232*m) ↔ P (17748693602 + 55037657088*m) := by
    rw [← nine 1972077067 6115295232 17748693602 55037657088 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1972077067 6115295232 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1972077067 6115295232 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (1972077067 + 6115295232*m) ↔ P (13881824 + 43046721*m) := form_run hp 1972077067 23 10 13881824 6 6115295232 43046721 m r347.1 r347.2 (by norm_num) (by norm_num)
  have up1 : P (17748693602 + 55037657088*m) ↔ P (1542425 + 4782969*m) := form_run hp 17748693602 23 6 1542425 8 55037657088 4782969 m r348.1 r348.2 (by norm_num) (by norm_num)
  have t1 : P (13881824 + 43046721*m) ↔ P (1542425 + 4782969*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (3249883 + 10077696*m) ↔ P (29248946 + 90699264*m) := by
    rw [← nine 3249883 10077696 29248946 90699264 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 3249883 10077696 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 3249883 10077696 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (3249883 + 10077696*m) ↔ P (4627277 + 14348907*m) := form_run hp 3249883 9 6 4627277 9 10077696 14348907 m r349.1 r349.2 (by norm_num) (by norm_num)
  have up2 : P (29248946 + 90699264*m) ↔ P (1542425 + 4782969*m) := form_run hp 29248946 9 3 1542425 11 90699264 4782969 m r350.1 r350.2 (by norm_num) (by norm_num)
  have t2 : P (1542425 + 4782969*m) ↔ P (4627277 + 14348907*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (12999538 + 40310784*m) ↔ P (116995841 + 362797056*m) := by
    rw [← nine 12999538 40310784 116995841 362797056 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 12999538 40310784 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 12999538 40310784 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (12999538 + 40310784*m) ↔ P (514142 + 1594323*m) := form_run hp 12999538 11 4 514142 9 40310784 1594323 m r351.1 r351.2 (by norm_num) (by norm_num)
  have up3 : P (116995841 + 362797056*m) ↔ P (4627277 + 14348907*m) := form_run hp 116995841 11 4 4627277 11 362797056 14348907 m r352.1 r352.2 (by norm_num) (by norm_num)
  have t3 : P (4627277 + 14348907*m) ↔ P (514142 + 1594323*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (3116367883 + 9663676416*m) ↔ P (28047310946 + 86973087744*m) := by
    rw [← nine 3116367883 9663676416 28047310946 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 3116367883 9663676416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 3116367883 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (3116367883 + 9663676416*m) ↔ P (514142 + 1594323*m) := form_run hp 3116367883 30 11 514142 2 9663676416 1594323 m r353.1 r353.2 (by norm_num) (by norm_num)
  have up4 : P (28047310946 + 86973087744*m) ↔ P (374809153 + 1162261467*m) := form_run hp 28047310946 30 15 374809153 4 86973087744 1162261467 m r354.1 r354.2 (by norm_num) (by norm_num)
  have t4 : P (514142 + 1594323*m) ↔ P (374809153 + 1162261467*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 3116367892 9663676416 28047311027 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c2304_743

/-! ### Class n = 761 mod 2304  (B = 3191865364 + 9663676416 m), 10 helpers -/
namespace c2304_761
theorem r355 : shortcutStep^[30] 3191865364 = 1579792 ∧ oddc 30 3191865364 = 12 := by decide
theorem r356 : shortcutStep^[30] 28726788275 = 42654370 ∧ oddc 30 28726788275 = 13 := by decide
theorem r357 : shortcutStep^[21] 56106964 = 1579792 ∧ oddc 21 56106964 = 10 := by decide
theorem r358 : shortcutStep^[21] 504962675 = 127963010 ∧ oddc 21 504962675 = 12 := by decide
theorem r359 : shortcutStep^[23] 24936427 = 127963010 ∧ oddc 23 24936427 = 16 := by decide
theorem r360 : shortcutStep^[23] 224427842 = 526598 ∧ oddc 23 224427842 = 9 := by decide
theorem r361 : shortcutStep^[19] 14026708 = 526598 ∧ oddc 19 14026708 = 9 := by decide
theorem r362 : shortcutStep^[19] 126240371 = 1579787 ∧ oddc 19 126240371 = 8 := by decide
theorem r363 : shortcutStep^[24] 49872754 = 19504 ∧ oddc 24 49872754 = 8 := by decide
theorem r364 : shortcutStep^[24] 448854785 = 1579787 ∧ oddc 24 448854785 = 10 := by decide
theorem r365 : shortcutStep^[21] 18702100 = 19504 ∧ oddc 21 18702100 = 7 := by decide
theorem r366 : shortcutStep^[21] 168318899 = 58511 ∧ oddc 21 168318899 = 6 := by decide
theorem r367 : shortcutStep^[8] 1664308 = 58511 ∧ oddc 8 1664308 = 2 := by decide
theorem r368 : shortcutStep^[8] 14978771 = 14218132 ∧ oddc 8 14978771 = 5 := by decide
theorem r369 : shortcutStep^[29] 1595932939 = 14218132 ∧ oddc 29 1595932939 = 14 := by decide
theorem r370 : shortcutStep^[29] 14363396450 = 127963127 ∧ oddc 29 14363396450 = 14 := by decide
theorem r371 : shortcutStep^[20] 2272334194 = 127963127 ∧ oddc 20 2272334194 = 10 := by decide
theorem r372 : shortcutStep^[20] 20451007745 = 1151668127 ∧ oddc 20 20451007745 = 10 := by decide
theorem r373 : shortcutStep^[18] 568083547 = 1151668127 ∧ oddc 18 568083547 = 12 := by decide
theorem r374 : shortcutStep^[18] 5112751922 = 4739375 ∧ oddc 18 5112751922 = 5 := by decide
theorem r375 : shortcutStep^[30] 3191865355 = 4739375 ∧ oddc 30 3191865355 = 13 := by decide
theorem r376 : shortcutStep^[30] 28726788194 = 42654370 ∧ oddc 30 28726788194 = 13 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (3191865364 + 9663676416*m)) :
    P (3191865364 + 9663676416*m) ↔ P (9*(3191865364 + 9663676416*m) - 1) := by
  have hB : Bottom (3191865364 + 9663676416*m) := Or.inl ((mod_fact 3191865364 9663676416 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (3191865364 + 9663676416*m) ↔ P (1579792 + 4782969*m) := form_run hp 3191865364 30 12 1579792 2 9663676416 4782969 m r355.1 r355.2 (by norm_num) (by norm_num)
  have s9 : P (28726788275 + 86973087744*m) ↔ P (42654370 + 129140163*m) := form_run hp 28726788275 30 13 42654370 4 86973087744 129140163 m r356.1 r356.2 (by norm_num) (by norm_num)
  have q1 : P (56106964 + 169869312*m) ↔ P (504962675 + 1528823808*m) := by
    rw [← nine 56106964 169869312 504962675 1528823808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 56106964 169869312 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 56106964 169869312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (56106964 + 169869312*m) ↔ P (1579792 + 4782969*m) := form_run hp 56106964 21 10 1579792 4 169869312 4782969 m r357.1 r357.2 (by norm_num) (by norm_num)
  have up1 : P (504962675 + 1528823808*m) ↔ P (127963010 + 387420489*m) := form_run hp 504962675 21 12 127963010 6 1528823808 387420489 m r358.1 r358.2 (by norm_num) (by norm_num)
  have t1 : P (1579792 + 4782969*m) ↔ P (127963010 + 387420489*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (24936427 + 75497472*m) ↔ P (224427842 + 679477248*m) := by
    rw [← nine 24936427 75497472 224427842 679477248 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 24936427 75497472 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 24936427 75497472 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (24936427 + 75497472*m) ↔ P (127963010 + 387420489*m) := form_run hp 24936427 23 16 127963010 2 75497472 387420489 m r359.1 r359.2 (by norm_num) (by norm_num)
  have up2 : P (224427842 + 679477248*m) ↔ P (526598 + 1594323*m) := form_run hp 224427842 23 9 526598 4 679477248 1594323 m r360.1 r360.2 (by norm_num) (by norm_num)
  have t2 : P (127963010 + 387420489*m) ↔ P (526598 + 1594323*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (14026708 + 42467328*m) ↔ P (126240371 + 382205952*m) := by
    rw [← nine 14026708 42467328 126240371 382205952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 14026708 42467328 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 14026708 42467328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (14026708 + 42467328*m) ↔ P (526598 + 1594323*m) := form_run hp 14026708 19 9 526598 4 42467328 1594323 m r361.1 r361.2 (by norm_num) (by norm_num)
  have up3 : P (126240371 + 382205952*m) ↔ P (1579787 + 4782969*m) := form_run hp 126240371 19 8 1579787 6 382205952 4782969 m r362.1 r362.2 (by norm_num) (by norm_num)
  have t3 : P (526598 + 1594323*m) ↔ P (1579787 + 4782969*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (49872754 + 150994944*m) ↔ P (448854785 + 1358954496*m) := by
    rw [← nine 49872754 150994944 448854785 1358954496 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 49872754 150994944 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 49872754 150994944 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (49872754 + 150994944*m) ↔ P (19504 + 59049*m) := form_run hp 49872754 24 8 19504 2 150994944 59049 m r363.1 r363.2 (by norm_num) (by norm_num)
  have up4 : P (448854785 + 1358954496*m) ↔ P (1579787 + 4782969*m) := form_run hp 448854785 24 10 1579787 4 1358954496 4782969 m r364.1 r364.2 (by norm_num) (by norm_num)
  have t4 : P (1579787 + 4782969*m) ↔ P (19504 + 59049*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (18702100 + 56623104*m) ↔ P (168318899 + 509607936*m) := by
    rw [← nine 18702100 56623104 168318899 509607936 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 18702100 56623104 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 18702100 56623104 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (18702100 + 56623104*m) ↔ P (19504 + 59049*m) := form_run hp 18702100 21 7 19504 3 56623104 59049 m r365.1 r365.2 (by norm_num) (by norm_num)
  have up5 : P (168318899 + 509607936*m) ↔ P (58511 + 177147*m) := form_run hp 168318899 21 6 58511 5 509607936 177147 m r366.1 r366.2 (by norm_num) (by norm_num)
  have t5 : P (19504 + 59049*m) ↔ P (58511 + 177147*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (1664308 + 5038848*m) ↔ P (14978771 + 45349632*m) := by
    rw [← nine 1664308 5038848 14978771 45349632 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1664308 5038848 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1664308 5038848 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (1664308 + 5038848*m) ↔ P (58511 + 177147*m) := form_run hp 1664308 8 2 58511 9 5038848 177147 m r367.1 r367.2 (by norm_num) (by norm_num)
  have up6 : P (14978771 + 45349632*m) ↔ P (14218132 + 43046721*m) := form_run hp 14978771 8 5 14218132 11 45349632 43046721 m r368.1 r368.2 (by norm_num) (by norm_num)
  have t6 : P (58511 + 177147*m) ↔ P (14218132 + 43046721*m) := lo6.symm.trans (q6.trans up6)
  have q7 : P (1595932939 + 4831838208*m) ↔ P (14363396450 + 43486543872*m) := by
    rw [← nine 1595932939 4831838208 14363396450 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1595932939 4831838208 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1595932939 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (1595932939 + 4831838208*m) ↔ P (14218132 + 43046721*m) := form_run hp 1595932939 29 14 14218132 2 4831838208 43046721 m r369.1 r369.2 (by norm_num) (by norm_num)
  have up7 : P (14363396450 + 43486543872*m) ↔ P (127963127 + 387420489*m) := form_run hp 14363396450 29 14 127963127 4 43486543872 387420489 m r370.1 r370.2 (by norm_num) (by norm_num)
  have t7 : P (14218132 + 43046721*m) ↔ P (127963127 + 387420489*m) := lo7.symm.trans (q7.trans up7)
  have q8 : P (2272334194 + 6879707136*m) ↔ P (20451007745 + 61917364224*m) := by
    rw [← nine 2272334194 6879707136 20451007745 61917364224 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 2272334194 6879707136 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2272334194 6879707136 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo8 : P (2272334194 + 6879707136*m) ↔ P (127963127 + 387420489*m) := form_run hp 2272334194 20 10 127963127 8 6879707136 387420489 m r371.1 r371.2 (by norm_num) (by norm_num)
  have up8 : P (20451007745 + 61917364224*m) ↔ P (1151668127 + 3486784401*m) := form_run hp 20451007745 20 10 1151668127 10 61917364224 3486784401 m r372.1 r372.2 (by norm_num) (by norm_num)
  have t8 : P (127963127 + 387420489*m) ↔ P (1151668127 + 3486784401*m) := lo8.symm.trans (q8.trans up8)
  have q9 : P (568083547 + 1719926784*m) ↔ P (5112751922 + 15479341056*m) := by
    rw [← nine 568083547 1719926784 5112751922 15479341056 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 568083547 1719926784 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 568083547 1719926784 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo9 : P (568083547 + 1719926784*m) ↔ P (1151668127 + 3486784401*m) := form_run hp 568083547 18 12 1151668127 8 1719926784 3486784401 m r373.1 r373.2 (by norm_num) (by norm_num)
  have up9 : P (5112751922 + 15479341056*m) ↔ P (4739375 + 14348907*m) := form_run hp 5112751922 18 5 4739375 10 15479341056 14348907 m r374.1 r374.2 (by norm_num) (by norm_num)
  have t9 : P (1151668127 + 3486784401*m) ↔ P (4739375 + 14348907*m) := lo9.symm.trans (q9.trans up9)
  have q10 : P (3191865355 + 9663676416*m) ↔ P (28726788194 + 86973087744*m) := by
    rw [← nine 3191865355 9663676416 28726788194 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 3191865355 9663676416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 3191865355 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo10 : P (3191865355 + 9663676416*m) ↔ P (4739375 + 14348907*m) := form_run hp 3191865355 30 13 4739375 2 9663676416 14348907 m r375.1 r375.2 (by norm_num) (by norm_num)
  have up10 : P (28726788194 + 86973087744*m) ↔ P (42654370 + 129140163*m) := form_run hp 28726788194 30 13 42654370 4 86973087744 129140163 m r376.1 r376.2 (by norm_num) (by norm_num)
  have t10 : P (4739375 + 14348907*m) ↔ P (42654370 + 129140163*m) := lo10.symm.trans (q10.trans up10)
  rw [nine 3191865364 9663676416 28726788275 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (t8.trans (t9.trans (t10.trans (s9.symm)))))))))))
end c2304_761

/-! ### Class n = 1067 mod 2304  (B = 4475322388 + 9663676416 m), 9 helpers -/
namespace c2304_1067
theorem r377 : shortcutStep^[30] 4475322388 = 2215030 ∧ oddc 30 4475322388 = 12 := by decide
theorem r378 : shortcutStep^[30] 40277901491 = 6645089 ∧ oddc 30 40277901491 = 11 := by decide
theorem r379 : shortcutStep^[18] 2389534228 = 2215030 ∧ oddc 18 2389534228 = 5 := by decide
theorem r380 : shortcutStep^[18] 21505808051 = 538252285 ∧ oddc 18 21505808051 = 8 := by decide
theorem r381 : shortcutStep^[20] 1062015211 = 538252285 ∧ oddc 20 1062015211 = 12 := by decide
theorem r382 : shortcutStep^[20] 9558136898 = 179417429 ∧ oddc 20 9558136898 = 9 := by decide
theorem r383 : shortcutStep^[17] 1194767092 = 179417429 ∧ oddc 17 1194767092 = 9 := by decide
theorem r384 : shortcutStep^[17] 10752903827 = 538252274 ∧ oddc 17 10752903827 = 8 := by decide
theorem r385 : shortcutStep^[27] 1678246228 = 6645098 ∧ oddc 27 1678246228 = 12 := by decide
theorem r386 : shortcutStep^[27] 15104216051 = 538252274 ∧ oddc 27 15104216051 = 14 := by decide
theorem r387 : shortcutStep^[29] 2237661748 = 6645098 ∧ oddc 29 2237661748 = 13 := by decide
theorem r388 : shortcutStep^[29] 20138955731 = 59805812 ∧ oddc 29 20138955731 = 13 := by decide
theorem r389 : shortcutStep^[23] 944013547 = 59805812 ∧ oddc 23 944013547 = 12 := by decide
theorem r390 : shortcutStep^[23] 8496121922 = 59805811 ∧ oddc 23 8496121922 = 10 := by decide
theorem r391 : shortcutStep^[29] 2237661739 = 738344 ∧ oddc 29 2237661739 = 11 := by decide
theorem r392 : shortcutStep^[29] 20138955650 = 59805811 ∧ oddc 29 20138955650 = 13 := by decide
theorem r393 : shortcutStep^[22] 157335499 = 738344 ∧ oddc 22 157335499 = 9 := by decide
theorem r394 : shortcutStep^[22] 1416019490 = 59805778 ∧ oddc 22 1416019490 = 11 := by decide
theorem r395 : shortcutStep^[23] 34963444 = 6645089 ∧ oddc 23 34963444 = 13 := by decide
theorem r396 : shortcutStep^[23] 314670995 = 59805778 ∧ oddc 23 314670995 = 13 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (4475322388 + 9663676416*m)) :
    P (4475322388 + 9663676416*m) ↔ P (9*(4475322388 + 9663676416*m) - 1) := by
  have hB : Bottom (4475322388 + 9663676416*m) := Or.inl ((mod_fact 4475322388 9663676416 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (4475322388 + 9663676416*m) ↔ P (2215030 + 4782969*m) := form_run hp 4475322388 30 12 2215030 2 9663676416 4782969 m r377.1 r377.2 (by norm_num) (by norm_num)
  have s9 : P (40277901491 + 86973087744*m) ↔ P (6645089 + 14348907*m) := form_run hp 40277901491 30 11 6645089 4 86973087744 14348907 m r378.1 r378.2 (by norm_num) (by norm_num)
  have q1 : P (2389534228 + 5159780352*m) ↔ P (21505808051 + 46438023168*m) := by
    rw [← nine 2389534228 5159780352 21505808051 46438023168 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 2389534228 5159780352 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 2389534228 5159780352 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (2389534228 + 5159780352*m) ↔ P (2215030 + 4782969*m) := form_run hp 2389534228 18 5 2215030 9 5159780352 4782969 m r379.1 r379.2 (by norm_num) (by norm_num)
  have up1 : P (21505808051 + 46438023168*m) ↔ P (538252285 + 1162261467*m) := form_run hp 21505808051 18 8 538252285 11 46438023168 1162261467 m r380.1 r380.2 (by norm_num) (by norm_num)
  have t1 : P (2215030 + 4782969*m) ↔ P (538252285 + 1162261467*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (1062015211 + 2293235712*m) ↔ P (9558136898 + 20639121408*m) := by
    rw [← nine 1062015211 2293235712 9558136898 20639121408 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1062015211 2293235712 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1062015211 2293235712 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (1062015211 + 2293235712*m) ↔ P (538252285 + 1162261467*m) := form_run hp 1062015211 20 12 538252285 7 2293235712 1162261467 m r381.1 r381.2 (by norm_num) (by norm_num)
  have up2 : P (9558136898 + 20639121408*m) ↔ P (179417429 + 387420489*m) := form_run hp 9558136898 20 9 179417429 9 20639121408 387420489 m r382.1 r382.2 (by norm_num) (by norm_num)
  have t2 : P (538252285 + 1162261467*m) ↔ P (179417429 + 387420489*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (1194767092 + 2579890176*m) ↔ P (10752903827 + 23219011584*m) := by
    rw [← nine 1194767092 2579890176 10752903827 23219011584 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1194767092 2579890176 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1194767092 2579890176 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (1194767092 + 2579890176*m) ↔ P (179417429 + 387420489*m) := form_run hp 1194767092 17 9 179417429 9 2579890176 387420489 m r383.1 r383.2 (by norm_num) (by norm_num)
  have up3 : P (10752903827 + 23219011584*m) ↔ P (538252274 + 1162261467*m) := form_run hp 10752903827 17 8 538252274 11 23219011584 1162261467 m r384.1 r384.2 (by norm_num) (by norm_num)
  have t3 : P (179417429 + 387420489*m) ↔ P (538252274 + 1162261467*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (1678246228 + 3623878656*m) ↔ P (15104216051 + 32614907904*m) := by
    rw [← nine 1678246228 3623878656 15104216051 32614907904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1678246228 3623878656 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1678246228 3623878656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (1678246228 + 3623878656*m) ↔ P (6645098 + 14348907*m) := form_run hp 1678246228 27 12 6645098 3 3623878656 14348907 m r385.1 r385.2 (by norm_num) (by norm_num)
  have up4 : P (15104216051 + 32614907904*m) ↔ P (538252274 + 1162261467*m) := form_run hp 15104216051 27 14 538252274 5 32614907904 1162261467 m r386.1 r386.2 (by norm_num) (by norm_num)
  have t4 : P (538252274 + 1162261467*m) ↔ P (6645098 + 14348907*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (2237661748 + 4831838208*m) ↔ P (20138955731 + 43486543872*m) := by
    rw [← nine 2237661748 4831838208 20138955731 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 2237661748 4831838208 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 2237661748 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (2237661748 + 4831838208*m) ↔ P (6645098 + 14348907*m) := form_run hp 2237661748 29 13 6645098 2 4831838208 14348907 m r387.1 r387.2 (by norm_num) (by norm_num)
  have up5 : P (20138955731 + 43486543872*m) ↔ P (59805812 + 129140163*m) := form_run hp 20138955731 29 13 59805812 4 43486543872 129140163 m r388.1 r388.2 (by norm_num) (by norm_num)
  have t5 : P (6645098 + 14348907*m) ↔ P (59805812 + 129140163*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (944013547 + 2038431744*m) ↔ P (8496121922 + 18345885696*m) := by
    rw [← nine 944013547 2038431744 8496121922 18345885696 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 944013547 2038431744 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 944013547 2038431744 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (944013547 + 2038431744*m) ↔ P (59805812 + 129140163*m) := form_run hp 944013547 23 12 59805812 5 2038431744 129140163 m r389.1 r389.2 (by norm_num) (by norm_num)
  have up6 : P (8496121922 + 18345885696*m) ↔ P (59805811 + 129140163*m) := form_run hp 8496121922 23 10 59805811 7 18345885696 129140163 m r390.1 r390.2 (by norm_num) (by norm_num)
  have t6 : P (59805812 + 129140163*m) ↔ P (59805811 + 129140163*m) := lo6.symm.trans (q6.trans up6)
  have q7 : P (2237661739 + 4831838208*m) ↔ P (20138955650 + 43486543872*m) := by
    rw [← nine 2237661739 4831838208 20138955650 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2237661739 4831838208 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2237661739 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (2237661739 + 4831838208*m) ↔ P (738344 + 1594323*m) := form_run hp 2237661739 29 11 738344 2 4831838208 1594323 m r391.1 r391.2 (by norm_num) (by norm_num)
  have up7 : P (20138955650 + 43486543872*m) ↔ P (59805811 + 129140163*m) := form_run hp 20138955650 29 13 59805811 4 43486543872 129140163 m r392.1 r392.2 (by norm_num) (by norm_num)
  have t7 : P (59805811 + 129140163*m) ↔ P (738344 + 1594323*m) := up7.symm.trans (q7.symm.trans lo7)
  have q8 : P (157335499 + 339738624*m) ↔ P (1416019490 + 3057647616*m) := by
    rw [← nine 157335499 339738624 1416019490 3057647616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 157335499 339738624 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 157335499 339738624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo8 : P (157335499 + 339738624*m) ↔ P (738344 + 1594323*m) := form_run hp 157335499 22 9 738344 4 339738624 1594323 m r393.1 r393.2 (by norm_num) (by norm_num)
  have up8 : P (1416019490 + 3057647616*m) ↔ P (59805778 + 129140163*m) := form_run hp 1416019490 22 11 59805778 6 3057647616 129140163 m r394.1 r394.2 (by norm_num) (by norm_num)
  have t8 : P (738344 + 1594323*m) ↔ P (59805778 + 129140163*m) := lo8.symm.trans (q8.trans up8)
  have q9 : P (34963444 + 75497472*m) ↔ P (314670995 + 679477248*m) := by
    rw [← nine 34963444 75497472 314670995 679477248 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 34963444 75497472 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 34963444 75497472 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo9 : P (34963444 + 75497472*m) ↔ P (6645089 + 14348907*m) := form_run hp 34963444 23 13 6645089 2 75497472 14348907 m r395.1 r395.2 (by norm_num) (by norm_num)
  have up9 : P (314670995 + 679477248*m) ↔ P (59805778 + 129140163*m) := form_run hp 314670995 23 13 59805778 4 679477248 129140163 m r396.1 r396.2 (by norm_num) (by norm_num)
  have t9 : P (59805778 + 129140163*m) ↔ P (6645089 + 14348907*m) := up9.symm.trans (q9.symm.trans lo9)
  rw [nine 4475322388 9663676416 40277901491 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (t8.trans (t9.trans (s9.symm))))))))))
end c2304_1067

/-! ### Class n = 1481 mod 2304  (B = 6211764244 + 9663676416 m), 7 helpers -/
namespace c2304_1481
theorem r397 : shortcutStep^[30] 6211764244 = 9223409 ∧ oddc 30 6211764244 = 13 := by decide
theorem r398 : shortcutStep^[30] 55905878195 = 9223408 ∧ oddc 30 55905878195 = 11 := by decide
theorem r399 : shortcutStep^[25] 5241176308 = 9223409 ∧ oddc 25 5241176308 = 10 := by decide
theorem r400 : shortcutStep^[25] 47170586771 = 747096056 ∧ oddc 25 47170586771 = 12 := by decide
theorem r401 : shortcutStep^[14] 1865633554 = 747096056 ∧ oddc 14 1865633554 = 8 := by decide
theorem r402 : shortcutStep^[14] 16790701985 = 249032018 ∧ oddc 14 16790701985 = 5 := by decide
theorem r403 : shortcutStep^[22] 5896323307 = 249032018 ∧ oddc 22 5896323307 = 11 := by decide
theorem r404 : shortcutStep^[22] 53066909762 = 249032017 ∧ oddc 22 53066909762 = 9 := by decide
theorem r405 : shortcutStep^[7] 393532075 = 249032017 ∧ oddc 7 393532075 = 4 := by decide
theorem r406 : shortcutStep^[7] 3541788674 = 747096049 ∧ oddc 7 3541788674 = 3 := by decide
theorem r407 : shortcutStep^[16] 2487511387 = 747096050 ∧ oddc 16 2487511387 = 9 := by decide
theorem r408 : shortcutStep^[16] 22387602482 = 747096049 ∧ oddc 16 22387602482 = 7 := by decide
theorem r409 : shortcutStep^[27] 776470555 = 747096050 ∧ oddc 27 776470555 = 17 := by decide
theorem r410 : shortcutStep^[27] 6988234994 = 20171593295 ∧ oddc 27 6988234994 = 18 := by decide
theorem r411 : shortcutStep^[24] 2620588123 = 20171593295 ∧ oddc 24 2620588123 = 17 := by decide
theorem r412 : shortcutStep^[24] 23585293106 = 9223408 ∧ oddc 24 23585293106 = 8 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (6211764244 + 9663676416*m)) :
    P (6211764244 + 9663676416*m) ↔ P (9*(6211764244 + 9663676416*m) - 1) := by
  have hB : Bottom (6211764244 + 9663676416*m) := Or.inl ((mod_fact 6211764244 9663676416 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (6211764244 + 9663676416*m) ↔ P (9223409 + 14348907*m) := form_run hp 6211764244 30 13 9223409 2 9663676416 14348907 m r397.1 r397.2 (by norm_num) (by norm_num)
  have s9 : P (55905878195 + 86973087744*m) ↔ P (9223408 + 14348907*m) := form_run hp 55905878195 30 11 9223408 4 86973087744 14348907 m r398.1 r398.2 (by norm_num) (by norm_num)
  have q1 : P (5241176308 + 8153726976*m) ↔ P (47170586771 + 73383542784*m) := by
    rw [← nine 5241176308 8153726976 47170586771 73383542784 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 5241176308 8153726976 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 5241176308 8153726976 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (5241176308 + 8153726976*m) ↔ P (9223409 + 14348907*m) := form_run hp 5241176308 25 10 9223409 5 8153726976 14348907 m r399.1 r399.2 (by norm_num) (by norm_num)
  have up1 : P (47170586771 + 73383542784*m) ↔ P (747096056 + 1162261467*m) := form_run hp 47170586771 25 12 747096056 7 73383542784 1162261467 m r400.1 r400.2 (by norm_num) (by norm_num)
  have t1 : P (9223409 + 14348907*m) ↔ P (747096056 + 1162261467*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (1865633554 + 2902376448*m) ↔ P (16790701985 + 26121388032*m) := by
    rw [← nine 1865633554 2902376448 16790701985 26121388032 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 1865633554 2902376448 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1865633554 2902376448 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (1865633554 + 2902376448*m) ↔ P (747096056 + 1162261467*m) := form_run hp 1865633554 14 8 747096056 11 2902376448 1162261467 m r401.1 r401.2 (by norm_num) (by norm_num)
  have up2 : P (16790701985 + 26121388032*m) ↔ P (249032018 + 387420489*m) := form_run hp 16790701985 14 5 249032018 13 26121388032 387420489 m r402.1 r402.2 (by norm_num) (by norm_num)
  have t2 : P (747096056 + 1162261467*m) ↔ P (249032018 + 387420489*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (5896323307 + 9172942848*m) ↔ P (53066909762 + 82556485632*m) := by
    rw [← nine 5896323307 9172942848 53066909762 82556485632 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 5896323307 9172942848 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 5896323307 9172942848 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (5896323307 + 9172942848*m) ↔ P (249032018 + 387420489*m) := form_run hp 5896323307 22 11 249032018 7 9172942848 387420489 m r403.1 r403.2 (by norm_num) (by norm_num)
  have up3 : P (53066909762 + 82556485632*m) ↔ P (249032017 + 387420489*m) := form_run hp 53066909762 22 9 249032017 9 82556485632 387420489 m r404.1 r404.2 (by norm_num) (by norm_num)
  have t3 : P (249032018 + 387420489*m) ↔ P (249032017 + 387420489*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (393532075 + 612220032*m) ↔ P (3541788674 + 5509980288*m) := by
    rw [← nine 393532075 612220032 3541788674 5509980288 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 393532075 612220032 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 393532075 612220032 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (393532075 + 612220032*m) ↔ P (249032017 + 387420489*m) := form_run hp 393532075 7 4 249032017 14 612220032 387420489 m r405.1 r405.2 (by norm_num) (by norm_num)
  have up4 : P (3541788674 + 5509980288*m) ↔ P (747096049 + 1162261467*m) := form_run hp 3541788674 7 3 747096049 16 5509980288 1162261467 m r406.1 r406.2 (by norm_num) (by norm_num)
  have t4 : P (249032017 + 387420489*m) ↔ P (747096049 + 1162261467*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (2487511387 + 3869835264*m) ↔ P (22387602482 + 34828517376*m) := by
    rw [← nine 2487511387 3869835264 22387602482 34828517376 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2487511387 3869835264 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2487511387 3869835264 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (2487511387 + 3869835264*m) ↔ P (747096050 + 1162261467*m) := form_run hp 2487511387 16 9 747096050 10 3869835264 1162261467 m r407.1 r407.2 (by norm_num) (by norm_num)
  have up5 : P (22387602482 + 34828517376*m) ↔ P (747096049 + 1162261467*m) := form_run hp 22387602482 16 7 747096049 12 34828517376 1162261467 m r408.1 r408.2 (by norm_num) (by norm_num)
  have t5 : P (747096049 + 1162261467*m) ↔ P (747096050 + 1162261467*m) := up5.symm.trans (q5.symm.trans lo5)
  have q6 : P (776470555 + 1207959552*m) ↔ P (6988234994 + 10871635968*m) := by
    rw [← nine 776470555 1207959552 6988234994 10871635968 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 776470555 1207959552 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 776470555 1207959552 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (776470555 + 1207959552*m) ↔ P (747096050 + 1162261467*m) := form_run hp 776470555 27 17 747096050 2 1207959552 1162261467 m r409.1 r409.2 (by norm_num) (by norm_num)
  have up6 : P (6988234994 + 10871635968*m) ↔ P (20171593295 + 31381059609*m) := form_run hp 6988234994 27 18 20171593295 4 10871635968 31381059609 m r410.1 r410.2 (by norm_num) (by norm_num)
  have t6 : P (747096050 + 1162261467*m) ↔ P (20171593295 + 31381059609*m) := lo6.symm.trans (q6.trans up6)
  have q7 : P (2620588123 + 4076863488*m) ↔ P (23585293106 + 36691771392*m) := by
    rw [← nine 2620588123 4076863488 23585293106 36691771392 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2620588123 4076863488 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2620588123 4076863488 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (2620588123 + 4076863488*m) ↔ P (20171593295 + 31381059609*m) := form_run hp 2620588123 24 17 20171593295 5 4076863488 31381059609 m r411.1 r411.2 (by norm_num) (by norm_num)
  have up7 : P (23585293106 + 36691771392*m) ↔ P (9223408 + 14348907*m) := form_run hp 23585293106 24 8 9223408 7 36691771392 14348907 m r412.1 r412.2 (by norm_num) (by norm_num)
  have t7 : P (20171593295 + 31381059609*m) ↔ P (9223408 + 14348907*m) := lo7.symm.trans (q7.trans up7)
  rw [nine 6211764244 9663676416 55905878195 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (s9.symm))))))))
end c2304_1481

/-! ### Class n = 1553 mod 2304  (B = 6513754132 + 9663676416 m), 6 helpers -/
namespace c2304_1553
theorem r413 : shortcutStep^[30] 6513754132 = 1074646 ∧ oddc 30 6513754132 = 11 := by decide
theorem r414 : shortcutStep^[30] 58623787187 = 87046301 ∧ oddc 30 58623787187 = 13 := by decide
theorem r415 : shortcutStep^[8] 10189234 = 1074646 ∧ oddc 8 10189234 = 3 := by decide
theorem r416 : shortcutStep^[8] 91703105 = 9671812 ∧ oddc 8 91703105 = 3 := by decide
theorem r417 : shortcutStep^[29] 3256877332 = 1074647 ∧ oddc 29 3256877332 = 11 := by decide
theorem r418 : shortcutStep^[29] 29311895987 = 9671812 ∧ oddc 29 29311895987 = 11 := by decide
theorem r419 : shortcutStep^[21] 114499531 = 1074647 ∧ oddc 21 114499531 = 9 := by decide
theorem r420 : shortcutStep^[21] 1030495778 = 3223936 ∧ oddc 21 1030495778 = 8 := by decide
theorem r421 : shortcutStep^[24] 305332084 = 29015425 ∧ oddc 24 305332084 = 13 := by decide
theorem r422 : shortcutStep^[24] 2747988755 = 3223936 ∧ oddc 24 2747988755 = 9 := by decide
theorem r423 : shortcutStep^[25] 610664212 = 29015435 ∧ oddc 25 610664212 = 13 := by decide
theorem r424 : shortcutStep^[25] 5495977907 = 29015425 ∧ oddc 25 5495977907 = 11 := by decide
theorem r425 : shortcutStep^[30] 6513754123 = 29015435 ∧ oddc 30 6513754123 = 14 := by decide
theorem r426 : shortcutStep^[30] 58623787106 = 87046301 ∧ oddc 30 58623787106 = 13 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (6513754132 + 9663676416*m)) :
    P (6513754132 + 9663676416*m) ↔ P (9*(6513754132 + 9663676416*m) - 1) := by
  have hB : Bottom (6513754132 + 9663676416*m) := Or.inl ((mod_fact 6513754132 9663676416 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (6513754132 + 9663676416*m) ↔ P (1074646 + 1594323*m) := form_run hp 6513754132 30 11 1074646 2 9663676416 1594323 m r413.1 r413.2 (by norm_num) (by norm_num)
  have s9 : P (58623787187 + 86973087744*m) ↔ P (87046301 + 129140163*m) := form_run hp 58623787187 30 13 87046301 4 86973087744 129140163 m r414.1 r414.2 (by norm_num) (by norm_num)
  have q1 : P (10189234 + 15116544*m) ↔ P (91703105 + 136048896*m) := by
    rw [← nine 10189234 15116544 91703105 136048896 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 10189234 15116544 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 10189234 15116544 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (10189234 + 15116544*m) ↔ P (1074646 + 1594323*m) := form_run hp 10189234 8 3 1074646 10 15116544 1594323 m r415.1 r415.2 (by norm_num) (by norm_num)
  have up1 : P (91703105 + 136048896*m) ↔ P (9671812 + 14348907*m) := form_run hp 91703105 8 3 9671812 12 136048896 14348907 m r416.1 r416.2 (by norm_num) (by norm_num)
  have t1 : P (1074646 + 1594323*m) ↔ P (9671812 + 14348907*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (3256877332 + 4831838208*m) ↔ P (29311895987 + 43486543872*m) := by
    rw [← nine 3256877332 4831838208 29311895987 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 3256877332 4831838208 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 3256877332 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (3256877332 + 4831838208*m) ↔ P (1074647 + 1594323*m) := form_run hp 3256877332 29 11 1074647 2 4831838208 1594323 m r417.1 r417.2 (by norm_num) (by norm_num)
  have up2 : P (29311895987 + 43486543872*m) ↔ P (9671812 + 14348907*m) := form_run hp 29311895987 29 11 9671812 4 43486543872 14348907 m r418.1 r418.2 (by norm_num) (by norm_num)
  have t2 : P (9671812 + 14348907*m) ↔ P (1074647 + 1594323*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (114499531 + 169869312*m) ↔ P (1030495778 + 1528823808*m) := by
    rw [← nine 114499531 169869312 1030495778 1528823808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 114499531 169869312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 114499531 169869312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (114499531 + 169869312*m) ↔ P (1074647 + 1594323*m) := form_run hp 114499531 21 9 1074647 4 169869312 1594323 m r419.1 r419.2 (by norm_num) (by norm_num)
  have up3 : P (1030495778 + 1528823808*m) ↔ P (3223936 + 4782969*m) := form_run hp 1030495778 21 8 3223936 6 1528823808 4782969 m r420.1 r420.2 (by norm_num) (by norm_num)
  have t3 : P (1074647 + 1594323*m) ↔ P (3223936 + 4782969*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (305332084 + 452984832*m) ↔ P (2747988755 + 4076863488*m) := by
    rw [← nine 305332084 452984832 2747988755 4076863488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 305332084 452984832 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 305332084 452984832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (305332084 + 452984832*m) ↔ P (29015425 + 43046721*m) := form_run hp 305332084 24 13 29015425 3 452984832 43046721 m r421.1 r421.2 (by norm_num) (by norm_num)
  have up4 : P (2747988755 + 4076863488*m) ↔ P (3223936 + 4782969*m) := form_run hp 2747988755 24 9 3223936 5 4076863488 4782969 m r422.1 r422.2 (by norm_num) (by norm_num)
  have t4 : P (3223936 + 4782969*m) ↔ P (29015425 + 43046721*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (610664212 + 905969664*m) ↔ P (5495977907 + 8153726976*m) := by
    rw [← nine 610664212 905969664 5495977907 8153726976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 610664212 905969664 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 610664212 905969664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (610664212 + 905969664*m) ↔ P (29015435 + 43046721*m) := form_run hp 610664212 25 13 29015435 3 905969664 43046721 m r423.1 r423.2 (by norm_num) (by norm_num)
  have up5 : P (5495977907 + 8153726976*m) ↔ P (29015425 + 43046721*m) := form_run hp 5495977907 25 11 29015425 5 8153726976 43046721 m r424.1 r424.2 (by norm_num) (by norm_num)
  have t5 : P (29015425 + 43046721*m) ↔ P (29015435 + 43046721*m) := up5.symm.trans (q5.symm.trans lo5)
  have q6 : P (6513754123 + 9663676416*m) ↔ P (58623787106 + 86973087744*m) := by
    rw [← nine 6513754123 9663676416 58623787106 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 6513754123 9663676416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 6513754123 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (6513754123 + 9663676416*m) ↔ P (29015435 + 43046721*m) := form_run hp 6513754123 30 14 29015435 2 9663676416 43046721 m r425.1 r425.2 (by norm_num) (by norm_num)
  have up6 : P (58623787106 + 86973087744*m) ↔ P (87046301 + 129140163*m) := form_run hp 58623787106 30 13 87046301 4 86973087744 129140163 m r426.1 r426.2 (by norm_num) (by norm_num)
  have t6 : P (29015435 + 43046721*m) ↔ P (87046301 + 129140163*m) := lo6.symm.trans (q6.trans up6)
  rw [nine 6513754132 9663676416 58623787187 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (s9.symm)))))))
end c2304_1553

/-! ### Class n = 1625 mod 2304  (B = 6815744020 + 9663676416 m), 1 helpers -/
namespace c2304_1625
theorem r427 : shortcutStep^[30] 6815744020 = 10120216 ∧ oddc 30 6815744020 = 13 := by decide
theorem r428 : shortcutStep^[30] 61341696179 = 30360644 ∧ oddc 30 61341696179 = 12 := by decide
theorem r429 : shortcutStep^[28] 5111808139 = 30360644 ∧ oddc 28 5111808139 = 13 := by decide
theorem r430 : shortcutStep^[28] 46006273250 = 10120216 ∧ oddc 28 46006273250 = 10 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (6815744020 + 9663676416*m)) :
    P (6815744020 + 9663676416*m) ↔ P (9*(6815744020 + 9663676416*m) - 1) := by
  have hB : Bottom (6815744020 + 9663676416*m) := Or.inl ((mod_fact 6815744020 9663676416 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (6815744020 + 9663676416*m) ↔ P (10120216 + 14348907*m) := form_run hp 6815744020 30 13 10120216 2 9663676416 14348907 m r427.1 r427.2 (by norm_num) (by norm_num)
  have s9 : P (61341696179 + 86973087744*m) ↔ P (30360644 + 43046721*m) := form_run hp 61341696179 30 12 30360644 4 86973087744 43046721 m r428.1 r428.2 (by norm_num) (by norm_num)
  have q1 : P (5111808139 + 7247757312*m) ↔ P (46006273250 + 65229815808*m) := by
    rw [← nine 5111808139 7247757312 46006273250 65229815808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 5111808139 7247757312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 5111808139 7247757312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (5111808139 + 7247757312*m) ↔ P (30360644 + 43046721*m) := form_run hp 5111808139 28 13 30360644 3 7247757312 43046721 m r429.1 r429.2 (by norm_num) (by norm_num)
  have up1 : P (46006273250 + 65229815808*m) ↔ P (10120216 + 14348907*m) := form_run hp 46006273250 28 10 10120216 5 65229815808 14348907 m r430.1 r430.2 (by norm_num) (by norm_num)
  have t1 : P (10120216 + 14348907*m) ↔ P (30360644 + 43046721*m) := up1.symm.trans (q1.symm.trans lo1)
  rw [nine 6815744020 9663676416 61341696179 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (s9.symm))
end c2304_1625

/-! ### Class n = 1679 mod 2304  (B = 7042236436 + 9663676416 m), 7 helpers -/
namespace c2304_1679
theorem r431 : shortcutStep^[30] 7042236436 = 94108661 ∧ oddc 30 7042236436 = 15 := by decide
theorem r432 : shortcutStep^[30] 63380127923 = 846977876 ∧ oddc 30 63380127923 = 15 := by decide
theorem r433 : shortcutStep^[25] 5941887346 = 94108661 ∧ oddc 25 5941887346 = 12 := by decide
theorem r434 : shortcutStep^[25] 53476986113 = 846977921 ∧ oddc 25 53476986113 = 12 := by decide
theorem r435 : shortcutStep^[18] 3760100596 = 282325976 ∧ oddc 18 3760100596 = 9 := by decide
theorem r436 : shortcutStep^[18] 33840905363 = 846977921 ∧ oddc 18 33840905363 = 8 := by decide
theorem r437 : shortcutStep^[21] 3342311668 = 282325981 ∧ oddc 21 3342311668 = 11 := by decide
theorem r438 : shortcutStep^[21] 30080805011 = 282325976 ∧ oddc 21 30080805011 = 9 := by decide
theorem r439 : shortcutStep^[29] 3521118484 = 3485510 ∧ oddc 29 3521118484 = 12 := by decide
theorem r440 : shortcutStep^[29] 31690066355 = 282325981 ∧ oddc 29 31690066355 = 14 := by decide
theorem r441 : shortcutStep^[20] 185683915 = 3485510 ∧ oddc 20 185683915 = 9 := by decide
theorem r442 : shortcutStep^[20] 1671155234 = 10456514 ∧ oddc 20 1671155234 = 8 := by decide
theorem r443 : shortcutStep^[21] 123789268 = 3485506 ∧ oddc 21 123789268 = 10 := by decide
theorem r444 : shortcutStep^[21] 1114103411 = 10456514 ∧ oddc 21 1114103411 = 9 := by decide
theorem r445 : shortcutStep^[30] 7042236427 = 3485506 ∧ oddc 30 7042236427 = 12 := by decide
theorem r446 : shortcutStep^[30] 63380127842 = 846977876 ∧ oddc 30 63380127842 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (7042236436 + 9663676416*m)) :
    P (7042236436 + 9663676416*m) ↔ P (9*(7042236436 + 9663676416*m) - 1) := by
  have hB : Bottom (7042236436 + 9663676416*m) := Or.inl ((mod_fact 7042236436 9663676416 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (7042236436 + 9663676416*m) ↔ P (94108661 + 129140163*m) := form_run hp 7042236436 30 15 94108661 2 9663676416 129140163 m r431.1 r431.2 (by norm_num) (by norm_num)
  have s9 : P (63380127923 + 86973087744*m) ↔ P (846977876 + 1162261467*m) := form_run hp 63380127923 30 15 846977876 4 86973087744 1162261467 m r432.1 r432.2 (by norm_num) (by norm_num)
  have q1 : P (5941887346 + 8153726976*m) ↔ P (53476986113 + 73383542784*m) := by
    rw [← nine 5941887346 8153726976 53476986113 73383542784 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 5941887346 8153726976 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 5941887346 8153726976 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (5941887346 + 8153726976*m) ↔ P (94108661 + 129140163*m) := form_run hp 5941887346 25 12 94108661 5 8153726976 129140163 m r433.1 r433.2 (by norm_num) (by norm_num)
  have up1 : P (53476986113 + 73383542784*m) ↔ P (846977921 + 1162261467*m) := form_run hp 53476986113 25 12 846977921 7 73383542784 1162261467 m r434.1 r434.2 (by norm_num) (by norm_num)
  have t1 : P (94108661 + 129140163*m) ↔ P (846977921 + 1162261467*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (3760100596 + 5159780352*m) ↔ P (33840905363 + 46438023168*m) := by
    rw [← nine 3760100596 5159780352 33840905363 46438023168 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 3760100596 5159780352 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 3760100596 5159780352 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (3760100596 + 5159780352*m) ↔ P (282325976 + 387420489*m) := form_run hp 3760100596 18 9 282325976 9 5159780352 387420489 m r435.1 r435.2 (by norm_num) (by norm_num)
  have up2 : P (33840905363 + 46438023168*m) ↔ P (846977921 + 1162261467*m) := form_run hp 33840905363 18 8 846977921 11 46438023168 1162261467 m r436.1 r436.2 (by norm_num) (by norm_num)
  have t2 : P (846977921 + 1162261467*m) ↔ P (282325976 + 387420489*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (3342311668 + 4586471424*m) ↔ P (30080805011 + 41278242816*m) := by
    rw [← nine 3342311668 4586471424 30080805011 41278242816 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 3342311668 4586471424 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 3342311668 4586471424 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (3342311668 + 4586471424*m) ↔ P (282325981 + 387420489*m) := form_run hp 3342311668 21 11 282325981 7 4586471424 387420489 m r437.1 r437.2 (by norm_num) (by norm_num)
  have up3 : P (30080805011 + 41278242816*m) ↔ P (282325976 + 387420489*m) := form_run hp 30080805011 21 9 282325976 9 41278242816 387420489 m r438.1 r438.2 (by norm_num) (by norm_num)
  have t3 : P (282325976 + 387420489*m) ↔ P (282325981 + 387420489*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (3521118484 + 4831838208*m) ↔ P (31690066355 + 43486543872*m) := by
    rw [← nine 3521118484 4831838208 31690066355 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 3521118484 4831838208 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 3521118484 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (3521118484 + 4831838208*m) ↔ P (3485510 + 4782969*m) := form_run hp 3521118484 29 12 3485510 2 4831838208 4782969 m r439.1 r439.2 (by norm_num) (by norm_num)
  have up4 : P (31690066355 + 43486543872*m) ↔ P (282325981 + 387420489*m) := form_run hp 31690066355 29 14 282325981 4 43486543872 387420489 m r440.1 r440.2 (by norm_num) (by norm_num)
  have t4 : P (282325981 + 387420489*m) ↔ P (3485510 + 4782969*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (185683915 + 254803968*m) ↔ P (1671155234 + 2293235712*m) := by
    rw [← nine 185683915 254803968 1671155234 2293235712 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 185683915 254803968 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 185683915 254803968 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (185683915 + 254803968*m) ↔ P (3485510 + 4782969*m) := form_run hp 185683915 20 9 3485510 5 254803968 4782969 m r441.1 r441.2 (by norm_num) (by norm_num)
  have up5 : P (1671155234 + 2293235712*m) ↔ P (10456514 + 14348907*m) := form_run hp 1671155234 20 8 10456514 7 2293235712 14348907 m r442.1 r442.2 (by norm_num) (by norm_num)
  have t5 : P (3485510 + 4782969*m) ↔ P (10456514 + 14348907*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (123789268 + 169869312*m) ↔ P (1114103411 + 1528823808*m) := by
    rw [← nine 123789268 169869312 1114103411 1528823808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 123789268 169869312 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 123789268 169869312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (123789268 + 169869312*m) ↔ P (3485506 + 4782969*m) := form_run hp 123789268 21 10 3485506 4 169869312 4782969 m r443.1 r443.2 (by norm_num) (by norm_num)
  have up6 : P (1114103411 + 1528823808*m) ↔ P (10456514 + 14348907*m) := form_run hp 1114103411 21 9 10456514 6 1528823808 14348907 m r444.1 r444.2 (by norm_num) (by norm_num)
  have t6 : P (10456514 + 14348907*m) ↔ P (3485506 + 4782969*m) := up6.symm.trans (q6.symm.trans lo6)
  have q7 : P (7042236427 + 9663676416*m) ↔ P (63380127842 + 86973087744*m) := by
    rw [← nine 7042236427 9663676416 63380127842 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 7042236427 9663676416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 7042236427 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (7042236427 + 9663676416*m) ↔ P (3485506 + 4782969*m) := form_run hp 7042236427 30 12 3485506 2 9663676416 4782969 m r445.1 r445.2 (by norm_num) (by norm_num)
  have up7 : P (63380127842 + 86973087744*m) ↔ P (846977876 + 1162261467*m) := form_run hp 63380127842 30 15 846977876 4 86973087744 1162261467 m r446.1 r446.2 (by norm_num) (by norm_num)
  have t7 : P (3485506 + 4782969*m) ↔ P (846977876 + 1162261467*m) := lo7.symm.trans (q7.trans up7)
  rw [nine 7042236436 9663676416 63380127923 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (s9.symm))))))))
end c2304_1679

/-! ### Class n = 1841 mod 2304  (B = 7721713684 + 9663676416 m), 3 helpers -/
namespace c2304_1841
theorem r447 : shortcutStep^[30] 7721713684 = 3821809 ∧ oddc 30 7721713684 = 12 := by decide
theorem r448 : shortcutStep^[30] 69495423155 = 34396274 ∧ oddc 30 69495423155 = 12 := by decide
theorem r449 : shortcutStep^[27] 965214226 = 3821809 ∧ oddc 27 965214226 = 12 := by decide
theorem r450 : shortcutStep^[27] 8686928033 = 309566465 ∧ oddc 27 8686928033 = 14 := by decide
theorem r451 : shortcutStep^[23] 4886397019 = 309566465 ∧ oddc 23 4886397019 = 12 := by decide
theorem r452 : shortcutStep^[23] 43977573170 = 8358294541 ∧ oddc 23 43977573170 = 13 := by decide
theorem r453 : shortcutStep^[8] 978382900 = 34396274 ∧ oddc 8 978382900 = 2 := by decide
theorem r454 : shortcutStep^[8] 8805446099 = 8358294541 ∧ oddc 8 8805446099 = 5 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (7721713684 + 9663676416*m)) :
    P (7721713684 + 9663676416*m) ↔ P (9*(7721713684 + 9663676416*m) - 1) := by
  have hB : Bottom (7721713684 + 9663676416*m) := Or.inl ((mod_fact 7721713684 9663676416 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (7721713684 + 9663676416*m) ↔ P (3821809 + 4782969*m) := form_run hp 7721713684 30 12 3821809 2 9663676416 4782969 m r447.1 r447.2 (by norm_num) (by norm_num)
  have s9 : P (69495423155 + 86973087744*m) ↔ P (34396274 + 43046721*m) := form_run hp 69495423155 30 12 34396274 4 86973087744 43046721 m r448.1 r448.2 (by norm_num) (by norm_num)
  have q1 : P (965214226 + 1207959552*m) ↔ P (8686928033 + 10871635968*m) := by
    rw [← nine 965214226 1207959552 8686928033 10871635968 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 965214226 1207959552 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 965214226 1207959552 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (965214226 + 1207959552*m) ↔ P (3821809 + 4782969*m) := form_run hp 965214226 27 12 3821809 2 1207959552 4782969 m r449.1 r449.2 (by norm_num) (by norm_num)
  have up1 : P (8686928033 + 10871635968*m) ↔ P (309566465 + 387420489*m) := form_run hp 8686928033 27 14 309566465 4 10871635968 387420489 m r450.1 r450.2 (by norm_num) (by norm_num)
  have t1 : P (3821809 + 4782969*m) ↔ P (309566465 + 387420489*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (4886397019 + 6115295232*m) ↔ P (43977573170 + 55037657088*m) := by
    rw [← nine 4886397019 6115295232 43977573170 55037657088 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 4886397019 6115295232 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 4886397019 6115295232 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (4886397019 + 6115295232*m) ↔ P (309566465 + 387420489*m) := form_run hp 4886397019 23 12 309566465 6 6115295232 387420489 m r451.1 r451.2 (by norm_num) (by norm_num)
  have up2 : P (43977573170 + 55037657088*m) ↔ P (8358294541 + 10460353203*m) := form_run hp 43977573170 23 13 8358294541 8 55037657088 10460353203 m r452.1 r452.2 (by norm_num) (by norm_num)
  have t2 : P (309566465 + 387420489*m) ↔ P (8358294541 + 10460353203*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (978382900 + 1224440064*m) ↔ P (8805446099 + 11019960576*m) := by
    rw [← nine 978382900 1224440064 8805446099 11019960576 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 978382900 1224440064 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 978382900 1224440064 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (978382900 + 1224440064*m) ↔ P (34396274 + 43046721*m) := form_run hp 978382900 8 2 34396274 14 1224440064 43046721 m r453.1 r453.2 (by norm_num) (by norm_num)
  have up3 : P (8805446099 + 11019960576*m) ↔ P (8358294541 + 10460353203*m) := form_run hp 8805446099 8 5 8358294541 16 11019960576 10460353203 m r454.1 r454.2 (by norm_num) (by norm_num)
  have t3 : P (8358294541 + 10460353203*m) ↔ P (34396274 + 43046721*m) := up3.symm.trans (q3.symm.trans lo3)
  rw [nine 7721713684 9663676416 69495423155 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c2304_1841

end CollatzConjecture.ThreeRow224Height20p4
