import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 224 at the original Three wallet, exact height 20: class theorems, part 5 of 14

Generated chain certificates consumed by `ThreeRow224Height20.q224_height20`; see that file. -/

namespace CollatzConjecture.ThreeRow224Height20p5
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

/-! ### Class n = 1859 mod 2304  (B = 7797211156 + 9663676416 m), 3 helpers -/
namespace c2304_1859
theorem r455 : shortcutStep^[30] 7797211156 = 1286392 ∧ oddc 30 7797211156 = 11 := by decide
theorem r456 : shortcutStep^[30] 70174900403 = 34732576 ∧ oddc 30 70174900403 = 12 := by decide
theorem r457 : shortcutStep^[22] 274120651 = 1286392 ∧ oddc 22 274120651 = 9 := by decide
theorem r458 : shortcutStep^[22] 2467085858 = 34732570 ∧ oddc 22 2467085858 = 10 := by decide
theorem r459 : shortcutStep^[23] 60915700 = 34732577 ∧ oddc 23 60915700 = 14 := by decide
theorem r460 : shortcutStep^[23] 548241299 = 34732570 ∧ oddc 23 548241299 = 12 := by decide
theorem r461 : shortcutStep^[30] 7797211147 = 34732577 ∧ oddc 30 7797211147 = 14 := by decide
theorem r462 : shortcutStep^[30] 70174900322 = 34732576 ∧ oddc 30 70174900322 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (7797211156 + 9663676416*m)) :
    P (7797211156 + 9663676416*m) ↔ P (9*(7797211156 + 9663676416*m) - 1) := by
  have hB : Bottom (7797211156 + 9663676416*m) := Or.inl ((mod_fact 7797211156 9663676416 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (7797211156 + 9663676416*m) ↔ P (1286392 + 1594323*m) := form_run hp 7797211156 30 11 1286392 2 9663676416 1594323 m r455.1 r455.2 (by norm_num) (by norm_num)
  have s9 : P (70174900403 + 86973087744*m) ↔ P (34732576 + 43046721*m) := form_run hp 70174900403 30 12 34732576 4 86973087744 43046721 m r456.1 r456.2 (by norm_num) (by norm_num)
  have q1 : P (274120651 + 339738624*m) ↔ P (2467085858 + 3057647616*m) := by
    rw [← nine 274120651 339738624 2467085858 3057647616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 274120651 339738624 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 274120651 339738624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (274120651 + 339738624*m) ↔ P (1286392 + 1594323*m) := form_run hp 274120651 22 9 1286392 4 339738624 1594323 m r457.1 r457.2 (by norm_num) (by norm_num)
  have up1 : P (2467085858 + 3057647616*m) ↔ P (34732570 + 43046721*m) := form_run hp 2467085858 22 10 34732570 6 3057647616 43046721 m r458.1 r458.2 (by norm_num) (by norm_num)
  have t1 : P (1286392 + 1594323*m) ↔ P (34732570 + 43046721*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (60915700 + 75497472*m) ↔ P (548241299 + 679477248*m) := by
    rw [← nine 60915700 75497472 548241299 679477248 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 60915700 75497472 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 60915700 75497472 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (60915700 + 75497472*m) ↔ P (34732577 + 43046721*m) := form_run hp 60915700 23 14 34732577 2 75497472 43046721 m r459.1 r459.2 (by norm_num) (by norm_num)
  have up2 : P (548241299 + 679477248*m) ↔ P (34732570 + 43046721*m) := form_run hp 548241299 23 12 34732570 4 679477248 43046721 m r460.1 r460.2 (by norm_num) (by norm_num)
  have t2 : P (34732570 + 43046721*m) ↔ P (34732577 + 43046721*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (7797211147 + 9663676416*m) ↔ P (70174900322 + 86973087744*m) := by
    rw [← nine 7797211147 9663676416 70174900322 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 7797211147 9663676416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 7797211147 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (7797211147 + 9663676416*m) ↔ P (34732577 + 43046721*m) := form_run hp 7797211147 30 14 34732577 2 9663676416 43046721 m r461.1 r461.2 (by norm_num) (by norm_num)
  have up3 : P (70174900322 + 86973087744*m) ↔ P (34732576 + 43046721*m) := form_run hp 70174900322 30 12 34732576 4 86973087744 43046721 m r462.1 r462.2 (by norm_num) (by norm_num)
  have t3 : P (34732577 + 43046721*m) ↔ P (34732576 + 43046721*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 7797211156 9663676416 70174900403 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c2304_1859

/-! ### Class n = 1913 mod 2304  (B = 8023703572 + 9663676416 m), 2 helpers -/
namespace c2304_1913
theorem r463 : shortcutStep^[30] 8023703572 = 11913830 ∧ oddc 30 8023703572 = 13 := by decide
theorem r464 : shortcutStep^[30] 72213332147 = 321673355 ∧ oddc 30 72213332147 = 14 := by decide
theorem r465 : shortcutStep^[21] 423124948 = 11913830 ∧ oddc 21 423124948 = 10 := by decide
theorem r466 : shortcutStep^[21] 3808124531 = 3971276 ∧ oddc 21 3808124531 = 7 := by decide
theorem r467 : shortcutStep^[30] 8023703563 = 3971276 ∧ oddc 30 8023703563 = 12 := by decide
theorem r468 : shortcutStep^[30] 72213332066 = 321673355 ∧ oddc 30 72213332066 = 14 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (8023703572 + 9663676416*m)) :
    P (8023703572 + 9663676416*m) ↔ P (9*(8023703572 + 9663676416*m) - 1) := by
  have hB : Bottom (8023703572 + 9663676416*m) := Or.inl ((mod_fact 8023703572 9663676416 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (8023703572 + 9663676416*m) ↔ P (11913830 + 14348907*m) := form_run hp 8023703572 30 13 11913830 2 9663676416 14348907 m r463.1 r463.2 (by norm_num) (by norm_num)
  have s9 : P (72213332147 + 86973087744*m) ↔ P (321673355 + 387420489*m) := form_run hp 72213332147 30 14 321673355 4 86973087744 387420489 m r464.1 r464.2 (by norm_num) (by norm_num)
  have q1 : P (423124948 + 509607936*m) ↔ P (3808124531 + 4586471424*m) := by
    rw [← nine 423124948 509607936 3808124531 4586471424 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 423124948 509607936 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 423124948 509607936 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (423124948 + 509607936*m) ↔ P (11913830 + 14348907*m) := form_run hp 423124948 21 10 11913830 5 509607936 14348907 m r465.1 r465.2 (by norm_num) (by norm_num)
  have up1 : P (3808124531 + 4586471424*m) ↔ P (3971276 + 4782969*m) := form_run hp 3808124531 21 7 3971276 7 4586471424 4782969 m r466.1 r466.2 (by norm_num) (by norm_num)
  have t1 : P (11913830 + 14348907*m) ↔ P (3971276 + 4782969*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (8023703563 + 9663676416*m) ↔ P (72213332066 + 86973087744*m) := by
    rw [← nine 8023703563 9663676416 72213332066 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 8023703563 9663676416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 8023703563 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (8023703563 + 9663676416*m) ↔ P (3971276 + 4782969*m) := form_run hp 8023703563 30 12 3971276 2 9663676416 4782969 m r467.1 r467.2 (by norm_num) (by norm_num)
  have up2 : P (72213332066 + 86973087744*m) ↔ P (321673355 + 387420489*m) := form_run hp 72213332066 30 14 321673355 4 86973087744 387420489 m r468.1 r468.2 (by norm_num) (by norm_num)
  have t2 : P (3971276 + 4782969*m) ↔ P (321673355 + 387420489*m) := lo2.symm.trans (q2.trans up2)
  rw [nine 8023703572 9663676416 72213332147 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c2304_1913

/-! ### Class n = 2219 mod 2304  (B = 9307160596 + 9663676416 m), 6 helpers -/
namespace c2304_2219
theorem r469 : shortcutStep^[30] 9307160596 = 13819544 ∧ oddc 30 9307160596 = 13 := by decide
theorem r470 : shortcutStep^[30] 83764445363 = 4606514 ∧ oddc 30 83764445363 = 10 := by decide
theorem r471 : shortcutStep^[17] 2484712306 = 124375898 ∧ oddc 17 2484712306 = 8 := by decide
theorem r472 : shortcutStep^[17] 22362410753 = 13819544 ∧ oddc 17 22362410753 = 4 := by decide
theorem r473 : shortcutStep^[19] 3312949780 = 124375900 ∧ oddc 19 3312949780 = 9 := by decide
theorem r474 : shortcutStep^[19] 29816548019 = 124375898 ∧ oddc 19 29816548019 = 7 := by decide
theorem r475 : shortcutStep^[20] 2208633202 = 124375900 ∧ oddc 20 2208633202 = 10 := by decide
theorem r476 : shortcutStep^[20] 19877698817 = 1119383086 ∧ oddc 20 19877698817 = 10 := by decide
theorem r477 : shortcutStep^[18] 552158299 = 1119383086 ∧ oddc 18 552158299 = 12 := by decide
theorem r478 : shortcutStep^[18] 4969424690 = 41458634 ∧ oddc 18 4969424690 = 7 := by decide
theorem r479 : shortcutStep^[24] 145424395 = 1535507 ∧ oddc 24 145424395 = 11 := by decide
theorem r480 : shortcutStep^[24] 1308819554 = 41458634 ∧ oddc 24 1308819554 = 12 := by decide
theorem r481 : shortcutStep^[5] 606619 = 1535507 ∧ oddc 5 606619 = 4 := by decide
theorem r482 : shortcutStep^[5] 5459570 = 4606514 ∧ oddc 5 5459570 = 3 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (9307160596 + 9663676416*m)) :
    P (9307160596 + 9663676416*m) ↔ P (9*(9307160596 + 9663676416*m) - 1) := by
  have hB : Bottom (9307160596 + 9663676416*m) := Or.inl ((mod_fact 9307160596 9663676416 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (9307160596 + 9663676416*m) ↔ P (13819544 + 14348907*m) := form_run hp 9307160596 30 13 13819544 2 9663676416 14348907 m r469.1 r469.2 (by norm_num) (by norm_num)
  have s9 : P (83764445363 + 86973087744*m) ↔ P (4606514 + 4782969*m) := form_run hp 83764445363 30 10 4606514 4 86973087744 4782969 m r470.1 r470.2 (by norm_num) (by norm_num)
  have q1 : P (2484712306 + 2579890176*m) ↔ P (22362410753 + 23219011584*m) := by
    rw [← nine 2484712306 2579890176 22362410753 23219011584 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 2484712306 2579890176 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2484712306 2579890176 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (2484712306 + 2579890176*m) ↔ P (124375898 + 129140163*m) := form_run hp 2484712306 17 8 124375898 9 2579890176 129140163 m r471.1 r471.2 (by norm_num) (by norm_num)
  have up1 : P (22362410753 + 23219011584*m) ↔ P (13819544 + 14348907*m) := form_run hp 22362410753 17 4 13819544 11 23219011584 14348907 m r472.1 r472.2 (by norm_num) (by norm_num)
  have t1 : P (13819544 + 14348907*m) ↔ P (124375898 + 129140163*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (3312949780 + 3439853568*m) ↔ P (29816548019 + 30958682112*m) := by
    rw [← nine 3312949780 3439853568 29816548019 30958682112 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 3312949780 3439853568 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 3312949780 3439853568 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (3312949780 + 3439853568*m) ↔ P (124375900 + 129140163*m) := form_run hp 3312949780 19 9 124375900 8 3439853568 129140163 m r473.1 r473.2 (by norm_num) (by norm_num)
  have up2 : P (29816548019 + 30958682112*m) ↔ P (124375898 + 129140163*m) := form_run hp 29816548019 19 7 124375898 10 30958682112 129140163 m r474.1 r474.2 (by norm_num) (by norm_num)
  have t2 : P (124375898 + 129140163*m) ↔ P (124375900 + 129140163*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (2208633202 + 2293235712*m) ↔ P (19877698817 + 20639121408*m) := by
    rw [← nine 2208633202 2293235712 19877698817 20639121408 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 2208633202 2293235712 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2208633202 2293235712 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (2208633202 + 2293235712*m) ↔ P (124375900 + 129140163*m) := form_run hp 2208633202 20 10 124375900 7 2293235712 129140163 m r475.1 r475.2 (by norm_num) (by norm_num)
  have up3 : P (19877698817 + 20639121408*m) ↔ P (1119383086 + 1162261467*m) := form_run hp 19877698817 20 10 1119383086 9 20639121408 1162261467 m r476.1 r476.2 (by norm_num) (by norm_num)
  have t3 : P (124375900 + 129140163*m) ↔ P (1119383086 + 1162261467*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (552158299 + 573308928*m) ↔ P (4969424690 + 5159780352*m) := by
    rw [← nine 552158299 573308928 4969424690 5159780352 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 552158299 573308928 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 552158299 573308928 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (552158299 + 573308928*m) ↔ P (1119383086 + 1162261467*m) := form_run hp 552158299 18 12 1119383086 7 573308928 1162261467 m r477.1 r477.2 (by norm_num) (by norm_num)
  have up4 : P (4969424690 + 5159780352*m) ↔ P (41458634 + 43046721*m) := form_run hp 4969424690 18 7 41458634 9 5159780352 43046721 m r478.1 r478.2 (by norm_num) (by norm_num)
  have t4 : P (1119383086 + 1162261467*m) ↔ P (41458634 + 43046721*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (145424395 + 150994944*m) ↔ P (1308819554 + 1358954496*m) := by
    rw [← nine 145424395 150994944 1308819554 1358954496 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 145424395 150994944 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 145424395 150994944 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (145424395 + 150994944*m) ↔ P (1535507 + 1594323*m) := form_run hp 145424395 24 11 1535507 2 150994944 1594323 m r479.1 r479.2 (by norm_num) (by norm_num)
  have up5 : P (1308819554 + 1358954496*m) ↔ P (41458634 + 43046721*m) := form_run hp 1308819554 24 12 41458634 4 1358954496 43046721 m r480.1 r480.2 (by norm_num) (by norm_num)
  have t5 : P (41458634 + 43046721*m) ↔ P (1535507 + 1594323*m) := up5.symm.trans (q5.symm.trans lo5)
  have q6 : P (606619 + 629856*m) ↔ P (5459570 + 5668704*m) := by
    rw [← nine 606619 629856 5459570 5668704 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 606619 629856 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 606619 629856 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (606619 + 629856*m) ↔ P (1535507 + 1594323*m) := form_run hp 606619 5 4 1535507 9 629856 1594323 m r481.1 r481.2 (by norm_num) (by norm_num)
  have up6 : P (5459570 + 5668704*m) ↔ P (4606514 + 4782969*m) := form_run hp 5459570 5 3 4606514 11 5668704 4782969 m r482.1 r482.2 (by norm_num) (by norm_num)
  have t6 : P (1535507 + 1594323*m) ↔ P (4606514 + 4782969*m) := lo6.symm.trans (q6.trans up6)
  rw [nine 9307160596 9663676416 83764445363 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (s9.symm)))))))
end c2304_2219

/-! ### Class n = 2291 mod 2304  (B = 9609150484 + 9663676416 m), 6 helpers -/
namespace c2304_2291
theorem r483 : shortcutStep^[30] 9609150484 = 14267947 ∧ oddc 30 9609150484 = 13 := by decide
theorem r484 : shortcutStep^[30] 86482354355 = 128411509 ∧ oddc 30 86482354355 = 13 := by decide
theorem r485 : shortcutStep^[21] 506732491 = 14267947 ∧ oddc 21 506732491 = 10 := by decide
theorem r486 : shortcutStep^[21] 4560592418 = 14267944 ∧ oddc 21 4560592418 = 8 := by decide
theorem r487 : shortcutStep^[20] 2280296242 = 4755982 ∧ oddc 20 2280296242 = 7 := by decide
theorem r488 : shortcutStep^[20] 20522666177 = 14267944 ∧ oddc 20 20522666177 = 6 := by decide
theorem r489 : shortcutStep^[12] 2164500244 = 4755982 ∧ oddc 12 2164500244 = 2 := by decide
theorem r490 : shortcutStep^[12] 19480502195 = 385234541 ∧ oddc 12 19480502195 = 4 := by decide
theorem r491 : shortcutStep^[26] 5405147371 = 385234541 ∧ oddc 26 5405147371 = 14 := by decide
theorem r492 : shortcutStep^[26] 48646326338 = 1155703619 ∧ oddc 26 48646326338 = 13 := by decide
theorem r493 : shortcutStep^[12] 2164500235 = 1155703619 ∧ oddc 12 2164500235 = 7 := by decide
theorem r494 : shortcutStep^[12] 19480502114 = 128411513 ∧ oddc 12 19480502114 = 3 := by decide
theorem r495 : shortcutStep^[30] 9609150475 = 128411513 ∧ oddc 30 9609150475 = 15 := by decide
theorem r496 : shortcutStep^[30] 86482354274 = 128411509 ∧ oddc 30 86482354274 = 13 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (9609150484 + 9663676416*m)) :
    P (9609150484 + 9663676416*m) ↔ P (9*(9609150484 + 9663676416*m) - 1) := by
  have hB : Bottom (9609150484 + 9663676416*m) := Or.inl ((mod_fact 9609150484 9663676416 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (9609150484 + 9663676416*m) ↔ P (14267947 + 14348907*m) := form_run hp 9609150484 30 13 14267947 2 9663676416 14348907 m r483.1 r483.2 (by norm_num) (by norm_num)
  have s9 : P (86482354355 + 86973087744*m) ↔ P (128411509 + 129140163*m) := form_run hp 86482354355 30 13 128411509 4 86973087744 129140163 m r484.1 r484.2 (by norm_num) (by norm_num)
  have q1 : P (506732491 + 509607936*m) ↔ P (4560592418 + 4586471424*m) := by
    rw [← nine 506732491 509607936 4560592418 4586471424 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 506732491 509607936 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 506732491 509607936 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (506732491 + 509607936*m) ↔ P (14267947 + 14348907*m) := form_run hp 506732491 21 10 14267947 5 509607936 14348907 m r485.1 r485.2 (by norm_num) (by norm_num)
  have up1 : P (4560592418 + 4586471424*m) ↔ P (14267944 + 14348907*m) := form_run hp 4560592418 21 8 14267944 7 4586471424 14348907 m r486.1 r486.2 (by norm_num) (by norm_num)
  have t1 : P (14267947 + 14348907*m) ↔ P (14267944 + 14348907*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (2280296242 + 2293235712*m) ↔ P (20522666177 + 20639121408*m) := by
    rw [← nine 2280296242 2293235712 20522666177 20639121408 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 2280296242 2293235712 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2280296242 2293235712 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (2280296242 + 2293235712*m) ↔ P (4755982 + 4782969*m) := form_run hp 2280296242 20 7 4755982 7 2293235712 4782969 m r487.1 r487.2 (by norm_num) (by norm_num)
  have up2 : P (20522666177 + 20639121408*m) ↔ P (14267944 + 14348907*m) := form_run hp 20522666177 20 6 14267944 9 20639121408 14348907 m r488.1 r488.2 (by norm_num) (by norm_num)
  have t2 : P (14267944 + 14348907*m) ↔ P (4755982 + 4782969*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (2164500244 + 2176782336*m) ↔ P (19480502195 + 19591041024*m) := by
    rw [← nine 2164500244 2176782336 19480502195 19591041024 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 2164500244 2176782336 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 2164500244 2176782336 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (2164500244 + 2176782336*m) ↔ P (4755982 + 4782969*m) := form_run hp 2164500244 12 2 4755982 12 2176782336 4782969 m r489.1 r489.2 (by norm_num) (by norm_num)
  have up3 : P (19480502195 + 19591041024*m) ↔ P (385234541 + 387420489*m) := form_run hp 19480502195 12 4 385234541 14 19591041024 387420489 m r490.1 r490.2 (by norm_num) (by norm_num)
  have t3 : P (4755982 + 4782969*m) ↔ P (385234541 + 387420489*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (5405147371 + 5435817984*m) ↔ P (48646326338 + 48922361856*m) := by
    rw [← nine 5405147371 5435817984 48646326338 48922361856 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 5405147371 5435817984 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 5405147371 5435817984 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (5405147371 + 5435817984*m) ↔ P (385234541 + 387420489*m) := form_run hp 5405147371 26 14 385234541 4 5435817984 387420489 m r491.1 r491.2 (by norm_num) (by norm_num)
  have up4 : P (48646326338 + 48922361856*m) ↔ P (1155703619 + 1162261467*m) := form_run hp 48646326338 26 13 1155703619 6 48922361856 1162261467 m r492.1 r492.2 (by norm_num) (by norm_num)
  have t4 : P (385234541 + 387420489*m) ↔ P (1155703619 + 1162261467*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (2164500235 + 2176782336*m) ↔ P (19480502114 + 19591041024*m) := by
    rw [← nine 2164500235 2176782336 19480502114 19591041024 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2164500235 2176782336 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2164500235 2176782336 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (2164500235 + 2176782336*m) ↔ P (1155703619 + 1162261467*m) := form_run hp 2164500235 12 7 1155703619 12 2176782336 1162261467 m r493.1 r493.2 (by norm_num) (by norm_num)
  have up5 : P (19480502114 + 19591041024*m) ↔ P (128411513 + 129140163*m) := form_run hp 19480502114 12 3 128411513 14 19591041024 129140163 m r494.1 r494.2 (by norm_num) (by norm_num)
  have t5 : P (1155703619 + 1162261467*m) ↔ P (128411513 + 129140163*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (9609150475 + 9663676416*m) ↔ P (86482354274 + 86973087744*m) := by
    rw [← nine 9609150475 9663676416 86482354274 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 9609150475 9663676416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 9609150475 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (9609150475 + 9663676416*m) ↔ P (128411513 + 129140163*m) := form_run hp 9609150475 30 15 128411513 2 9663676416 129140163 m r495.1 r495.2 (by norm_num) (by norm_num)
  have up6 : P (86482354274 + 86973087744*m) ↔ P (128411509 + 129140163*m) := form_run hp 86482354274 30 13 128411509 4 86973087744 129140163 m r496.1 r496.2 (by norm_num) (by norm_num)
  have t6 : P (128411513 + 129140163*m) ↔ P (128411509 + 129140163*m) := lo6.symm.trans (q6.trans up6)
  rw [nine 9609150484 9663676416 86482354355 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (s9.symm)))))))
end c2304_2291

/-! ### Class n = 527 mod 4608  (B = 2210398228 + 19327352832 m), 7 helpers -/
namespace c4608_527
theorem r497 : shortcutStep^[31] 2210398228 = 14769290 ∧ oddc 31 2210398228 = 15 := by decide
theorem r498 : shortcutStep^[31] 19893584051 = 44307857 ∧ oddc 31 19893584051 = 14 := by decide
theorem r499 : shortcutStep^[19] 393403483 = 44307866 ∧ oddc 19 393403483 = 10 := by decide
theorem r500 : shortcutStep^[19] 3540631346 = 14769290 ∧ oddc 19 3540631346 = 7 := by decide
theorem r501 : shortcutStep^[12] 746851915 = 44307866 ∧ oddc 12 746851915 = 5 := by decide
theorem r502 : shortcutStep^[12] 6721667234 = 398770786 ∧ oddc 12 6721667234 = 5 := by decide
theorem r503 : shortcutStep^[29] 552599668 = 60779 ∧ oddc 29 552599668 = 10 := by decide
theorem r504 : shortcutStep^[29] 4973397011 = 398770786 ∧ oddc 29 4973397011 = 16 := by decide
theorem r505 : shortcutStep^[8] 1728820 = 60779 ∧ oddc 8 1728820 = 2 := by decide
theorem r506 : shortcutStep^[8] 15559379 = 14769256 ∧ oddc 8 15559379 = 5 := by decide
theorem r507 : shortcutStep^[18] 21855691 = 14769256 ∧ oddc 18 21855691 = 11 := by decide
theorem r508 : shortcutStep^[18] 196701218 = 547010 ∧ oddc 18 196701218 = 6 := by decide
theorem r509 : shortcutStep^[22] 38854612 = 4923098 ∧ oddc 22 38854612 = 12 := by decide
theorem r510 : shortcutStep^[22] 349691507 = 547010 ∧ oddc 22 349691507 = 8 := by decide
theorem r511 : shortcutStep^[31] 2210398219 = 4923098 ∧ oddc 31 2210398219 = 14 := by decide
theorem r512 : shortcutStep^[31] 19893583970 = 44307857 ∧ oddc 31 19893583970 = 14 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (2210398228 + 19327352832*m)) :
    P (2210398228 + 19327352832*m) ↔ P (9*(2210398228 + 19327352832*m) - 1) := by
  have hB : Bottom (2210398228 + 19327352832*m) := Or.inl ((mod_fact 2210398228 19327352832 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (2210398228 + 19327352832*m) ↔ P (14769290 + 129140163*m) := form_run hp 2210398228 31 15 14769290 2 19327352832 129140163 m r497.1 r497.2 (by norm_num) (by norm_num)
  have s9 : P (19893584051 + 173946175488*m) ↔ P (44307857 + 387420489*m) := form_run hp 19893584051 31 14 44307857 4 173946175488 387420489 m r498.1 r498.2 (by norm_num) (by norm_num)
  have q1 : P (393403483 + 3439853568*m) ↔ P (3540631346 + 30958682112*m) := by
    rw [← nine 393403483 3439853568 3540631346 30958682112 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 393403483 3439853568 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 393403483 3439853568 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (393403483 + 3439853568*m) ↔ P (44307866 + 387420489*m) := form_run hp 393403483 19 10 44307866 8 3439853568 387420489 m r499.1 r499.2 (by norm_num) (by norm_num)
  have up1 : P (3540631346 + 30958682112*m) ↔ P (14769290 + 129140163*m) := form_run hp 3540631346 19 7 14769290 10 30958682112 129140163 m r500.1 r500.2 (by norm_num) (by norm_num)
  have t1 : P (14769290 + 129140163*m) ↔ P (44307866 + 387420489*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (746851915 + 6530347008*m) ↔ P (6721667234 + 58773123072*m) := by
    rw [← nine 746851915 6530347008 6721667234 58773123072 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 746851915 6530347008 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 746851915 6530347008 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (746851915 + 6530347008*m) ↔ P (44307866 + 387420489*m) := form_run hp 746851915 12 5 44307866 13 6530347008 387420489 m r501.1 r501.2 (by norm_num) (by norm_num)
  have up2 : P (6721667234 + 58773123072*m) ↔ P (398770786 + 3486784401*m) := form_run hp 6721667234 12 5 398770786 15 58773123072 3486784401 m r502.1 r502.2 (by norm_num) (by norm_num)
  have t2 : P (44307866 + 387420489*m) ↔ P (398770786 + 3486784401*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (552599668 + 4831838208*m) ↔ P (4973397011 + 43486543872*m) := by
    rw [← nine 552599668 4831838208 4973397011 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 552599668 4831838208 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 552599668 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (552599668 + 4831838208*m) ↔ P (60779 + 531441*m) := form_run hp 552599668 29 10 60779 2 4831838208 531441 m r503.1 r503.2 (by norm_num) (by norm_num)
  have up3 : P (4973397011 + 43486543872*m) ↔ P (398770786 + 3486784401*m) := form_run hp 4973397011 29 16 398770786 4 43486543872 3486784401 m r504.1 r504.2 (by norm_num) (by norm_num)
  have t3 : P (398770786 + 3486784401*m) ↔ P (60779 + 531441*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (1728820 + 15116544*m) ↔ P (15559379 + 136048896*m) := by
    rw [← nine 1728820 15116544 15559379 136048896 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1728820 15116544 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1728820 15116544 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (1728820 + 15116544*m) ↔ P (60779 + 531441*m) := form_run hp 1728820 8 2 60779 10 15116544 531441 m r505.1 r505.2 (by norm_num) (by norm_num)
  have up4 : P (15559379 + 136048896*m) ↔ P (14769256 + 129140163*m) := form_run hp 15559379 8 5 14769256 12 136048896 129140163 m r506.1 r506.2 (by norm_num) (by norm_num)
  have t4 : P (60779 + 531441*m) ↔ P (14769256 + 129140163*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (21855691 + 191102976*m) ↔ P (196701218 + 1719926784*m) := by
    rw [← nine 21855691 191102976 196701218 1719926784 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 21855691 191102976 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 21855691 191102976 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (21855691 + 191102976*m) ↔ P (14769256 + 129140163*m) := form_run hp 21855691 18 11 14769256 6 191102976 129140163 m r507.1 r507.2 (by norm_num) (by norm_num)
  have up5 : P (196701218 + 1719926784*m) ↔ P (547010 + 4782969*m) := form_run hp 196701218 18 6 547010 8 1719926784 4782969 m r508.1 r508.2 (by norm_num) (by norm_num)
  have t5 : P (14769256 + 129140163*m) ↔ P (547010 + 4782969*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (38854612 + 339738624*m) ↔ P (349691507 + 3057647616*m) := by
    rw [← nine 38854612 339738624 349691507 3057647616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 38854612 339738624 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 38854612 339738624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (38854612 + 339738624*m) ↔ P (4923098 + 43046721*m) := form_run hp 38854612 22 12 4923098 4 339738624 43046721 m r509.1 r509.2 (by norm_num) (by norm_num)
  have up6 : P (349691507 + 3057647616*m) ↔ P (547010 + 4782969*m) := form_run hp 349691507 22 8 547010 6 3057647616 4782969 m r510.1 r510.2 (by norm_num) (by norm_num)
  have t6 : P (547010 + 4782969*m) ↔ P (4923098 + 43046721*m) := up6.symm.trans (q6.symm.trans lo6)
  have q7 : P (2210398219 + 19327352832*m) ↔ P (19893583970 + 173946175488*m) := by
    rw [← nine 2210398219 19327352832 19893583970 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2210398219 19327352832 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2210398219 19327352832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (2210398219 + 19327352832*m) ↔ P (4923098 + 43046721*m) := form_run hp 2210398219 31 14 4923098 2 19327352832 43046721 m r511.1 r511.2 (by norm_num) (by norm_num)
  have up7 : P (19893583970 + 173946175488*m) ↔ P (44307857 + 387420489*m) := form_run hp 19893583970 31 14 44307857 4 173946175488 387420489 m r512.1 r512.2 (by norm_num) (by norm_num)
  have t7 : P (4923098 + 43046721*m) ↔ P (44307857 + 387420489*m) := lo7.symm.trans (q7.trans up7)
  rw [nine 2210398228 19327352832 19893584051 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (s9.symm))))))))
end c4608_527

/-! ### Class n = 563 mod 4608  (B = 2361393172 + 19327352832 m), 4 helpers -/
namespace c4608_563
theorem r513 : shortcutStep^[31] 2361393172 = 5259401 ∧ oddc 31 2361393172 = 14 := by decide
theorem r514 : shortcutStep^[31] 21252538547 = 47334581 ∧ oddc 31 21252538547 = 14 := by decide
theorem r515 : shortcutStep^[5] 692596 = 64931 ∧ oddc 5 692596 = 1 := by decide
theorem r516 : shortcutStep^[5] 6233363 = 5259401 ∧ oddc 5 6233363 = 3 := by decide
theorem r517 : shortcutStep^[9] 3693844 = 64931 ∧ oddc 9 3693844 = 2 := by decide
theorem r518 : shortcutStep^[9] 33244595 = 1753133 ∧ oddc 9 33244595 = 3 := by decide
theorem r519 : shortcutStep^[28] 295174162 = 1753133 ∧ oddc 28 295174162 = 13 := by decide
theorem r520 : shortcutStep^[28] 2656567457 = 3834101060 ∧ oddc 28 2656567457 = 18 := by decide
theorem r521 : shortcutStep^[24] 1494319195 = 3834101060 ∧ oddc 24 1494319195 = 16 := by decide
theorem r522 : shortcutStep^[24] 13448872754 = 47334581 ∧ oddc 24 13448872754 = 10 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (2361393172 + 19327352832*m)) :
    P (2361393172 + 19327352832*m) ↔ P (9*(2361393172 + 19327352832*m) - 1) := by
  have hB : Bottom (2361393172 + 19327352832*m) := Or.inl ((mod_fact 2361393172 19327352832 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (2361393172 + 19327352832*m) ↔ P (5259401 + 43046721*m) := form_run hp 2361393172 31 14 5259401 2 19327352832 43046721 m r513.1 r513.2 (by norm_num) (by norm_num)
  have s9 : P (21252538547 + 173946175488*m) ↔ P (47334581 + 387420489*m) := form_run hp 21252538547 31 14 47334581 4 173946175488 387420489 m r514.1 r514.2 (by norm_num) (by norm_num)
  have q1 : P (692596 + 5668704*m) ↔ P (6233363 + 51018336*m) := by
    rw [← nine 692596 5668704 6233363 51018336 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 692596 5668704 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 692596 5668704 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (692596 + 5668704*m) ↔ P (64931 + 531441*m) := form_run hp 692596 5 1 64931 11 5668704 531441 m r515.1 r515.2 (by norm_num) (by norm_num)
  have up1 : P (6233363 + 51018336*m) ↔ P (5259401 + 43046721*m) := form_run hp 6233363 5 3 5259401 13 51018336 43046721 m r516.1 r516.2 (by norm_num) (by norm_num)
  have t1 : P (5259401 + 43046721*m) ↔ P (64931 + 531441*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (3693844 + 30233088*m) ↔ P (33244595 + 272097792*m) := by
    rw [← nine 3693844 30233088 33244595 272097792 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 3693844 30233088 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 3693844 30233088 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (3693844 + 30233088*m) ↔ P (64931 + 531441*m) := form_run hp 3693844 9 2 64931 10 30233088 531441 m r517.1 r517.2 (by norm_num) (by norm_num)
  have up2 : P (33244595 + 272097792*m) ↔ P (1753133 + 14348907*m) := form_run hp 33244595 9 3 1753133 12 272097792 14348907 m r518.1 r518.2 (by norm_num) (by norm_num)
  have t2 : P (64931 + 531441*m) ↔ P (1753133 + 14348907*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (295174162 + 2415919104*m) ↔ P (2656567457 + 21743271936*m) := by
    rw [← nine 295174162 2415919104 2656567457 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 295174162 2415919104 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 295174162 2415919104 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (295174162 + 2415919104*m) ↔ P (1753133 + 14348907*m) := form_run hp 295174162 28 13 1753133 2 2415919104 14348907 m r519.1 r519.2 (by norm_num) (by norm_num)
  have up3 : P (2656567457 + 21743271936*m) ↔ P (3834101060 + 31381059609*m) := form_run hp 2656567457 28 18 3834101060 4 21743271936 31381059609 m r520.1 r520.2 (by norm_num) (by norm_num)
  have t3 : P (1753133 + 14348907*m) ↔ P (3834101060 + 31381059609*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (1494319195 + 12230590464*m) ↔ P (13448872754 + 110075314176*m) := by
    rw [← nine 1494319195 12230590464 13448872754 110075314176 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1494319195 12230590464 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1494319195 12230590464 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (1494319195 + 12230590464*m) ↔ P (3834101060 + 31381059609*m) := form_run hp 1494319195 24 16 3834101060 6 12230590464 31381059609 m r521.1 r521.2 (by norm_num) (by norm_num)
  have up4 : P (13448872754 + 110075314176*m) ↔ P (47334581 + 387420489*m) := form_run hp 13448872754 24 10 47334581 8 110075314176 387420489 m r522.1 r522.2 (by norm_num) (by norm_num)
  have t4 : P (3834101060 + 31381059609*m) ↔ P (47334581 + 387420489*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 2361393172 19327352832 21252538547 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c4608_563

/-! ### Class n = 617 mod 4608  (B = 2587885588 + 19327352832 m), 6 helpers -/
namespace c4608_617
theorem r523 : shortcutStep^[31] 2587885588 = 5763854 ∧ oddc 31 2587885588 = 14 := by decide
theorem r524 : shortcutStep^[31] 23290970291 = 51874667 ∧ oddc 31 23290970291 = 14 := by decide
theorem r525 : shortcutStep^[27] 161742898 = 1921286 ∧ oddc 27 161742898 = 13 := by decide
theorem r526 : shortcutStep^[27] 1455686081 = 5763854 ∧ oddc 27 1455686081 = 12 := by decide
theorem r527 : shortcutStep^[24] 545882635 = 155624141 ∧ oddc 24 545882635 = 14 := by decide
theorem r528 : shortcutStep^[24] 4912943714 = 1921286 ∧ oddc 24 4912943714 = 8 := by decide
theorem r529 : shortcutStep^[28] 323486002 = 640430 ∧ oddc 28 323486002 = 12 := by decide
theorem r530 : shortcutStep^[28] 2911374017 = 155624141 ∧ oddc 28 2911374017 = 15 := by decide
theorem r531 : shortcutStep^[22] 45490123 = 640430 ∧ oddc 22 45490123 = 10 := by decide
theorem r532 : shortcutStep^[22] 409411106 = 1921283 ∧ oddc 22 409411106 = 9 := by decide
theorem r533 : shortcutStep^[26] 242614036 = 213476 ∧ oddc 26 242614036 = 10 := by decide
theorem r534 : shortcutStep^[26] 2183526323 = 1921283 ∧ oddc 26 2183526323 = 10 := by decide
theorem r535 : shortcutStep^[23] 2456469748 = 213476 ∧ oddc 23 2456469748 = 6 := by decide
theorem r536 : shortcutStep^[23] 22108227731 = 51874667 ∧ oddc 23 22108227731 = 9 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (2587885588 + 19327352832*m)) :
    P (2587885588 + 19327352832*m) ↔ P (9*(2587885588 + 19327352832*m) - 1) := by
  have hB : Bottom (2587885588 + 19327352832*m) := Or.inl ((mod_fact 2587885588 19327352832 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (2587885588 + 19327352832*m) ↔ P (5763854 + 43046721*m) := form_run hp 2587885588 31 14 5763854 2 19327352832 43046721 m r523.1 r523.2 (by norm_num) (by norm_num)
  have s9 : P (23290970291 + 173946175488*m) ↔ P (51874667 + 387420489*m) := form_run hp 23290970291 31 14 51874667 4 173946175488 387420489 m r524.1 r524.2 (by norm_num) (by norm_num)
  have q1 : P (161742898 + 1207959552*m) ↔ P (1455686081 + 10871635968*m) := by
    rw [← nine 161742898 1207959552 1455686081 10871635968 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 161742898 1207959552 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 161742898 1207959552 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (161742898 + 1207959552*m) ↔ P (1921286 + 14348907*m) := form_run hp 161742898 27 13 1921286 2 1207959552 14348907 m r525.1 r525.2 (by norm_num) (by norm_num)
  have up1 : P (1455686081 + 10871635968*m) ↔ P (5763854 + 43046721*m) := form_run hp 1455686081 27 12 5763854 4 10871635968 43046721 m r526.1 r526.2 (by norm_num) (by norm_num)
  have t1 : P (5763854 + 43046721*m) ↔ P (1921286 + 14348907*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (545882635 + 4076863488*m) ↔ P (4912943714 + 36691771392*m) := by
    rw [← nine 545882635 4076863488 4912943714 36691771392 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 545882635 4076863488 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 545882635 4076863488 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (545882635 + 4076863488*m) ↔ P (155624141 + 1162261467*m) := form_run hp 545882635 24 14 155624141 5 4076863488 1162261467 m r527.1 r527.2 (by norm_num) (by norm_num)
  have up2 : P (4912943714 + 36691771392*m) ↔ P (1921286 + 14348907*m) := form_run hp 4912943714 24 8 1921286 7 36691771392 14348907 m r528.1 r528.2 (by norm_num) (by norm_num)
  have t2 : P (1921286 + 14348907*m) ↔ P (155624141 + 1162261467*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (323486002 + 2415919104*m) ↔ P (2911374017 + 21743271936*m) := by
    rw [← nine 323486002 2415919104 2911374017 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 323486002 2415919104 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 323486002 2415919104 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (323486002 + 2415919104*m) ↔ P (640430 + 4782969*m) := form_run hp 323486002 28 12 640430 2 2415919104 4782969 m r529.1 r529.2 (by norm_num) (by norm_num)
  have up3 : P (2911374017 + 21743271936*m) ↔ P (155624141 + 1162261467*m) := form_run hp 2911374017 28 15 155624141 4 21743271936 1162261467 m r530.1 r530.2 (by norm_num) (by norm_num)
  have t3 : P (155624141 + 1162261467*m) ↔ P (640430 + 4782969*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (45490123 + 339738624*m) ↔ P (409411106 + 3057647616*m) := by
    rw [← nine 45490123 339738624 409411106 3057647616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 45490123 339738624 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 45490123 339738624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (45490123 + 339738624*m) ↔ P (640430 + 4782969*m) := form_run hp 45490123 22 10 640430 4 339738624 4782969 m r531.1 r531.2 (by norm_num) (by norm_num)
  have up4 : P (409411106 + 3057647616*m) ↔ P (1921283 + 14348907*m) := form_run hp 409411106 22 9 1921283 6 3057647616 14348907 m r532.1 r532.2 (by norm_num) (by norm_num)
  have t4 : P (640430 + 4782969*m) ↔ P (1921283 + 14348907*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (242614036 + 1811939328*m) ↔ P (2183526323 + 16307453952*m) := by
    rw [← nine 242614036 1811939328 2183526323 16307453952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 242614036 1811939328 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 242614036 1811939328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (242614036 + 1811939328*m) ↔ P (213476 + 1594323*m) := form_run hp 242614036 26 10 213476 3 1811939328 1594323 m r533.1 r533.2 (by norm_num) (by norm_num)
  have up5 : P (2183526323 + 16307453952*m) ↔ P (1921283 + 14348907*m) := form_run hp 2183526323 26 10 1921283 5 16307453952 14348907 m r534.1 r534.2 (by norm_num) (by norm_num)
  have t5 : P (1921283 + 14348907*m) ↔ P (213476 + 1594323*m) := up5.symm.trans (q5.symm.trans lo5)
  have q6 : P (2456469748 + 18345885696*m) ↔ P (22108227731 + 165112971264*m) := by
    rw [← nine 2456469748 18345885696 22108227731 165112971264 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 2456469748 18345885696 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 2456469748 18345885696 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (2456469748 + 18345885696*m) ↔ P (213476 + 1594323*m) := form_run hp 2456469748 23 6 213476 7 18345885696 1594323 m r535.1 r535.2 (by norm_num) (by norm_num)
  have up6 : P (22108227731 + 165112971264*m) ↔ P (51874667 + 387420489*m) := form_run hp 22108227731 23 9 51874667 9 165112971264 387420489 m r536.1 r536.2 (by norm_num) (by norm_num)
  have t6 : P (213476 + 1594323*m) ↔ P (51874667 + 387420489*m) := lo6.symm.trans (q6.trans up6)
  rw [nine 2587885588 19327352832 23290970291 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (s9.symm)))))))
end c4608_617

/-! ### Class n = 1139 mod 4608  (B = 4777312276 + 19327352832 m), 4 helpers -/
namespace c4608_1139
theorem r537 : shortcutStep^[31] 4777312276 = 31920722 ∧ oddc 31 4777312276 = 15 := by decide
theorem r538 : shortcutStep^[31] 42995810483 = 287286425 ∧ oddc 31 42995810483 = 15 := by decide
theorem r539 : shortcutStep^[22] 251928523 = 31920722 ∧ oddc 22 251928523 = 12 := by decide
theorem r540 : shortcutStep^[22] 2267356706 = 10640236 ∧ oddc 22 2267356706 = 9 := by decide
theorem r541 : shortcutStep^[21] 1133678386 = 10640240 ∧ oddc 21 1133678386 = 9 := by decide
theorem r542 : shortcutStep^[21] 10203105473 = 10640236 ∧ oddc 21 10203105473 = 7 := by decide
theorem r543 : shortcutStep^[13] 1076109076 = 10640240 ∧ oddc 13 1076109076 = 4 := by decide
theorem r544 : shortcutStep^[13] 9684981683 = 31920716 ∧ oddc 13 9684981683 = 3 := by decide
theorem r545 : shortcutStep^[31] 4777312267 = 31920716 ∧ oddc 31 4777312267 = 15 := by decide
theorem r546 : shortcutStep^[31] 42995810402 = 287286425 ∧ oddc 31 42995810402 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (4777312276 + 19327352832*m)) :
    P (4777312276 + 19327352832*m) ↔ P (9*(4777312276 + 19327352832*m) - 1) := by
  have hB : Bottom (4777312276 + 19327352832*m) := Or.inl ((mod_fact 4777312276 19327352832 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (4777312276 + 19327352832*m) ↔ P (31920722 + 129140163*m) := form_run hp 4777312276 31 15 31920722 2 19327352832 129140163 m r537.1 r537.2 (by norm_num) (by norm_num)
  have s9 : P (42995810483 + 173946175488*m) ↔ P (287286425 + 1162261467*m) := form_run hp 42995810483 31 15 287286425 4 173946175488 1162261467 m r538.1 r538.2 (by norm_num) (by norm_num)
  have q1 : P (251928523 + 1019215872*m) ↔ P (2267356706 + 9172942848*m) := by
    rw [← nine 251928523 1019215872 2267356706 9172942848 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 251928523 1019215872 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 251928523 1019215872 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (251928523 + 1019215872*m) ↔ P (31920722 + 129140163*m) := form_run hp 251928523 22 12 31920722 5 1019215872 129140163 m r539.1 r539.2 (by norm_num) (by norm_num)
  have up1 : P (2267356706 + 9172942848*m) ↔ P (10640236 + 43046721*m) := form_run hp 2267356706 22 9 10640236 7 9172942848 43046721 m r540.1 r540.2 (by norm_num) (by norm_num)
  have t1 : P (31920722 + 129140163*m) ↔ P (10640236 + 43046721*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (1133678386 + 4586471424*m) ↔ P (10203105473 + 41278242816*m) := by
    rw [← nine 1133678386 4586471424 10203105473 41278242816 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 1133678386 4586471424 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1133678386 4586471424 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (1133678386 + 4586471424*m) ↔ P (10640240 + 43046721*m) := form_run hp 1133678386 21 9 10640240 7 4586471424 43046721 m r541.1 r541.2 (by norm_num) (by norm_num)
  have up2 : P (10203105473 + 41278242816*m) ↔ P (10640236 + 43046721*m) := form_run hp 10203105473 21 7 10640236 9 41278242816 43046721 m r542.1 r542.2 (by norm_num) (by norm_num)
  have t2 : P (10640236 + 43046721*m) ↔ P (10640240 + 43046721*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (1076109076 + 4353564672*m) ↔ P (9684981683 + 39182082048*m) := by
    rw [← nine 1076109076 4353564672 9684981683 39182082048 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1076109076 4353564672 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1076109076 4353564672 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (1076109076 + 4353564672*m) ↔ P (10640240 + 43046721*m) := form_run hp 1076109076 13 4 10640240 12 4353564672 43046721 m r543.1 r543.2 (by norm_num) (by norm_num)
  have up3 : P (9684981683 + 39182082048*m) ↔ P (31920716 + 129140163*m) := form_run hp 9684981683 13 3 31920716 14 39182082048 129140163 m r544.1 r544.2 (by norm_num) (by norm_num)
  have t3 : P (10640240 + 43046721*m) ↔ P (31920716 + 129140163*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (4777312267 + 19327352832*m) ↔ P (42995810402 + 173946175488*m) := by
    rw [← nine 4777312267 19327352832 42995810402 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 4777312267 19327352832 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 4777312267 19327352832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (4777312267 + 19327352832*m) ↔ P (31920716 + 129140163*m) := form_run hp 4777312267 31 15 31920716 2 19327352832 129140163 m r545.1 r545.2 (by norm_num) (by norm_num)
  have up4 : P (42995810402 + 173946175488*m) ↔ P (287286425 + 1162261467*m) := form_run hp 42995810402 31 15 287286425 4 173946175488 1162261467 m r546.1 r546.2 (by norm_num) (by norm_num)
  have t4 : P (31920716 + 129140163*m) ↔ P (287286425 + 1162261467*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 4777312276 19327352832 42995810483 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c4608_1139

/-! ### Class n = 1319 mod 4608  (B = 5532286996 + 19327352832 m), 4 helpers -/
namespace c4608_1319
theorem r547 : shortcutStep^[31] 5532286996 = 4107251 ∧ oddc 31 5532286996 = 13 := by decide
theorem r548 : shortcutStep^[31] 49790582963 = 332687260 ∧ oddc 31 49790582963 = 15 := by decide
theorem r549 : shortcutStep^[10] 5769307 = 36965267 ∧ oddc 10 5769307 = 8 := by decide
theorem r550 : shortcutStep^[10] 51923762 = 4107251 ∧ oddc 10 51923762 = 4 := by decide
theorem r551 : shortcutStep^[22] 875225332 = 36965267 ∧ oddc 22 875225332 = 11 := by decide
theorem r552 : shortcutStep^[22] 7877027987 = 332687351 ∧ oddc 22 7877027987 = 11 := by decide
theorem r553 : shortcutStep^[12] 69231691 = 1369084 ∧ oddc 12 69231691 = 4 := by decide
theorem r554 : shortcutStep^[12] 623085218 = 332687351 ∧ oddc 12 623085218 = 7 := by decide
theorem r555 : shortcutStep^[31] 5532286987 = 1369084 ∧ oddc 31 5532286987 = 12 := by decide
theorem r556 : shortcutStep^[31] 49790582882 = 332687260 ∧ oddc 31 49790582882 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (5532286996 + 19327352832*m)) :
    P (5532286996 + 19327352832*m) ↔ P (9*(5532286996 + 19327352832*m) - 1) := by
  have hB : Bottom (5532286996 + 19327352832*m) := Or.inl ((mod_fact 5532286996 19327352832 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (5532286996 + 19327352832*m) ↔ P (4107251 + 14348907*m) := form_run hp 5532286996 31 13 4107251 2 19327352832 14348907 m r547.1 r547.2 (by norm_num) (by norm_num)
  have s9 : P (49790582963 + 173946175488*m) ↔ P (332687260 + 1162261467*m) := form_run hp 49790582963 31 15 332687260 4 173946175488 1162261467 m r548.1 r548.2 (by norm_num) (by norm_num)
  have q1 : P (5769307 + 20155392*m) ↔ P (51923762 + 181398528*m) := by
    rw [← nine 5769307 20155392 51923762 181398528 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 5769307 20155392 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 5769307 20155392 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (5769307 + 20155392*m) ↔ P (36965267 + 129140163*m) := form_run hp 5769307 10 8 36965267 9 20155392 129140163 m r549.1 r549.2 (by norm_num) (by norm_num)
  have up1 : P (51923762 + 181398528*m) ↔ P (4107251 + 14348907*m) := form_run hp 51923762 10 4 4107251 11 181398528 14348907 m r550.1 r550.2 (by norm_num) (by norm_num)
  have t1 : P (4107251 + 14348907*m) ↔ P (36965267 + 129140163*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (875225332 + 3057647616*m) ↔ P (7877027987 + 27518828544*m) := by
    rw [← nine 875225332 3057647616 7877027987 27518828544 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 875225332 3057647616 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 875225332 3057647616 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (875225332 + 3057647616*m) ↔ P (36965267 + 129140163*m) := form_run hp 875225332 22 11 36965267 6 3057647616 129140163 m r551.1 r551.2 (by norm_num) (by norm_num)
  have up2 : P (7877027987 + 27518828544*m) ↔ P (332687351 + 1162261467*m) := form_run hp 7877027987 22 11 332687351 8 27518828544 1162261467 m r552.1 r552.2 (by norm_num) (by norm_num)
  have t2 : P (36965267 + 129140163*m) ↔ P (332687351 + 1162261467*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (69231691 + 241864704*m) ↔ P (623085218 + 2176782336*m) := by
    rw [← nine 69231691 241864704 623085218 2176782336 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 69231691 241864704 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 69231691 241864704 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (69231691 + 241864704*m) ↔ P (1369084 + 4782969*m) := form_run hp 69231691 12 4 1369084 10 241864704 4782969 m r553.1 r553.2 (by norm_num) (by norm_num)
  have up3 : P (623085218 + 2176782336*m) ↔ P (332687351 + 1162261467*m) := form_run hp 623085218 12 7 332687351 12 2176782336 1162261467 m r554.1 r554.2 (by norm_num) (by norm_num)
  have t3 : P (332687351 + 1162261467*m) ↔ P (1369084 + 4782969*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (5532286987 + 19327352832*m) ↔ P (49790582882 + 173946175488*m) := by
    rw [← nine 5532286987 19327352832 49790582882 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 5532286987 19327352832 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 5532286987 19327352832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (5532286987 + 19327352832*m) ↔ P (1369084 + 4782969*m) := form_run hp 5532286987 31 12 1369084 2 19327352832 4782969 m r555.1 r555.2 (by norm_num) (by norm_num)
  have up4 : P (49790582882 + 173946175488*m) ↔ P (332687260 + 1162261467*m) := form_run hp 49790582882 31 15 332687260 4 173946175488 1162261467 m r556.1 r556.2 (by norm_num) (by norm_num)
  have t4 : P (1369084 + 4782969*m) ↔ P (332687260 + 1162261467*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 5532286996 19327352832 49790582963 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c4608_1319

end CollatzConjecture.ThreeRow224Height20p5
