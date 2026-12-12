import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 224 at the original Three wallet, exact height 22: class theorems, part 1 of 3

Generated chain certificates consumed by `ThreeRow224Height22.q224_height22`; see that file. -/

namespace CollatzConjecture.ThreeRow224Height22p1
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

/-! ### Class n = 53 mod 72  (B = 889192468 + 1207959552 m), 14 helpers -/
namespace c72_53
theorem r1 : shortcutStep^[27] 889192468 = 3520799 ∧ oddc 27 889192468 = 12 := by decide
theorem r2 : shortcutStep^[27] 8002732211 = 31687172 ∧ oddc 27 8002732211 = 12 := by decide
theorem r3 : shortcutStep^[26] 444596338 = 3520799 ∧ oddc 26 444596338 = 12 := by decide
theorem r4 : shortcutStep^[26] 4001367041 = 10562393 ∧ oddc 26 4001367041 = 11 := by decide
theorem r5 : shortcutStep^[4] 6259195 = 10562393 ∧ oddc 4 6259195 = 3 := by decide
theorem r6 : shortcutStep^[4] 56332754 = 31687175 ∧ oddc 4 56332754 = 2 := by decide
theorem r7 : shortcutStep^[20] 562692187 = 2566661165 ∧ oddc 20 562692187 = 14 := by decide
theorem r8 : shortcutStep^[20] 5064229682 = 31687175 ∧ oddc 20 5064229682 = 8 := by decide
theorem r9 : shortcutStep^[24] 111149074 = 10562399 ∧ oddc 24 111149074 = 13 := by decide
theorem r10 : shortcutStep^[24] 1000341665 = 2566661165 ∧ oddc 24 1000341665 = 16 := by decide
theorem r11 : shortcutStep^[22] 83361835 = 10562399 ∧ oddc 22 83361835 = 12 := by decide
theorem r12 : shortcutStep^[22] 750256514 = 285184682 ∧ oddc 22 750256514 = 13 := by decide
theorem r13 : shortcutStep^[25] 222298228 = 1173602 ∧ oddc 25 222298228 = 11 := by decide
theorem r14 : shortcutStep^[25] 2000684051 = 285184682 ∧ oddc 25 2000684051 = 14 := by decide
theorem r15 : shortcutStep^[23] 166723732 = 1173602 ∧ oddc 23 166723732 = 10 := by decide
theorem r16 : shortcutStep^[23] 1500513587 = 95061595 ∧ oddc 23 1500513587 = 12 := by decide
theorem r17 : shortcutStep^[18] 422019442 = 95061595 ∧ oddc 18 422019442 = 10 := by decide
theorem r18 : shortcutStep^[18] 3798174977 = 855554332 ∧ oddc 18 3798174977 = 10 := by decide
theorem r19 : shortcutStep^[16] 105504859 = 855554332 ∧ oddc 16 105504859 = 12 := by decide
theorem r20 : shortcutStep^[16] 949543730 = 95061593 ∧ oddc 16 949543730 = 8 := by decide
theorem r21 : shortcutStep^[25] 666894907 = 130400 ∧ oddc 25 666894907 = 8 := by decide
theorem r22 : shortcutStep^[25] 6002054162 = 95061593 ∧ oddc 25 6002054162 = 12 := by decide
theorem r23 : shortcutStep^[16] 3907531 = 130400 ∧ oddc 16 3907531 = 7 := by decide
theorem r24 : shortcutStep^[16] 35167778 = 1173584 ∧ oddc 16 35167778 = 7 := by decide
theorem r25 : shortcutStep^[19] 10420084 = 391196 ∧ oddc 19 10420084 = 9 := by decide
theorem r26 : shortcutStep^[19] 93780755 = 1173584 ∧ oddc 19 93780755 = 8 := by decide
theorem r27 : shortcutStep^[20] 20840212 = 1173599 ∧ oddc 20 20840212 = 10 := by decide
theorem r28 : shortcutStep^[20] 187561907 = 391196 ∧ oddc 20 187561907 = 7 := by decide
theorem r29 : shortcutStep^[27] 889192459 = 1173599 ∧ oddc 27 889192459 = 11 := by decide
theorem r30 : shortcutStep^[27] 8002732130 = 31687172 ∧ oddc 27 8002732130 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (889192468 + 1207959552*m)) :
    P (889192468 + 1207959552*m) ↔ P (9*(889192468 + 1207959552*m) - 1) := by
  have hB : Bottom (889192468 + 1207959552*m) := Or.inl ((mod_fact 889192468 1207959552 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (889192468 + 1207959552*m) ↔ P (3520799 + 4782969*m) := form_run hp 889192468 27 12 3520799 2 1207959552 4782969 m r1.1 r1.2 (by norm_num) (by norm_num)
  have s9 : P (8002732211 + 10871635968*m) ↔ P (31687172 + 43046721*m) := form_run hp 8002732211 27 12 31687172 4 10871635968 43046721 m r2.1 r2.2 (by norm_num) (by norm_num)
  have q1 : P (444596338 + 603979776*m) ↔ P (4001367041 + 5435817984*m) := by
    rw [← nine 444596338 603979776 4001367041 5435817984 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 444596338 603979776 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 444596338 603979776 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (444596338 + 603979776*m) ↔ P (3520799 + 4782969*m) := form_run hp 444596338 26 12 3520799 2 603979776 4782969 m r3.1 r3.2 (by norm_num) (by norm_num)
  have up1 : P (4001367041 + 5435817984*m) ↔ P (10562393 + 14348907*m) := form_run hp 4001367041 26 11 10562393 4 5435817984 14348907 m r4.1 r4.2 (by norm_num) (by norm_num)
  have t1 : P (3520799 + 4782969*m) ↔ P (10562393 + 14348907*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (6259195 + 8503056*m) ↔ P (56332754 + 76527504*m) := by
    rw [← nine 6259195 8503056 56332754 76527504 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 6259195 8503056 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 6259195 8503056 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (6259195 + 8503056*m) ↔ P (10562393 + 14348907*m) := form_run hp 6259195 4 3 10562393 12 8503056 14348907 m r5.1 r5.2 (by norm_num) (by norm_num)
  have up2 : P (56332754 + 76527504*m) ↔ P (31687175 + 43046721*m) := form_run hp 56332754 4 2 31687175 14 76527504 43046721 m r6.1 r6.2 (by norm_num) (by norm_num)
  have t2 : P (10562393 + 14348907*m) ↔ P (31687175 + 43046721*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (562692187 + 764411904*m) ↔ P (5064229682 + 6879707136*m) := by
    rw [← nine 562692187 764411904 5064229682 6879707136 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 562692187 764411904 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 562692187 764411904 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (562692187 + 764411904*m) ↔ P (2566661165 + 3486784401*m) := form_run hp 562692187 20 14 2566661165 6 764411904 3486784401 m r7.1 r7.2 (by norm_num) (by norm_num)
  have up3 : P (5064229682 + 6879707136*m) ↔ P (31687175 + 43046721*m) := form_run hp 5064229682 20 8 31687175 8 6879707136 43046721 m r8.1 r8.2 (by norm_num) (by norm_num)
  have t3 : P (31687175 + 43046721*m) ↔ P (2566661165 + 3486784401*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (111149074 + 150994944*m) ↔ P (1000341665 + 1358954496*m) := by
    rw [← nine 111149074 150994944 1000341665 1358954496 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 111149074 150994944 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 111149074 150994944 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (111149074 + 150994944*m) ↔ P (10562399 + 14348907*m) := form_run hp 111149074 24 13 10562399 2 150994944 14348907 m r9.1 r9.2 (by norm_num) (by norm_num)
  have up4 : P (1000341665 + 1358954496*m) ↔ P (2566661165 + 3486784401*m) := form_run hp 1000341665 24 16 2566661165 4 1358954496 3486784401 m r10.1 r10.2 (by norm_num) (by norm_num)
  have t4 : P (2566661165 + 3486784401*m) ↔ P (10562399 + 14348907*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (83361835 + 113246208*m) ↔ P (750256514 + 1019215872*m) := by
    rw [← nine 83361835 113246208 750256514 1019215872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 83361835 113246208 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 83361835 113246208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (83361835 + 113246208*m) ↔ P (10562399 + 14348907*m) := form_run hp 83361835 22 12 10562399 3 113246208 14348907 m r11.1 r11.2 (by norm_num) (by norm_num)
  have up5 : P (750256514 + 1019215872*m) ↔ P (285184682 + 387420489*m) := form_run hp 750256514 22 13 285184682 5 1019215872 387420489 m r12.1 r12.2 (by norm_num) (by norm_num)
  have t5 : P (10562399 + 14348907*m) ↔ P (285184682 + 387420489*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (222298228 + 301989888*m) ↔ P (2000684051 + 2717908992*m) := by
    rw [← nine 222298228 301989888 2000684051 2717908992 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 222298228 301989888 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 222298228 301989888 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (222298228 + 301989888*m) ↔ P (1173602 + 1594323*m) := form_run hp 222298228 25 11 1173602 2 301989888 1594323 m r13.1 r13.2 (by norm_num) (by norm_num)
  have up6 : P (2000684051 + 2717908992*m) ↔ P (285184682 + 387420489*m) := form_run hp 2000684051 25 14 285184682 4 2717908992 387420489 m r14.1 r14.2 (by norm_num) (by norm_num)
  have t6 : P (285184682 + 387420489*m) ↔ P (1173602 + 1594323*m) := up6.symm.trans (q6.symm.trans lo6)
  have q7 : P (166723732 + 226492416*m) ↔ P (1500513587 + 2038431744*m) := by
    rw [← nine 166723732 226492416 1500513587 2038431744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 166723732 226492416 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 166723732 226492416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (166723732 + 226492416*m) ↔ P (1173602 + 1594323*m) := form_run hp 166723732 23 10 1173602 3 226492416 1594323 m r15.1 r15.2 (by norm_num) (by norm_num)
  have up7 : P (1500513587 + 2038431744*m) ↔ P (95061595 + 129140163*m) := form_run hp 1500513587 23 12 95061595 5 2038431744 129140163 m r16.1 r16.2 (by norm_num) (by norm_num)
  have t7 : P (1173602 + 1594323*m) ↔ P (95061595 + 129140163*m) := lo7.symm.trans (q7.trans up7)
  have q8 : P (422019442 + 573308928*m) ↔ P (3798174977 + 5159780352*m) := by
    rw [← nine 422019442 573308928 3798174977 5159780352 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 422019442 573308928 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 422019442 573308928 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo8 : P (422019442 + 573308928*m) ↔ P (95061595 + 129140163*m) := form_run hp 422019442 18 10 95061595 7 573308928 129140163 m r17.1 r17.2 (by norm_num) (by norm_num)
  have up8 : P (3798174977 + 5159780352*m) ↔ P (855554332 + 1162261467*m) := form_run hp 3798174977 18 10 855554332 9 5159780352 1162261467 m r18.1 r18.2 (by norm_num) (by norm_num)
  have t8 : P (95061595 + 129140163*m) ↔ P (855554332 + 1162261467*m) := lo8.symm.trans (q8.trans up8)
  have q9 : P (105504859 + 143327232*m) ↔ P (949543730 + 1289945088*m) := by
    rw [← nine 105504859 143327232 949543730 1289945088 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 105504859 143327232 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 105504859 143327232 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo9 : P (105504859 + 143327232*m) ↔ P (855554332 + 1162261467*m) := form_run hp 105504859 16 12 855554332 7 143327232 1162261467 m r19.1 r19.2 (by norm_num) (by norm_num)
  have up9 : P (949543730 + 1289945088*m) ↔ P (95061593 + 129140163*m) := form_run hp 949543730 16 8 95061593 9 1289945088 129140163 m r20.1 r20.2 (by norm_num) (by norm_num)
  have t9 : P (855554332 + 1162261467*m) ↔ P (95061593 + 129140163*m) := lo9.symm.trans (q9.trans up9)
  have q10 : P (666894907 + 905969664*m) ↔ P (6002054162 + 8153726976*m) := by
    rw [← nine 666894907 905969664 6002054162 8153726976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 666894907 905969664 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 666894907 905969664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo10 : P (666894907 + 905969664*m) ↔ P (130400 + 177147*m) := form_run hp 666894907 25 8 130400 3 905969664 177147 m r21.1 r21.2 (by norm_num) (by norm_num)
  have up10 : P (6002054162 + 8153726976*m) ↔ P (95061593 + 129140163*m) := form_run hp 6002054162 25 12 95061593 5 8153726976 129140163 m r22.1 r22.2 (by norm_num) (by norm_num)
  have t10 : P (95061593 + 129140163*m) ↔ P (130400 + 177147*m) := up10.symm.trans (q10.symm.trans lo10)
  have q11 : P (3907531 + 5308416*m) ↔ P (35167778 + 47775744*m) := by
    rw [← nine 3907531 5308416 35167778 47775744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 3907531 5308416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 3907531 5308416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo11 : P (3907531 + 5308416*m) ↔ P (130400 + 177147*m) := form_run hp 3907531 16 7 130400 4 5308416 177147 m r23.1 r23.2 (by norm_num) (by norm_num)
  have up11 : P (35167778 + 47775744*m) ↔ P (1173584 + 1594323*m) := form_run hp 35167778 16 7 1173584 6 47775744 1594323 m r24.1 r24.2 (by norm_num) (by norm_num)
  have t11 : P (130400 + 177147*m) ↔ P (1173584 + 1594323*m) := lo11.symm.trans (q11.trans up11)
  have q12 : P (10420084 + 14155776*m) ↔ P (93780755 + 127401984*m) := by
    rw [← nine 10420084 14155776 93780755 127401984 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 10420084 14155776 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 10420084 14155776 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo12 : P (10420084 + 14155776*m) ↔ P (391196 + 531441*m) := form_run hp 10420084 19 9 391196 3 14155776 531441 m r25.1 r25.2 (by norm_num) (by norm_num)
  have up12 : P (93780755 + 127401984*m) ↔ P (1173584 + 1594323*m) := form_run hp 93780755 19 8 1173584 5 127401984 1594323 m r26.1 r26.2 (by norm_num) (by norm_num)
  have t12 : P (1173584 + 1594323*m) ↔ P (391196 + 531441*m) := up12.symm.trans (q12.symm.trans lo12)
  have q13 : P (20840212 + 28311552*m) ↔ P (187561907 + 254803968*m) := by
    rw [← nine 20840212 28311552 187561907 254803968 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 20840212 28311552 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 20840212 28311552 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo13 : P (20840212 + 28311552*m) ↔ P (1173599 + 1594323*m) := form_run hp 20840212 20 10 1173599 3 28311552 1594323 m r27.1 r27.2 (by norm_num) (by norm_num)
  have up13 : P (187561907 + 254803968*m) ↔ P (391196 + 531441*m) := form_run hp 187561907 20 7 391196 5 254803968 531441 m r28.1 r28.2 (by norm_num) (by norm_num)
  have t13 : P (391196 + 531441*m) ↔ P (1173599 + 1594323*m) := up13.symm.trans (q13.symm.trans lo13)
  have q14 : P (889192459 + 1207959552*m) ↔ P (8002732130 + 10871635968*m) := by
    rw [← nine 889192459 1207959552 8002732130 10871635968 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 889192459 1207959552 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 889192459 1207959552 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo14 : P (889192459 + 1207959552*m) ↔ P (1173599 + 1594323*m) := form_run hp 889192459 27 11 1173599 2 1207959552 1594323 m r29.1 r29.2 (by norm_num) (by norm_num)
  have up14 : P (8002732130 + 10871635968*m) ↔ P (31687172 + 43046721*m) := form_run hp 8002732130 27 12 31687172 4 10871635968 43046721 m r30.1 r30.2 (by norm_num) (by norm_num)
  have t14 : P (1173599 + 1594323*m) ↔ P (31687172 + 43046721*m) := lo14.symm.trans (q14.trans up14)
  rw [nine 889192468 1207959552 8002732211 10871635968 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (t8.trans (t9.trans (t10.trans (t11.trans (t12.trans (t13.trans (t14.trans (s9.symm)))))))))))))))
end c72_53

/-! ### Class n = 71 mod 72  (B = 1191182356 + 1207959552 m), 2 helpers -/
namespace c72_71
theorem r31 : shortcutStep^[27] 1191182356 = 524060 ∧ oddc 27 1191182356 = 10 := by decide
theorem r32 : shortcutStep^[27] 10720641203 = 4716539 ∧ oddc 27 10720641203 = 10 := by decide
theorem r33 : shortcutStep^[20] 9306091 = 4716530 ∧ oddc 20 9306091 = 12 := by decide
theorem r34 : shortcutStep^[20] 83754818 = 524060 ∧ oddc 20 83754818 = 8 := by decide
theorem r35 : shortcutStep^[22] 37224370 = 4716539 ∧ oddc 22 37224370 = 12 := by decide
theorem r36 : shortcutStep^[22] 335019329 = 4716530 ∧ oddc 22 335019329 = 10 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (1191182356 + 1207959552*m)) :
    P (1191182356 + 1207959552*m) ↔ P (9*(1191182356 + 1207959552*m) - 1) := by
  have hB : Bottom (1191182356 + 1207959552*m) := Or.inl ((mod_fact 1191182356 1207959552 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (1191182356 + 1207959552*m) ↔ P (524060 + 531441*m) := form_run hp 1191182356 27 10 524060 2 1207959552 531441 m r31.1 r31.2 (by norm_num) (by norm_num)
  have s9 : P (10720641203 + 10871635968*m) ↔ P (4716539 + 4782969*m) := form_run hp 10720641203 27 10 4716539 4 10871635968 4782969 m r32.1 r32.2 (by norm_num) (by norm_num)
  have q1 : P (9306091 + 9437184*m) ↔ P (83754818 + 84934656*m) := by
    rw [← nine 9306091 9437184 83754818 84934656 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 9306091 9437184 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 9306091 9437184 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (9306091 + 9437184*m) ↔ P (4716530 + 4782969*m) := form_run hp 9306091 20 12 4716530 2 9437184 4782969 m r33.1 r33.2 (by norm_num) (by norm_num)
  have up1 : P (83754818 + 84934656*m) ↔ P (524060 + 531441*m) := form_run hp 83754818 20 8 524060 4 84934656 531441 m r34.1 r34.2 (by norm_num) (by norm_num)
  have t1 : P (524060 + 531441*m) ↔ P (4716530 + 4782969*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (37224370 + 37748736*m) ↔ P (335019329 + 339738624*m) := by
    rw [← nine 37224370 37748736 335019329 339738624 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 37224370 37748736 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 37224370 37748736 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (37224370 + 37748736*m) ↔ P (4716539 + 4782969*m) := form_run hp 37224370 22 12 4716539 2 37748736 4782969 m r35.1 r35.2 (by norm_num) (by norm_num)
  have up2 : P (335019329 + 339738624*m) ↔ P (4716530 + 4782969*m) := form_run hp 335019329 22 10 4716530 4 339738624 4782969 m r36.1 r36.2 (by norm_num) (by norm_num)
  have t2 : P (4716530 + 4782969*m) ↔ P (4716539 + 4782969*m) := up2.symm.trans (q2.symm.trans lo2)
  rw [nine 1191182356 1207959552 10720641203 10871635968 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c72_71

/-! ### Class n = 89 mod 144  (B = 1493172244 + 2415919104 m), 5 helpers -/
namespace c144_89
theorem r37 : shortcutStep^[28] 1493172244 = 2956142 ∧ oddc 28 1493172244 = 12 := by decide
theorem r38 : shortcutStep^[28] 13438550195 = 8868422 ∧ oddc 28 13438550195 = 11 := by decide
theorem r39 : shortcutStep^[23] 139984939 = 2956142 ∧ oddc 23 139984939 = 11 := by decide
theorem r40 : shortcutStep^[23] 1259864450 = 79815821 ∧ oddc 23 1259864450 = 12 := by decide
theorem r41 : shortcutStep^[26] 373293172 = 985382 ∧ oddc 26 373293172 = 11 := by decide
theorem r42 : shortcutStep^[26] 3359638547 = 79815821 ∧ oddc 26 3359638547 = 13 := by decide
theorem r43 : shortcutStep^[22] 23330827 = 109487 ∧ oddc 22 23330827 = 9 := by decide
theorem r44 : shortcutStep^[22] 209977442 = 985382 ∧ oddc 22 209977442 = 9 := by decide
theorem r45 : shortcutStep^[21] 11665387 = 2956136 ∧ oddc 21 11665387 = 12 := by decide
theorem r46 : shortcutStep^[21] 104988482 = 109487 ∧ oddc 21 104988482 = 7 := by decide
theorem r47 : shortcutStep^[23] 46661554 = 8868422 ∧ oddc 23 46661554 = 13 := by decide
theorem r48 : shortcutStep^[23] 419953985 = 2956136 ∧ oddc 23 419953985 = 10 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (1493172244 + 2415919104*m)) :
    P (1493172244 + 2415919104*m) ↔ P (9*(1493172244 + 2415919104*m) - 1) := by
  have hB : Bottom (1493172244 + 2415919104*m) := Or.inl ((mod_fact 1493172244 2415919104 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (1493172244 + 2415919104*m) ↔ P (2956142 + 4782969*m) := form_run hp 1493172244 28 12 2956142 2 2415919104 4782969 m r37.1 r37.2 (by norm_num) (by norm_num)
  have s9 : P (13438550195 + 21743271936*m) ↔ P (8868422 + 14348907*m) := form_run hp 13438550195 28 11 8868422 4 21743271936 14348907 m r38.1 r38.2 (by norm_num) (by norm_num)
  have q1 : P (139984939 + 226492416*m) ↔ P (1259864450 + 2038431744*m) := by
    rw [← nine 139984939 226492416 1259864450 2038431744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 139984939 226492416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 139984939 226492416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (139984939 + 226492416*m) ↔ P (2956142 + 4782969*m) := form_run hp 139984939 23 11 2956142 3 226492416 4782969 m r39.1 r39.2 (by norm_num) (by norm_num)
  have up1 : P (1259864450 + 2038431744*m) ↔ P (79815821 + 129140163*m) := form_run hp 1259864450 23 12 79815821 5 2038431744 129140163 m r40.1 r40.2 (by norm_num) (by norm_num)
  have t1 : P (2956142 + 4782969*m) ↔ P (79815821 + 129140163*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (373293172 + 603979776*m) ↔ P (3359638547 + 5435817984*m) := by
    rw [← nine 373293172 603979776 3359638547 5435817984 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 373293172 603979776 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 373293172 603979776 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (373293172 + 603979776*m) ↔ P (985382 + 1594323*m) := form_run hp 373293172 26 11 985382 2 603979776 1594323 m r41.1 r41.2 (by norm_num) (by norm_num)
  have up2 : P (3359638547 + 5435817984*m) ↔ P (79815821 + 129140163*m) := form_run hp 3359638547 26 13 79815821 4 5435817984 129140163 m r42.1 r42.2 (by norm_num) (by norm_num)
  have t2 : P (79815821 + 129140163*m) ↔ P (985382 + 1594323*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (23330827 + 37748736*m) ↔ P (209977442 + 339738624*m) := by
    rw [← nine 23330827 37748736 209977442 339738624 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 23330827 37748736 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 23330827 37748736 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (23330827 + 37748736*m) ↔ P (109487 + 177147*m) := form_run hp 23330827 22 9 109487 2 37748736 177147 m r43.1 r43.2 (by norm_num) (by norm_num)
  have up3 : P (209977442 + 339738624*m) ↔ P (985382 + 1594323*m) := form_run hp 209977442 22 9 985382 4 339738624 1594323 m r44.1 r44.2 (by norm_num) (by norm_num)
  have t3 : P (985382 + 1594323*m) ↔ P (109487 + 177147*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (11665387 + 18874368*m) ↔ P (104988482 + 169869312*m) := by
    rw [← nine 11665387 18874368 104988482 169869312 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 11665387 18874368 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 11665387 18874368 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (11665387 + 18874368*m) ↔ P (2956136 + 4782969*m) := form_run hp 11665387 21 12 2956136 2 18874368 4782969 m r45.1 r45.2 (by norm_num) (by norm_num)
  have up4 : P (104988482 + 169869312*m) ↔ P (109487 + 177147*m) := form_run hp 104988482 21 7 109487 4 169869312 177147 m r46.1 r46.2 (by norm_num) (by norm_num)
  have t4 : P (109487 + 177147*m) ↔ P (2956136 + 4782969*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (46661554 + 75497472*m) ↔ P (419953985 + 679477248*m) := by
    rw [← nine 46661554 75497472 419953985 679477248 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 46661554 75497472 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 46661554 75497472 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (46661554 + 75497472*m) ↔ P (8868422 + 14348907*m) := form_run hp 46661554 23 13 8868422 2 75497472 14348907 m r47.1 r47.2 (by norm_num) (by norm_num)
  have up5 : P (419953985 + 679477248*m) ↔ P (2956136 + 4782969*m) := form_run hp 419953985 23 10 2956136 4 679477248 4782969 m r48.1 r48.2 (by norm_num) (by norm_num)
  have t5 : P (2956136 + 4782969*m) ↔ P (8868422 + 14348907*m) := up5.symm.trans (q5.symm.trans lo5)
  rw [nine 1493172244 2415919104 13438550195 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (s9.symm))))))
end c144_89

/-! ### Class n = 107 mod 144  (B = 1795162132 + 2415919104 m), 9 helpers -/
namespace c144_107
theorem r49 : shortcutStep^[28] 1795162132 = 1184671 ∧ oddc 28 1795162132 = 11 := by decide
theorem r50 : shortcutStep^[28] 16156459187 = 31986107 ∧ oddc 28 16156459187 = 12 := by decide
theorem r51 : shortcutStep^[23] 168296491 = 1184671 ∧ oddc 23 168296491 = 10 := by decide
theorem r52 : shortcutStep^[23] 1514668418 = 287875025 ∧ oddc 23 1514668418 = 13 := by decide
theorem r53 : shortcutStep^[26] 448790644 = 1184672 ∧ oddc 26 448790644 = 11 := by decide
theorem r54 : shortcutStep^[26] 4039115795 = 287875025 ∧ oddc 26 4039115795 = 14 := by decide
theorem r55 : shortcutStep^[22] 28049428 = 43877 ∧ oddc 22 28049428 = 8 := by decide
theorem r56 : shortcutStep^[22] 252444851 = 1184672 ∧ oddc 22 252444851 = 9 := by decide
theorem r57 : shortcutStep^[17] 7888843 = 43877 ∧ oddc 17 7888843 = 6 := by decide
theorem r58 : shortcutStep^[17] 70999586 = 1184663 ∧ oddc 17 70999586 = 7 := by decide
theorem r59 : shortcutStep^[20] 21036916 = 3553996 ∧ oddc 20 21036916 = 11 := by decide
theorem r60 : shortcutStep^[20] 189332243 = 1184663 ∧ oddc 20 189332243 = 8 := by decide
theorem r61 : shortcutStep^[21] 42073876 = 131630 ∧ oddc 21 42073876 = 8 := by decide
theorem r62 : shortcutStep^[21] 378664883 = 3553996 ∧ oddc 21 378664883 = 9 := by decide
theorem r63 : shortcutStep^[21] 14024683 = 1184669 ∧ oddc 21 14024683 = 11 := by decide
theorem r64 : shortcutStep^[21] 126222146 = 131630 ∧ oddc 21 126222146 = 7 := by decide
theorem r65 : shortcutStep^[23] 56098738 = 3554012 ∧ oddc 23 56098738 = 12 := by decide
theorem r66 : shortcutStep^[23] 504888641 = 1184669 ∧ oddc 23 504888641 = 9 := by decide
theorem r67 : shortcutStep^[28] 1795162123 = 3554012 ∧ oddc 28 1795162123 = 12 := by decide
theorem r68 : shortcutStep^[28] 16156459106 = 31986107 ∧ oddc 28 16156459106 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (1795162132 + 2415919104*m)) :
    P (1795162132 + 2415919104*m) ↔ P (9*(1795162132 + 2415919104*m) - 1) := by
  have hB : Bottom (1795162132 + 2415919104*m) := Or.inl ((mod_fact 1795162132 2415919104 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (1795162132 + 2415919104*m) ↔ P (1184671 + 1594323*m) := form_run hp 1795162132 28 11 1184671 2 2415919104 1594323 m r49.1 r49.2 (by norm_num) (by norm_num)
  have s9 : P (16156459187 + 21743271936*m) ↔ P (31986107 + 43046721*m) := form_run hp 16156459187 28 12 31986107 4 21743271936 43046721 m r50.1 r50.2 (by norm_num) (by norm_num)
  have q1 : P (168296491 + 226492416*m) ↔ P (1514668418 + 2038431744*m) := by
    rw [← nine 168296491 226492416 1514668418 2038431744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 168296491 226492416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 168296491 226492416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (168296491 + 226492416*m) ↔ P (1184671 + 1594323*m) := form_run hp 168296491 23 10 1184671 3 226492416 1594323 m r51.1 r51.2 (by norm_num) (by norm_num)
  have up1 : P (1514668418 + 2038431744*m) ↔ P (287875025 + 387420489*m) := form_run hp 1514668418 23 13 287875025 5 2038431744 387420489 m r52.1 r52.2 (by norm_num) (by norm_num)
  have t1 : P (1184671 + 1594323*m) ↔ P (287875025 + 387420489*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (448790644 + 603979776*m) ↔ P (4039115795 + 5435817984*m) := by
    rw [← nine 448790644 603979776 4039115795 5435817984 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 448790644 603979776 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 448790644 603979776 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (448790644 + 603979776*m) ↔ P (1184672 + 1594323*m) := form_run hp 448790644 26 11 1184672 2 603979776 1594323 m r53.1 r53.2 (by norm_num) (by norm_num)
  have up2 : P (4039115795 + 5435817984*m) ↔ P (287875025 + 387420489*m) := form_run hp 4039115795 26 14 287875025 4 5435817984 387420489 m r54.1 r54.2 (by norm_num) (by norm_num)
  have t2 : P (287875025 + 387420489*m) ↔ P (1184672 + 1594323*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (28049428 + 37748736*m) ↔ P (252444851 + 339738624*m) := by
    rw [← nine 28049428 37748736 252444851 339738624 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 28049428 37748736 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 28049428 37748736 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (28049428 + 37748736*m) ↔ P (43877 + 59049*m) := form_run hp 28049428 22 8 43877 2 37748736 59049 m r55.1 r55.2 (by norm_num) (by norm_num)
  have up3 : P (252444851 + 339738624*m) ↔ P (1184672 + 1594323*m) := form_run hp 252444851 22 9 1184672 4 339738624 1594323 m r56.1 r56.2 (by norm_num) (by norm_num)
  have t3 : P (1184672 + 1594323*m) ↔ P (43877 + 59049*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (7888843 + 10616832*m) ↔ P (70999586 + 95551488*m) := by
    rw [← nine 7888843 10616832 70999586 95551488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 7888843 10616832 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 7888843 10616832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (7888843 + 10616832*m) ↔ P (43877 + 59049*m) := form_run hp 7888843 17 6 43877 4 10616832 59049 m r57.1 r57.2 (by norm_num) (by norm_num)
  have up4 : P (70999586 + 95551488*m) ↔ P (1184663 + 1594323*m) := form_run hp 70999586 17 7 1184663 6 95551488 1594323 m r58.1 r58.2 (by norm_num) (by norm_num)
  have t4 : P (43877 + 59049*m) ↔ P (1184663 + 1594323*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (21036916 + 28311552*m) ↔ P (189332243 + 254803968*m) := by
    rw [← nine 21036916 28311552 189332243 254803968 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 21036916 28311552 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 21036916 28311552 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (21036916 + 28311552*m) ↔ P (3553996 + 4782969*m) := form_run hp 21036916 20 11 3553996 3 28311552 4782969 m r59.1 r59.2 (by norm_num) (by norm_num)
  have up5 : P (189332243 + 254803968*m) ↔ P (1184663 + 1594323*m) := form_run hp 189332243 20 8 1184663 5 254803968 1594323 m r60.1 r60.2 (by norm_num) (by norm_num)
  have t5 : P (1184663 + 1594323*m) ↔ P (3553996 + 4782969*m) := up5.symm.trans (q5.symm.trans lo5)
  have q6 : P (42073876 + 56623104*m) ↔ P (378664883 + 509607936*m) := by
    rw [← nine 42073876 56623104 378664883 509607936 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 42073876 56623104 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 42073876 56623104 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (42073876 + 56623104*m) ↔ P (131630 + 177147*m) := form_run hp 42073876 21 8 131630 3 56623104 177147 m r61.1 r61.2 (by norm_num) (by norm_num)
  have up6 : P (378664883 + 509607936*m) ↔ P (3553996 + 4782969*m) := form_run hp 378664883 21 9 3553996 5 509607936 4782969 m r62.1 r62.2 (by norm_num) (by norm_num)
  have t6 : P (3553996 + 4782969*m) ↔ P (131630 + 177147*m) := up6.symm.trans (q6.symm.trans lo6)
  have q7 : P (14024683 + 18874368*m) ↔ P (126222146 + 169869312*m) := by
    rw [← nine 14024683 18874368 126222146 169869312 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 14024683 18874368 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 14024683 18874368 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (14024683 + 18874368*m) ↔ P (1184669 + 1594323*m) := form_run hp 14024683 21 11 1184669 2 18874368 1594323 m r63.1 r63.2 (by norm_num) (by norm_num)
  have up7 : P (126222146 + 169869312*m) ↔ P (131630 + 177147*m) := form_run hp 126222146 21 7 131630 4 169869312 177147 m r64.1 r64.2 (by norm_num) (by norm_num)
  have t7 : P (131630 + 177147*m) ↔ P (1184669 + 1594323*m) := up7.symm.trans (q7.symm.trans lo7)
  have q8 : P (56098738 + 75497472*m) ↔ P (504888641 + 679477248*m) := by
    rw [← nine 56098738 75497472 504888641 679477248 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 56098738 75497472 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 56098738 75497472 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo8 : P (56098738 + 75497472*m) ↔ P (3554012 + 4782969*m) := form_run hp 56098738 23 12 3554012 2 75497472 4782969 m r65.1 r65.2 (by norm_num) (by norm_num)
  have up8 : P (504888641 + 679477248*m) ↔ P (1184669 + 1594323*m) := form_run hp 504888641 23 9 1184669 4 679477248 1594323 m r66.1 r66.2 (by norm_num) (by norm_num)
  have t8 : P (1184669 + 1594323*m) ↔ P (3554012 + 4782969*m) := up8.symm.trans (q8.symm.trans lo8)
  have q9 : P (1795162123 + 2415919104*m) ↔ P (16156459106 + 21743271936*m) := by
    rw [← nine 1795162123 2415919104 16156459106 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1795162123 2415919104 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1795162123 2415919104 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo9 : P (1795162123 + 2415919104*m) ↔ P (3554012 + 4782969*m) := form_run hp 1795162123 28 12 3554012 2 2415919104 4782969 m r67.1 r67.2 (by norm_num) (by norm_num)
  have up9 : P (16156459106 + 21743271936*m) ↔ P (31986107 + 43046721*m) := form_run hp 16156459106 28 12 31986107 4 21743271936 43046721 m r68.1 r68.2 (by norm_num) (by norm_num)
  have t9 : P (3554012 + 4782969*m) ↔ P (31986107 + 43046721*m) := lo9.symm.trans (q9.trans up9)
  rw [nine 1795162132 2415919104 16156459187 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (t8.trans (t9.trans (s9.symm))))))))))
end c144_107

/-! ### Class n = 17 mod 576  (B = 285212692 + 9663676416 m), 7 helpers -/
namespace c576_17
theorem r69 : shortcutStep^[30] 285212692 = 423494 ∧ oddc 30 285212692 = 13 := by decide
theorem r70 : shortcutStep^[30] 2566914227 = 3811430 ∧ oddc 30 2566914227 = 13 := by decide
theorem r71 : shortcutStep^[29] 142606450 = 423494 ∧ oddc 29 142606450 = 13 := by decide
theorem r72 : shortcutStep^[29] 1283458049 = 11434297 ∧ oddc 29 1283458049 = 14 := by decide
theorem r73 : shortcutStep^[29] 142606459 = 11434297 ∧ oddc 29 142606459 = 16 := by decide
theorem r74 : shortcutStep^[29] 1283458130 = 3811432 ∧ oddc 29 1283458130 = 13 := by decide
theorem r75 : shortcutStep^[11] 96368050 = 3811432 ∧ oddc 11 96368050 = 4 := by decide
theorem r76 : shortcutStep^[11] 867312449 = 11434295 ∧ oddc 11 867312449 = 3 := by decide
theorem r77 : shortcutStep^[16] 114213979 = 102908651 ∧ oddc 16 114213979 = 10 := by decide
theorem r78 : shortcutStep^[16] 1027925810 = 11434295 ∧ oddc 16 1027925810 = 6 := by decide
theorem r79 : shortcutStep^[27] 35651611 = 102908651 ∧ oddc 27 35651611 = 18 := by decide
theorem r80 : shortcutStep^[27] 320864498 = 926177824 ∧ oddc 27 320864498 = 18 := by decide
theorem r81 : shortcutStep^[24] 120324187 = 926177824 ∧ oddc 24 120324187 = 17 := by decide
theorem r82 : shortcutStep^[24] 1082917682 = 1270478 ∧ oddc 24 1082917682 = 9 := by decide
theorem r83 : shortcutStep^[30] 285212683 = 1270478 ∧ oddc 30 285212683 = 14 := by decide
theorem r84 : shortcutStep^[30] 2566914146 = 3811430 ∧ oddc 30 2566914146 = 13 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (285212692 + 9663676416*m)) :
    P (285212692 + 9663676416*m) ↔ P (9*(285212692 + 9663676416*m) - 1) := by
  have hB : Bottom (285212692 + 9663676416*m) := Or.inl ((mod_fact 285212692 9663676416 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (285212692 + 9663676416*m) ↔ P (423494 + 14348907*m) := form_run hp 285212692 30 13 423494 2 9663676416 14348907 m r69.1 r69.2 (by norm_num) (by norm_num)
  have s9 : P (2566914227 + 86973087744*m) ↔ P (3811430 + 129140163*m) := form_run hp 2566914227 30 13 3811430 4 86973087744 129140163 m r70.1 r70.2 (by norm_num) (by norm_num)
  have q1 : P (142606450 + 4831838208*m) ↔ P (1283458049 + 43486543872*m) := by
    rw [← nine 142606450 4831838208 1283458049 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 142606450 4831838208 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 142606450 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (142606450 + 4831838208*m) ↔ P (423494 + 14348907*m) := form_run hp 142606450 29 13 423494 2 4831838208 14348907 m r71.1 r71.2 (by norm_num) (by norm_num)
  have up1 : P (1283458049 + 43486543872*m) ↔ P (11434297 + 387420489*m) := form_run hp 1283458049 29 14 11434297 4 43486543872 387420489 m r72.1 r72.2 (by norm_num) (by norm_num)
  have t1 : P (423494 + 14348907*m) ↔ P (11434297 + 387420489*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (142606459 + 4831838208*m) ↔ P (1283458130 + 43486543872*m) := by
    rw [← nine 142606459 4831838208 1283458130 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 142606459 4831838208 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 142606459 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (142606459 + 4831838208*m) ↔ P (11434297 + 387420489*m) := form_run hp 142606459 29 16 11434297 2 4831838208 387420489 m r73.1 r73.2 (by norm_num) (by norm_num)
  have up2 : P (1283458130 + 43486543872*m) ↔ P (3811432 + 129140163*m) := form_run hp 1283458130 29 13 3811432 4 43486543872 129140163 m r74.1 r74.2 (by norm_num) (by norm_num)
  have t2 : P (11434297 + 387420489*m) ↔ P (3811432 + 129140163*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (96368050 + 3265173504*m) ↔ P (867312449 + 29386561536*m) := by
    rw [← nine 96368050 3265173504 867312449 29386561536 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 96368050 3265173504 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 96368050 3265173504 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (96368050 + 3265173504*m) ↔ P (3811432 + 129140163*m) := form_run hp 96368050 11 4 3811432 13 3265173504 129140163 m r75.1 r75.2 (by norm_num) (by norm_num)
  have up3 : P (867312449 + 29386561536*m) ↔ P (11434295 + 387420489*m) := form_run hp 867312449 11 3 11434295 15 29386561536 387420489 m r76.1 r76.2 (by norm_num) (by norm_num)
  have t3 : P (3811432 + 129140163*m) ↔ P (11434295 + 387420489*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (114213979 + 3869835264*m) ↔ P (1027925810 + 34828517376*m) := by
    rw [← nine 114213979 3869835264 1027925810 34828517376 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 114213979 3869835264 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 114213979 3869835264 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (114213979 + 3869835264*m) ↔ P (102908651 + 3486784401*m) := form_run hp 114213979 16 10 102908651 10 3869835264 3486784401 m r77.1 r77.2 (by norm_num) (by norm_num)
  have up4 : P (1027925810 + 34828517376*m) ↔ P (11434295 + 387420489*m) := form_run hp 1027925810 16 6 11434295 12 34828517376 387420489 m r78.1 r78.2 (by norm_num) (by norm_num)
  have t4 : P (11434295 + 387420489*m) ↔ P (102908651 + 3486784401*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (35651611 + 1207959552*m) ↔ P (320864498 + 10871635968*m) := by
    rw [← nine 35651611 1207959552 320864498 10871635968 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 35651611 1207959552 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 35651611 1207959552 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (35651611 + 1207959552*m) ↔ P (102908651 + 3486784401*m) := form_run hp 35651611 27 18 102908651 2 1207959552 3486784401 m r79.1 r79.2 (by norm_num) (by norm_num)
  have up5 : P (320864498 + 10871635968*m) ↔ P (926177824 + 31381059609*m) := form_run hp 320864498 27 18 926177824 4 10871635968 31381059609 m r80.1 r80.2 (by norm_num) (by norm_num)
  have t5 : P (102908651 + 3486784401*m) ↔ P (926177824 + 31381059609*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (120324187 + 4076863488*m) ↔ P (1082917682 + 36691771392*m) := by
    rw [← nine 120324187 4076863488 1082917682 36691771392 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 120324187 4076863488 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 120324187 4076863488 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (120324187 + 4076863488*m) ↔ P (926177824 + 31381059609*m) := form_run hp 120324187 24 17 926177824 5 4076863488 31381059609 m r81.1 r81.2 (by norm_num) (by norm_num)
  have up6 : P (1082917682 + 36691771392*m) ↔ P (1270478 + 43046721*m) := form_run hp 1082917682 24 9 1270478 7 36691771392 43046721 m r82.1 r82.2 (by norm_num) (by norm_num)
  have t6 : P (926177824 + 31381059609*m) ↔ P (1270478 + 43046721*m) := lo6.symm.trans (q6.trans up6)
  have q7 : P (285212683 + 9663676416*m) ↔ P (2566914146 + 86973087744*m) := by
    rw [← nine 285212683 9663676416 2566914146 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 285212683 9663676416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 285212683 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (285212683 + 9663676416*m) ↔ P (1270478 + 43046721*m) := form_run hp 285212683 30 14 1270478 2 9663676416 43046721 m r83.1 r83.2 (by norm_num) (by norm_num)
  have up7 : P (2566914146 + 86973087744*m) ↔ P (3811430 + 129140163*m) := form_run hp 2566914146 30 13 3811430 4 86973087744 129140163 m r84.1 r84.2 (by norm_num) (by norm_num)
  have t7 : P (1270478 + 43046721*m) ↔ P (3811430 + 129140163*m) := lo7.symm.trans (q7.trans up7)
  rw [nine 285212692 9663676416 2566914227 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (s9.symm))))))))
end c576_17

/-! ### Class n = 35 mod 576  (B = 587202580 + 9663676416 m), 5 helpers -/
namespace c576_35
theorem r85 : shortcutStep^[30] 587202580 = 871897 ∧ oddc 30 587202580 = 13 := by decide
theorem r86 : shortcutStep^[30] 5284823219 = 2615687 ∧ oddc 30 5284823219 = 12 := by decide
theorem r87 : shortcutStep^[28] 440402059 = 23541185 ∧ oddc 28 440402059 = 15 := by decide
theorem r88 : shortcutStep^[28] 3963618530 = 871897 ∧ oddc 28 3963618530 = 10 := by decide
theorem r89 : shortcutStep^[16] 235146331 = 211870664 ∧ oddc 16 235146331 = 10 := by decide
theorem r90 : shortcutStep^[16] 2116316978 = 23541185 ∧ oddc 16 2116316978 = 6 := by decide
theorem r91 : shortcutStep^[27] 73400347 = 211870664 ∧ oddc 27 73400347 = 18 := by decide
theorem r92 : shortcutStep^[27] 660603122 = 635611979 ∧ oddc 27 660603122 = 17 := by decide
theorem r93 : shortcutStep^[24] 247726171 = 635611979 ∧ oddc 24 247726171 = 16 := by decide
theorem r94 : shortcutStep^[24] 2229535538 = 7847063 ∧ oddc 24 2229535538 = 10 := by decide
theorem r95 : shortcutStep^[30] 587202571 = 7847063 ∧ oddc 30 587202571 = 15 := by decide
theorem r96 : shortcutStep^[30] 5284823138 = 2615687 ∧ oddc 30 5284823138 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (587202580 + 9663676416*m)) :
    P (587202580 + 9663676416*m) ↔ P (9*(587202580 + 9663676416*m) - 1) := by
  have hB : Bottom (587202580 + 9663676416*m) := Or.inl ((mod_fact 587202580 9663676416 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (587202580 + 9663676416*m) ↔ P (871897 + 14348907*m) := form_run hp 587202580 30 13 871897 2 9663676416 14348907 m r85.1 r85.2 (by norm_num) (by norm_num)
  have s9 : P (5284823219 + 86973087744*m) ↔ P (2615687 + 43046721*m) := form_run hp 5284823219 30 12 2615687 4 86973087744 43046721 m r86.1 r86.2 (by norm_num) (by norm_num)
  have q1 : P (440402059 + 7247757312*m) ↔ P (3963618530 + 65229815808*m) := by
    rw [← nine 440402059 7247757312 3963618530 65229815808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 440402059 7247757312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 440402059 7247757312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (440402059 + 7247757312*m) ↔ P (23541185 + 387420489*m) := form_run hp 440402059 28 15 23541185 3 7247757312 387420489 m r87.1 r87.2 (by norm_num) (by norm_num)
  have up1 : P (3963618530 + 65229815808*m) ↔ P (871897 + 14348907*m) := form_run hp 3963618530 28 10 871897 5 65229815808 14348907 m r88.1 r88.2 (by norm_num) (by norm_num)
  have t1 : P (871897 + 14348907*m) ↔ P (23541185 + 387420489*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (235146331 + 3869835264*m) ↔ P (2116316978 + 34828517376*m) := by
    rw [← nine 235146331 3869835264 2116316978 34828517376 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 235146331 3869835264 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 235146331 3869835264 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (235146331 + 3869835264*m) ↔ P (211870664 + 3486784401*m) := form_run hp 235146331 16 10 211870664 10 3869835264 3486784401 m r89.1 r89.2 (by norm_num) (by norm_num)
  have up2 : P (2116316978 + 34828517376*m) ↔ P (23541185 + 387420489*m) := form_run hp 2116316978 16 6 23541185 12 34828517376 387420489 m r90.1 r90.2 (by norm_num) (by norm_num)
  have t2 : P (23541185 + 387420489*m) ↔ P (211870664 + 3486784401*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (73400347 + 1207959552*m) ↔ P (660603122 + 10871635968*m) := by
    rw [← nine 73400347 1207959552 660603122 10871635968 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 73400347 1207959552 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 73400347 1207959552 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (73400347 + 1207959552*m) ↔ P (211870664 + 3486784401*m) := form_run hp 73400347 27 18 211870664 2 1207959552 3486784401 m r91.1 r91.2 (by norm_num) (by norm_num)
  have up3 : P (660603122 + 10871635968*m) ↔ P (635611979 + 10460353203*m) := form_run hp 660603122 27 17 635611979 4 10871635968 10460353203 m r92.1 r92.2 (by norm_num) (by norm_num)
  have t3 : P (211870664 + 3486784401*m) ↔ P (635611979 + 10460353203*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (247726171 + 4076863488*m) ↔ P (2229535538 + 36691771392*m) := by
    rw [← nine 247726171 4076863488 2229535538 36691771392 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 247726171 4076863488 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 247726171 4076863488 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (247726171 + 4076863488*m) ↔ P (635611979 + 10460353203*m) := form_run hp 247726171 24 16 635611979 5 4076863488 10460353203 m r93.1 r93.2 (by norm_num) (by norm_num)
  have up4 : P (2229535538 + 36691771392*m) ↔ P (7847063 + 129140163*m) := form_run hp 2229535538 24 10 7847063 7 36691771392 129140163 m r94.1 r94.2 (by norm_num) (by norm_num)
  have t4 : P (635611979 + 10460353203*m) ↔ P (7847063 + 129140163*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (587202571 + 9663676416*m) ↔ P (5284823138 + 86973087744*m) := by
    rw [← nine 587202571 9663676416 5284823138 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 587202571 9663676416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 587202571 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (587202571 + 9663676416*m) ↔ P (7847063 + 129140163*m) := form_run hp 587202571 30 15 7847063 2 9663676416 129140163 m r95.1 r95.2 (by norm_num) (by norm_num)
  have up5 : P (5284823138 + 86973087744*m) ↔ P (2615687 + 43046721*m) := form_run hp 5284823138 30 12 2615687 4 86973087744 43046721 m r96.1 r96.2 (by norm_num) (by norm_num)
  have t5 : P (7847063 + 129140163*m) ↔ P (2615687 + 43046721*m) := lo5.symm.trans (q5.trans up5)
  rw [nine 587202580 9663676416 5284823219 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (s9.symm))))))
end c576_35

/-! ### Class n = 305 mod 576  (B = 5117050900 + 9663676416 m), 3 helpers -/
namespace c576_305
theorem r97 : shortcutStep^[30] 5117050900 = 2532649 ∧ oddc 30 5117050900 = 12 := by decide
theorem r98 : shortcutStep^[30] 46053458099 = 22793837 ∧ oddc 30 46053458099 = 12 := by decide
theorem r99 : shortcutStep^[27] 639631252 = 7597945 ∧ oddc 27 639631252 = 13 := by decide
theorem r100 : shortcutStep^[27] 5756681267 = 2532649 ∧ oddc 27 5756681267 = 10 := by decide
theorem r101 : shortcutStep^[19] 607150036 = 7597946 ∧ oddc 19 607150036 = 8 := by decide
theorem r102 : shortcutStep^[19] 5464350323 = 7597945 ∧ oddc 19 5464350323 = 6 := by decide
theorem r103 : shortcutStep^[30] 5117050891 = 7597946 ∧ oddc 30 5117050891 = 13 := by decide
theorem r104 : shortcutStep^[30] 46053458018 = 22793837 ∧ oddc 30 46053458018 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (5117050900 + 9663676416*m)) :
    P (5117050900 + 9663676416*m) ↔ P (9*(5117050900 + 9663676416*m) - 1) := by
  have hB : Bottom (5117050900 + 9663676416*m) := Or.inl ((mod_fact 5117050900 9663676416 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (5117050900 + 9663676416*m) ↔ P (2532649 + 4782969*m) := form_run hp 5117050900 30 12 2532649 2 9663676416 4782969 m r97.1 r97.2 (by norm_num) (by norm_num)
  have s9 : P (46053458099 + 86973087744*m) ↔ P (22793837 + 43046721*m) := form_run hp 46053458099 30 12 22793837 4 86973087744 43046721 m r98.1 r98.2 (by norm_num) (by norm_num)
  have q1 : P (639631252 + 1207959552*m) ↔ P (5756681267 + 10871635968*m) := by
    rw [← nine 639631252 1207959552 5756681267 10871635968 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 639631252 1207959552 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 639631252 1207959552 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (639631252 + 1207959552*m) ↔ P (7597945 + 14348907*m) := form_run hp 639631252 27 13 7597945 2 1207959552 14348907 m r99.1 r99.2 (by norm_num) (by norm_num)
  have up1 : P (5756681267 + 10871635968*m) ↔ P (2532649 + 4782969*m) := form_run hp 5756681267 27 10 2532649 4 10871635968 4782969 m r100.1 r100.2 (by norm_num) (by norm_num)
  have t1 : P (2532649 + 4782969*m) ↔ P (7597945 + 14348907*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (607150036 + 1146617856*m) ↔ P (5464350323 + 10319560704*m) := by
    rw [← nine 607150036 1146617856 5464350323 10319560704 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 607150036 1146617856 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 607150036 1146617856 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (607150036 + 1146617856*m) ↔ P (7597946 + 14348907*m) := form_run hp 607150036 19 8 7597946 7 1146617856 14348907 m r101.1 r101.2 (by norm_num) (by norm_num)
  have up2 : P (5464350323 + 10319560704*m) ↔ P (7597945 + 14348907*m) := form_run hp 5464350323 19 6 7597945 9 10319560704 14348907 m r102.1 r102.2 (by norm_num) (by norm_num)
  have t2 : P (7597945 + 14348907*m) ↔ P (7597946 + 14348907*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (5117050891 + 9663676416*m) ↔ P (46053458018 + 86973087744*m) := by
    rw [← nine 5117050891 9663676416 46053458018 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 5117050891 9663676416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 5117050891 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (5117050891 + 9663676416*m) ↔ P (7597946 + 14348907*m) := form_run hp 5117050891 30 13 7597946 2 9663676416 14348907 m r103.1 r103.2 (by norm_num) (by norm_num)
  have up3 : P (46053458018 + 86973087744*m) ↔ P (22793837 + 43046721*m) := form_run hp 46053458018 30 12 22793837 4 86973087744 43046721 m r104.1 r104.2 (by norm_num) (by norm_num)
  have t3 : P (7597946 + 14348907*m) ↔ P (22793837 + 43046721*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 5117050900 9663676416 46053458099 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c576_305

/-! ### Class n = 161 mod 1152  (B = 2701131796 + 19327352832 m), 3 helpers -/
namespace c1152_161
theorem r105 : shortcutStep^[31] 2701131796 = 2005361 ∧ oddc 31 2701131796 = 13 := by decide
theorem r106 : shortcutStep^[31] 24310186163 = 54144706 ∧ oddc 31 24310186163 = 14 := by decide
theorem r107 : shortcutStep^[20] 106831819 = 2005361 ∧ oddc 20 106831819 = 9 := by decide
theorem r108 : shortcutStep^[20] 961486370 = 6016076 ∧ oddc 20 961486370 = 8 := by decide
theorem r109 : shortcutStep^[26] 253230868 = 6016079 ∧ oddc 26 253230868 = 13 := by decide
theorem r110 : shortcutStep^[26] 2279077811 = 6016076 ∧ oddc 26 2279077811 = 11 := by decide
theorem r111 : shortcutStep^[31] 2701131787 = 6016079 ∧ oddc 31 2701131787 = 14 := by decide
theorem r112 : shortcutStep^[31] 24310186082 = 54144706 ∧ oddc 31 24310186082 = 14 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (2701131796 + 19327352832*m)) :
    P (2701131796 + 19327352832*m) ↔ P (9*(2701131796 + 19327352832*m) - 1) := by
  have hB : Bottom (2701131796 + 19327352832*m) := Or.inl ((mod_fact 2701131796 19327352832 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (2701131796 + 19327352832*m) ↔ P (2005361 + 14348907*m) := form_run hp 2701131796 31 13 2005361 2 19327352832 14348907 m r105.1 r105.2 (by norm_num) (by norm_num)
  have s9 : P (24310186163 + 173946175488*m) ↔ P (54144706 + 387420489*m) := form_run hp 24310186163 31 14 54144706 4 173946175488 387420489 m r106.1 r106.2 (by norm_num) (by norm_num)
  have q1 : P (106831819 + 764411904*m) ↔ P (961486370 + 6879707136*m) := by
    rw [← nine 106831819 764411904 961486370 6879707136 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 106831819 764411904 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 106831819 764411904 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (106831819 + 764411904*m) ↔ P (2005361 + 14348907*m) := form_run hp 106831819 20 9 2005361 6 764411904 14348907 m r107.1 r107.2 (by norm_num) (by norm_num)
  have up1 : P (961486370 + 6879707136*m) ↔ P (6016076 + 43046721*m) := form_run hp 961486370 20 8 6016076 8 6879707136 43046721 m r108.1 r108.2 (by norm_num) (by norm_num)
  have t1 : P (2005361 + 14348907*m) ↔ P (6016076 + 43046721*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (253230868 + 1811939328*m) ↔ P (2279077811 + 16307453952*m) := by
    rw [← nine 253230868 1811939328 2279077811 16307453952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 253230868 1811939328 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 253230868 1811939328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (253230868 + 1811939328*m) ↔ P (6016079 + 43046721*m) := form_run hp 253230868 26 13 6016079 3 1811939328 43046721 m r109.1 r109.2 (by norm_num) (by norm_num)
  have up2 : P (2279077811 + 16307453952*m) ↔ P (6016076 + 43046721*m) := form_run hp 2279077811 26 11 6016076 5 16307453952 43046721 m r110.1 r110.2 (by norm_num) (by norm_num)
  have t2 : P (6016076 + 43046721*m) ↔ P (6016079 + 43046721*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (2701131787 + 19327352832*m) ↔ P (24310186082 + 173946175488*m) := by
    rw [← nine 2701131787 19327352832 24310186082 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2701131787 19327352832 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2701131787 19327352832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (2701131787 + 19327352832*m) ↔ P (6016079 + 43046721*m) := form_run hp 2701131787 31 14 6016079 2 19327352832 43046721 m r111.1 r111.2 (by norm_num) (by norm_num)
  have up3 : P (24310186082 + 173946175488*m) ↔ P (54144706 + 387420489*m) := form_run hp 24310186082 31 14 54144706 4 173946175488 387420489 m r112.1 r112.2 (by norm_num) (by norm_num)
  have t3 : P (6016079 + 43046721*m) ↔ P (54144706 + 387420489*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 2701131796 19327352832 24310186163 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c1152_161

/-! ### Class n = 179 mod 1152  (B = 3003121684 + 19327352832 m), 5 helpers -/
namespace c1152_179
theorem r113 : shortcutStep^[31] 3003121684 = 2229562 ∧ oddc 31 3003121684 = 13 := by decide
theorem r114 : shortcutStep^[31] 27028095155 = 20066051 ∧ oddc 31 27028095155 = 13 := by decide
theorem r115 : shortcutStep^[29] 2252341387 = 180594461 ∧ oddc 29 2252341387 = 16 := by decide
theorem r116 : shortcutStep^[29] 20271072482 = 2229562 ∧ oddc 29 20271072482 = 10 := by decide
theorem r117 : shortcutStep^[17] 1202605147 = 541783382 ∧ oddc 17 1202605147 = 10 := by decide
theorem r118 : shortcutStep^[17] 10823446322 = 180594461 ∧ oddc 17 10823446322 = 7 := by decide
theorem r119 : shortcutStep^[28] 375390235 = 541783382 ∧ oddc 28 375390235 = 18 := by decide
theorem r120 : shortcutStep^[28] 3378512114 = 43884453779 ∧ oddc 28 3378512114 = 20 := by decide
theorem r121 : shortcutStep^[25] 1266942043 = 43884453779 ∧ oddc 25 1266942043 = 19 := by decide
theorem r122 : shortcutStep^[25] 11402478386 = 6688684 ∧ oddc 25 11402478386 = 9 := by decide
theorem r123 : shortcutStep^[31] 3003121675 = 6688684 ∧ oddc 31 3003121675 = 14 := by decide
theorem r124 : shortcutStep^[31] 27028095074 = 20066051 ∧ oddc 31 27028095074 = 13 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (3003121684 + 19327352832*m)) :
    P (3003121684 + 19327352832*m) ↔ P (9*(3003121684 + 19327352832*m) - 1) := by
  have hB : Bottom (3003121684 + 19327352832*m) := Or.inl ((mod_fact 3003121684 19327352832 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (3003121684 + 19327352832*m) ↔ P (2229562 + 14348907*m) := form_run hp 3003121684 31 13 2229562 2 19327352832 14348907 m r113.1 r113.2 (by norm_num) (by norm_num)
  have s9 : P (27028095155 + 173946175488*m) ↔ P (20066051 + 129140163*m) := form_run hp 27028095155 31 13 20066051 4 173946175488 129140163 m r114.1 r114.2 (by norm_num) (by norm_num)
  have q1 : P (2252341387 + 14495514624*m) ↔ P (20271072482 + 130459631616*m) := by
    rw [← nine 2252341387 14495514624 20271072482 130459631616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2252341387 14495514624 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2252341387 14495514624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (2252341387 + 14495514624*m) ↔ P (180594461 + 1162261467*m) := form_run hp 2252341387 29 16 180594461 3 14495514624 1162261467 m r115.1 r115.2 (by norm_num) (by norm_num)
  have up1 : P (20271072482 + 130459631616*m) ↔ P (2229562 + 14348907*m) := form_run hp 20271072482 29 10 2229562 5 130459631616 14348907 m r116.1 r116.2 (by norm_num) (by norm_num)
  have t1 : P (2229562 + 14348907*m) ↔ P (180594461 + 1162261467*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (1202605147 + 7739670528*m) ↔ P (10823446322 + 69657034752*m) := by
    rw [← nine 1202605147 7739670528 10823446322 69657034752 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1202605147 7739670528 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1202605147 7739670528 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (1202605147 + 7739670528*m) ↔ P (541783382 + 3486784401*m) := form_run hp 1202605147 17 10 541783382 10 7739670528 3486784401 m r117.1 r117.2 (by norm_num) (by norm_num)
  have up2 : P (10823446322 + 69657034752*m) ↔ P (180594461 + 1162261467*m) := form_run hp 10823446322 17 7 180594461 12 69657034752 1162261467 m r118.1 r118.2 (by norm_num) (by norm_num)
  have t2 : P (180594461 + 1162261467*m) ↔ P (541783382 + 3486784401*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (375390235 + 2415919104*m) ↔ P (3378512114 + 21743271936*m) := by
    rw [← nine 375390235 2415919104 3378512114 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 375390235 2415919104 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 375390235 2415919104 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (375390235 + 2415919104*m) ↔ P (541783382 + 3486784401*m) := form_run hp 375390235 28 18 541783382 2 2415919104 3486784401 m r119.1 r119.2 (by norm_num) (by norm_num)
  have up3 : P (3378512114 + 21743271936*m) ↔ P (43884453779 + 282429536481*m) := form_run hp 3378512114 28 20 43884453779 4 21743271936 282429536481 m r120.1 r120.2 (by norm_num) (by norm_num)
  have t3 : P (541783382 + 3486784401*m) ↔ P (43884453779 + 282429536481*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (1266942043 + 8153726976*m) ↔ P (11402478386 + 73383542784*m) := by
    rw [← nine 1266942043 8153726976 11402478386 73383542784 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1266942043 8153726976 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1266942043 8153726976 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (1266942043 + 8153726976*m) ↔ P (43884453779 + 282429536481*m) := form_run hp 1266942043 25 19 43884453779 5 8153726976 282429536481 m r121.1 r121.2 (by norm_num) (by norm_num)
  have up4 : P (11402478386 + 73383542784*m) ↔ P (6688684 + 43046721*m) := form_run hp 11402478386 25 9 6688684 7 73383542784 43046721 m r122.1 r122.2 (by norm_num) (by norm_num)
  have t4 : P (43884453779 + 282429536481*m) ↔ P (6688684 + 43046721*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (3003121675 + 19327352832*m) ↔ P (27028095074 + 173946175488*m) := by
    rw [← nine 3003121675 19327352832 27028095074 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 3003121675 19327352832 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 3003121675 19327352832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (3003121675 + 19327352832*m) ↔ P (6688684 + 43046721*m) := form_run hp 3003121675 31 14 6688684 2 19327352832 43046721 m r123.1 r123.2 (by norm_num) (by norm_num)
  have up5 : P (27028095074 + 173946175488*m) ↔ P (20066051 + 129140163*m) := form_run hp 27028095074 31 13 20066051 4 173946175488 129140163 m r124.1 r124.2 (by norm_num) (by norm_num)
  have t5 : P (6688684 + 43046721*m) ↔ P (20066051 + 129140163*m) := lo5.symm.trans (q5.trans up5)
  rw [nine 3003121684 19327352832 27028095155 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (s9.symm))))))
end c1152_179

end CollatzConjecture.ThreeRow224Height22p1
