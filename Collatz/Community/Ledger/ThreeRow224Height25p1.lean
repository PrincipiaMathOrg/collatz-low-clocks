import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 224 at the original Three wallet, exact height 25: class theorems, part 1 of 6

Generated chain certificates consumed by `ThreeRow224Height25.q224_height25`; see that file. -/

namespace CollatzConjecture.ThreeRow224Height25p1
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

/-! ### Class n = 37 mod 72  (B = 4966055956 + 9663676416 m), 2 helpers -/
namespace c72_37
theorem r1 : shortcutStep^[30] 4966055956 = 66363704 ∧ oddc 30 4966055956 = 15 := by decide
theorem r2 : shortcutStep^[30] 44694503603 = 597273263 ∧ oddc 30 44694503603 = 15 := by decide
theorem r3 : shortcutStep^[28] 3724542091 = 66363698 ∧ oddc 28 3724542091 = 14 := by decide
theorem r4 : shortcutStep^[28] 33520878818 = 66363704 ∧ oddc 28 33520878818 = 12 := by decide
theorem r5 : shortcutStep^[30] 4966055947 = 66363698 ∧ oddc 30 4966055947 = 15 := by decide
theorem r6 : shortcutStep^[30] 44694503522 = 597273263 ∧ oddc 30 44694503522 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (4966055956 + 9663676416*m)) :
    P (4966055956 + 9663676416*m) ↔ P (9*(4966055956 + 9663676416*m) - 1) := by
  have hB : Bottom (4966055956 + 9663676416*m) := Or.inl ((mod_fact 4966055956 9663676416 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (4966055956 + 9663676416*m) ↔ P (66363704 + 129140163*m) := form_run hp 4966055956 30 15 66363704 2 9663676416 129140163 m r1.1 r1.2 (by norm_num) (by norm_num)
  have s9 : P (44694503603 + 86973087744*m) ↔ P (597273263 + 1162261467*m) := form_run hp 44694503603 30 15 597273263 4 86973087744 1162261467 m r2.1 r2.2 (by norm_num) (by norm_num)
  have q1 : P (3724542091 + 7247757312*m) ↔ P (33520878818 + 65229815808*m) := by
    rw [← nine 3724542091 7247757312 33520878818 65229815808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 3724542091 7247757312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 3724542091 7247757312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (3724542091 + 7247757312*m) ↔ P (66363698 + 129140163*m) := form_run hp 3724542091 28 14 66363698 3 7247757312 129140163 m r3.1 r3.2 (by norm_num) (by norm_num)
  have up1 : P (33520878818 + 65229815808*m) ↔ P (66363704 + 129140163*m) := form_run hp 33520878818 28 12 66363704 5 65229815808 129140163 m r4.1 r4.2 (by norm_num) (by norm_num)
  have t1 : P (66363704 + 129140163*m) ↔ P (66363698 + 129140163*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (4966055947 + 9663676416*m) ↔ P (44694503522 + 86973087744*m) := by
    rw [← nine 4966055947 9663676416 44694503522 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 4966055947 9663676416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 4966055947 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (4966055947 + 9663676416*m) ↔ P (66363698 + 129140163*m) := form_run hp 4966055947 30 15 66363698 2 9663676416 129140163 m r5.1 r5.2 (by norm_num) (by norm_num)
  have up2 : P (44694503522 + 86973087744*m) ↔ P (597273263 + 1162261467*m) := form_run hp 44694503522 30 15 597273263 4 86973087744 1162261467 m r6.1 r6.2 (by norm_num) (by norm_num)
  have t2 : P (66363698 + 129140163*m) ↔ P (597273263 + 1162261467*m) := lo2.symm.trans (q2.trans up2)
  rw [nine 4966055956 9663676416 44694503603 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c72_37

/-! ### Class n = 19 mod 144  (B = 2550136852 + 19327352832 m), 2 helpers -/
namespace c144_19
theorem r7 : shortcutStep^[31] 2550136852 = 1893259 ∧ oddc 31 2550136852 = 13 := by decide
theorem r8 : shortcutStep^[31] 22951231667 = 51117983 ∧ oddc 31 22951231667 = 14 := by decide
theorem r9 : shortcutStep^[29] 1912602763 = 51117986 ∧ oddc 29 1912602763 = 15 := by decide
theorem r10 : shortcutStep^[29] 17213424866 = 1893259 ∧ oddc 29 17213424866 = 10 := by decide
theorem r11 : shortcutStep^[31] 2550136843 = 51117986 ∧ oddc 31 2550136843 = 16 := by decide
theorem r12 : shortcutStep^[31] 22951231586 = 51117983 ∧ oddc 31 22951231586 = 14 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (2550136852 + 19327352832*m)) :
    P (2550136852 + 19327352832*m) ↔ P (9*(2550136852 + 19327352832*m) - 1) := by
  have hB : Bottom (2550136852 + 19327352832*m) := Or.inl ((mod_fact 2550136852 19327352832 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (2550136852 + 19327352832*m) ↔ P (1893259 + 14348907*m) := form_run hp 2550136852 31 13 1893259 2 19327352832 14348907 m r7.1 r7.2 (by norm_num) (by norm_num)
  have s9 : P (22951231667 + 173946175488*m) ↔ P (51117983 + 387420489*m) := form_run hp 22951231667 31 14 51117983 4 173946175488 387420489 m r8.1 r8.2 (by norm_num) (by norm_num)
  have q1 : P (1912602763 + 14495514624*m) ↔ P (17213424866 + 130459631616*m) := by
    rw [← nine 1912602763 14495514624 17213424866 130459631616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1912602763 14495514624 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1912602763 14495514624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (1912602763 + 14495514624*m) ↔ P (51117986 + 387420489*m) := form_run hp 1912602763 29 15 51117986 3 14495514624 387420489 m r9.1 r9.2 (by norm_num) (by norm_num)
  have up1 : P (17213424866 + 130459631616*m) ↔ P (1893259 + 14348907*m) := form_run hp 17213424866 29 10 1893259 5 130459631616 14348907 m r10.1 r10.2 (by norm_num) (by norm_num)
  have t1 : P (1893259 + 14348907*m) ↔ P (51117986 + 387420489*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (2550136843 + 19327352832*m) ↔ P (22951231586 + 173946175488*m) := by
    rw [← nine 2550136843 19327352832 22951231586 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2550136843 19327352832 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2550136843 19327352832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (2550136843 + 19327352832*m) ↔ P (51117986 + 387420489*m) := form_run hp 2550136843 31 16 51117986 2 19327352832 387420489 m r11.1 r11.2 (by norm_num) (by norm_num)
  have up2 : P (22951231586 + 173946175488*m) ↔ P (51117983 + 387420489*m) := form_run hp 22951231586 31 14 51117983 4 173946175488 387420489 m r12.1 r12.2 (by norm_num) (by norm_num)
  have t2 : P (51117986 + 387420489*m) ↔ P (51117983 + 387420489*m) := lo2.symm.trans (q2.trans up2)
  rw [nine 2550136852 19327352832 22951231667 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c144_19

/-! ### Class n = 55 mod 144  (B = 7381975060 + 19327352832 m), 9 helpers -/
namespace c144_55
theorem r13 : shortcutStep^[31] 7381975060 = 49324373 ∧ oddc 31 7381975060 = 15 := by decide
theorem r14 : shortcutStep^[31] 66437775539 = 147973105 ∧ oddc 31 66437775539 = 14 := by decide
theorem r15 : shortcutStep^[30] 3690987634 = 49324373 ∧ oddc 30 3690987634 = 15 := by decide
theorem r16 : shortcutStep^[30] 33218888705 = 5480486 ∧ oddc 30 33218888705 = 11 := by decide
theorem r17 : shortcutStep^[28] 2768240971 = 202981 ∧ oddc 28 2768240971 = 9 := by decide
theorem r18 : shortcutStep^[28] 24914168738 = 5480486 ∧ oddc 28 24914168738 = 10 := by decide
theorem r19 : shortcutStep^[29] 1845493876 = 202981 ∧ oddc 29 1845493876 = 10 := by decide
theorem r20 : shortcutStep^[29] 16609444883 = 1331758019 ∧ oddc 29 16609444883 = 16 := by decide
theorem r21 : shortcutStep^[26] 692060203 = 16441460 ∧ oddc 26 692060203 = 13 := by decide
theorem r22 : shortcutStep^[26] 6228541826 = 1331758019 ∧ oddc 26 6228541826 = 15 := by decide
theorem r23 : shortcutStep^[29] 5536481428 = 16441460 ∧ oddc 29 5536481428 = 13 := by decide
theorem r24 : shortcutStep^[29] 49828332851 = 443919323 ∧ oddc 29 49828332851 = 14 := by decide
theorem r25 : shortcutStep^[14] 3325639771 = 1331757968 ∧ oddc 14 3325639771 = 8 := by decide
theorem r26 : shortcutStep^[14] 29930757938 = 443919323 ∧ oddc 14 29930757938 = 5 := by decide
theorem r27 : shortcutStep^[25] 3114270802 = 1331757968 ∧ oddc 25 3114270802 = 15 := by decide
theorem r28 : shortcutStep^[25] 28028437217 = 3995273899 ∧ oddc 25 28028437217 = 14 := by decide
theorem r29 : shortcutStep^[22] 3503554651 = 3995273899 ∧ oddc 22 3503554651 = 14 := by decide
theorem r30 : shortcutStep^[22] 31531991858 = 147973108 ∧ oddc 22 31531991858 = 9 := by decide
theorem r31 : shortcutStep^[31] 7381975051 = 147973108 ∧ oddc 31 7381975051 = 16 := by decide
theorem r32 : shortcutStep^[31] 66437775458 = 147973105 ∧ oddc 31 66437775458 = 14 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (7381975060 + 19327352832*m)) :
    P (7381975060 + 19327352832*m) ↔ P (9*(7381975060 + 19327352832*m) - 1) := by
  have hB : Bottom (7381975060 + 19327352832*m) := Or.inl ((mod_fact 7381975060 19327352832 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (7381975060 + 19327352832*m) ↔ P (49324373 + 129140163*m) := form_run hp 7381975060 31 15 49324373 2 19327352832 129140163 m r13.1 r13.2 (by norm_num) (by norm_num)
  have s9 : P (66437775539 + 173946175488*m) ↔ P (147973105 + 387420489*m) := form_run hp 66437775539 31 14 147973105 4 173946175488 387420489 m r14.1 r14.2 (by norm_num) (by norm_num)
  have q1 : P (3690987634 + 9663676416*m) ↔ P (33218888705 + 86973087744*m) := by
    rw [← nine 3690987634 9663676416 33218888705 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 3690987634 9663676416 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 3690987634 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (3690987634 + 9663676416*m) ↔ P (49324373 + 129140163*m) := form_run hp 3690987634 30 15 49324373 2 9663676416 129140163 m r15.1 r15.2 (by norm_num) (by norm_num)
  have up1 : P (33218888705 + 86973087744*m) ↔ P (5480486 + 14348907*m) := form_run hp 33218888705 30 11 5480486 4 86973087744 14348907 m r16.1 r16.2 (by norm_num) (by norm_num)
  have t1 : P (49324373 + 129140163*m) ↔ P (5480486 + 14348907*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (2768240971 + 7247757312*m) ↔ P (24914168738 + 65229815808*m) := by
    rw [← nine 2768240971 7247757312 24914168738 65229815808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2768240971 7247757312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2768240971 7247757312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (2768240971 + 7247757312*m) ↔ P (202981 + 531441*m) := form_run hp 2768240971 28 9 202981 3 7247757312 531441 m r17.1 r17.2 (by norm_num) (by norm_num)
  have up2 : P (24914168738 + 65229815808*m) ↔ P (5480486 + 14348907*m) := form_run hp 24914168738 28 10 5480486 5 65229815808 14348907 m r18.1 r18.2 (by norm_num) (by norm_num)
  have t2 : P (5480486 + 14348907*m) ↔ P (202981 + 531441*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (1845493876 + 4831838208*m) ↔ P (16609444883 + 43486543872*m) := by
    rw [← nine 1845493876 4831838208 16609444883 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1845493876 4831838208 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1845493876 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (1845493876 + 4831838208*m) ↔ P (202981 + 531441*m) := form_run hp 1845493876 29 10 202981 2 4831838208 531441 m r19.1 r19.2 (by norm_num) (by norm_num)
  have up3 : P (16609444883 + 43486543872*m) ↔ P (1331758019 + 3486784401*m) := form_run hp 16609444883 29 16 1331758019 4 43486543872 3486784401 m r20.1 r20.2 (by norm_num) (by norm_num)
  have t3 : P (202981 + 531441*m) ↔ P (1331758019 + 3486784401*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (692060203 + 1811939328*m) ↔ P (6228541826 + 16307453952*m) := by
    rw [← nine 692060203 1811939328 6228541826 16307453952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 692060203 1811939328 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 692060203 1811939328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (692060203 + 1811939328*m) ↔ P (16441460 + 43046721*m) := form_run hp 692060203 26 13 16441460 3 1811939328 43046721 m r21.1 r21.2 (by norm_num) (by norm_num)
  have up4 : P (6228541826 + 16307453952*m) ↔ P (1331758019 + 3486784401*m) := form_run hp 6228541826 26 15 1331758019 5 16307453952 3486784401 m r22.1 r22.2 (by norm_num) (by norm_num)
  have t4 : P (1331758019 + 3486784401*m) ↔ P (16441460 + 43046721*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (5536481428 + 14495514624*m) ↔ P (49828332851 + 130459631616*m) := by
    rw [← nine 5536481428 14495514624 49828332851 130459631616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 5536481428 14495514624 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 5536481428 14495514624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (5536481428 + 14495514624*m) ↔ P (16441460 + 43046721*m) := form_run hp 5536481428 29 13 16441460 3 14495514624 43046721 m r23.1 r23.2 (by norm_num) (by norm_num)
  have up5 : P (49828332851 + 130459631616*m) ↔ P (443919323 + 1162261467*m) := form_run hp 49828332851 29 14 443919323 5 130459631616 1162261467 m r24.1 r24.2 (by norm_num) (by norm_num)
  have t5 : P (16441460 + 43046721*m) ↔ P (443919323 + 1162261467*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (3325639771 + 8707129344*m) ↔ P (29930757938 + 78364164096*m) := by
    rw [← nine 3325639771 8707129344 29930757938 78364164096 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 3325639771 8707129344 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 3325639771 8707129344 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (3325639771 + 8707129344*m) ↔ P (1331757968 + 3486784401*m) := form_run hp 3325639771 14 8 1331757968 12 8707129344 3486784401 m r25.1 r25.2 (by norm_num) (by norm_num)
  have up6 : P (29930757938 + 78364164096*m) ↔ P (443919323 + 1162261467*m) := form_run hp 29930757938 14 5 443919323 14 78364164096 1162261467 m r26.1 r26.2 (by norm_num) (by norm_num)
  have t6 : P (443919323 + 1162261467*m) ↔ P (1331757968 + 3486784401*m) := up6.symm.trans (q6.symm.trans lo6)
  have q7 : P (3114270802 + 8153726976*m) ↔ P (28028437217 + 73383542784*m) := by
    rw [← nine 3114270802 8153726976 28028437217 73383542784 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 3114270802 8153726976 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 3114270802 8153726976 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (3114270802 + 8153726976*m) ↔ P (1331757968 + 3486784401*m) := form_run hp 3114270802 25 15 1331757968 5 8153726976 3486784401 m r27.1 r27.2 (by norm_num) (by norm_num)
  have up7 : P (28028437217 + 73383542784*m) ↔ P (3995273899 + 10460353203*m) := form_run hp 28028437217 25 14 3995273899 7 73383542784 10460353203 m r28.1 r28.2 (by norm_num) (by norm_num)
  have t7 : P (1331757968 + 3486784401*m) ↔ P (3995273899 + 10460353203*m) := lo7.symm.trans (q7.trans up7)
  have q8 : P (3503554651 + 9172942848*m) ↔ P (31531991858 + 82556485632*m) := by
    rw [← nine 3503554651 9172942848 31531991858 82556485632 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 3503554651 9172942848 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 3503554651 9172942848 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo8 : P (3503554651 + 9172942848*m) ↔ P (3995273899 + 10460353203*m) := form_run hp 3503554651 22 14 3995273899 7 9172942848 10460353203 m r29.1 r29.2 (by norm_num) (by norm_num)
  have up8 : P (31531991858 + 82556485632*m) ↔ P (147973108 + 387420489*m) := form_run hp 31531991858 22 9 147973108 9 82556485632 387420489 m r30.1 r30.2 (by norm_num) (by norm_num)
  have t8 : P (3995273899 + 10460353203*m) ↔ P (147973108 + 387420489*m) := lo8.symm.trans (q8.trans up8)
  have q9 : P (7381975051 + 19327352832*m) ↔ P (66437775458 + 173946175488*m) := by
    rw [← nine 7381975051 19327352832 66437775458 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 7381975051 19327352832 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 7381975051 19327352832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo9 : P (7381975051 + 19327352832*m) ↔ P (147973108 + 387420489*m) := form_run hp 7381975051 31 16 147973108 2 19327352832 387420489 m r31.1 r31.2 (by norm_num) (by norm_num)
  have up9 : P (66437775458 + 173946175488*m) ↔ P (147973105 + 387420489*m) := form_run hp 66437775458 31 14 147973105 4 173946175488 387420489 m r32.1 r32.2 (by norm_num) (by norm_num)
  have t9 : P (147973108 + 387420489*m) ↔ P (147973105 + 387420489*m) := lo9.symm.trans (q9.trans up9)
  rw [nine 7381975060 19327352832 66437775539 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (t8.trans (t9.trans (s9.symm))))))))))
end c144_55

/-! ### Class n = 91 mod 576  (B = 12213813268 + 77309411328 m), 5 helpers -/
namespace c576_91
theorem r33 : shortcutStep^[33] 12213813268 = 20402354 ∧ oddc 33 12213813268 = 15 := by decide
theorem r34 : shortcutStep^[33] 109924319411 = 61207057 ∧ oddc 33 109924319411 = 14 := by decide
theorem r35 : shortcutStep^[29] 2290090132 = 251881 ∧ oddc 29 2290090132 = 10 := by decide
theorem r36 : shortcutStep^[29] 20610811187 = 20402354 ∧ oddc 29 20610811187 = 12 := by decide
theorem r37 : shortcutStep^[31] 3053453428 = 251881 ∧ oddc 31 3053453428 = 11 := by decide
theorem r38 : shortcutStep^[31] 27481080851 = 4957771769 ∧ oddc 31 27481080851 = 18 := by decide
theorem r39 : shortcutStep^[28] 1145045035 = 6800786 ∧ oddc 28 1145045035 = 13 := by decide
theorem r40 : shortcutStep^[28] 10305405314 = 4957771769 ∧ oddc 28 10305405314 = 17 := by decide
theorem r41 : shortcutStep^[28] 10305405172 = 6800786 ∧ oddc 28 10305405172 = 11 := by decide
theorem r42 : shortcutStep^[28] 92748646547 = 61207058 ∧ oddc 28 92748646547 = 11 := by decide
theorem r43 : shortcutStep^[33] 12213813259 = 61207058 ∧ oddc 33 12213813259 = 16 := by decide
theorem r44 : shortcutStep^[33] 109924319330 = 61207057 ∧ oddc 33 109924319330 = 14 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (12213813268 + 77309411328*m)) :
    P (12213813268 + 77309411328*m) ↔ P (9*(12213813268 + 77309411328*m) - 1) := by
  have hB : Bottom (12213813268 + 77309411328*m) := Or.inl ((mod_fact 12213813268 77309411328 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (12213813268 + 77309411328*m) ↔ P (20402354 + 129140163*m) := form_run hp 12213813268 33 15 20402354 2 77309411328 129140163 m r33.1 r33.2 (by norm_num) (by norm_num)
  have s9 : P (109924319411 + 695784701952*m) ↔ P (61207057 + 387420489*m) := form_run hp 109924319411 33 14 61207057 4 695784701952 387420489 m r34.1 r34.2 (by norm_num) (by norm_num)
  have q1 : P (2290090132 + 14495514624*m) ↔ P (20610811187 + 130459631616*m) := by
    rw [← nine 2290090132 14495514624 20610811187 130459631616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 2290090132 14495514624 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 2290090132 14495514624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (2290090132 + 14495514624*m) ↔ P (251881 + 1594323*m) := form_run hp 2290090132 29 10 251881 3 14495514624 1594323 m r35.1 r35.2 (by norm_num) (by norm_num)
  have up1 : P (20610811187 + 130459631616*m) ↔ P (20402354 + 129140163*m) := form_run hp 20610811187 29 12 20402354 5 130459631616 129140163 m r36.1 r36.2 (by norm_num) (by norm_num)
  have t1 : P (20402354 + 129140163*m) ↔ P (251881 + 1594323*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (3053453428 + 19327352832*m) ↔ P (27481080851 + 173946175488*m) := by
    rw [← nine 3053453428 19327352832 27481080851 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 3053453428 19327352832 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 3053453428 19327352832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (3053453428 + 19327352832*m) ↔ P (251881 + 1594323*m) := form_run hp 3053453428 31 11 251881 2 19327352832 1594323 m r37.1 r37.2 (by norm_num) (by norm_num)
  have up2 : P (27481080851 + 173946175488*m) ↔ P (4957771769 + 31381059609*m) := form_run hp 27481080851 31 18 4957771769 4 173946175488 31381059609 m r38.1 r38.2 (by norm_num) (by norm_num)
  have t2 : P (251881 + 1594323*m) ↔ P (4957771769 + 31381059609*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (1145045035 + 7247757312*m) ↔ P (10305405314 + 65229815808*m) := by
    rw [← nine 1145045035 7247757312 10305405314 65229815808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1145045035 7247757312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1145045035 7247757312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (1145045035 + 7247757312*m) ↔ P (6800786 + 43046721*m) := form_run hp 1145045035 28 13 6800786 3 7247757312 43046721 m r39.1 r39.2 (by norm_num) (by norm_num)
  have up3 : P (10305405314 + 65229815808*m) ↔ P (4957771769 + 31381059609*m) := form_run hp 10305405314 28 17 4957771769 5 65229815808 31381059609 m r40.1 r40.2 (by norm_num) (by norm_num)
  have t3 : P (4957771769 + 31381059609*m) ↔ P (6800786 + 43046721*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (10305405172 + 65229815808*m) ↔ P (92748646547 + 587068342272*m) := by
    rw [← nine 10305405172 65229815808 92748646547 587068342272 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 10305405172 65229815808 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 10305405172 65229815808 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (10305405172 + 65229815808*m) ↔ P (6800786 + 43046721*m) := form_run hp 10305405172 28 11 6800786 5 65229815808 43046721 m r41.1 r41.2 (by norm_num) (by norm_num)
  have up4 : P (92748646547 + 587068342272*m) ↔ P (61207058 + 387420489*m) := form_run hp 92748646547 28 11 61207058 7 587068342272 387420489 m r42.1 r42.2 (by norm_num) (by norm_num)
  have t4 : P (6800786 + 43046721*m) ↔ P (61207058 + 387420489*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (12213813259 + 77309411328*m) ↔ P (109924319330 + 695784701952*m) := by
    rw [← nine 12213813259 77309411328 109924319330 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 12213813259 77309411328 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 12213813259 77309411328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (12213813259 + 77309411328*m) ↔ P (61207058 + 387420489*m) := form_run hp 12213813259 33 16 61207058 2 77309411328 387420489 m r43.1 r43.2 (by norm_num) (by norm_num)
  have up5 : P (109924319330 + 695784701952*m) ↔ P (61207057 + 387420489*m) := form_run hp 109924319330 33 14 61207057 4 695784701952 387420489 m r44.1 r44.2 (by norm_num) (by norm_num)
  have t5 : P (61207058 + 387420489*m) ↔ P (61207057 + 387420489*m) := lo5.symm.trans (q5.trans up5)
  rw [nine 12213813268 77309411328 109924319411 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (s9.symm))))))
end c576_91

/-! ### Class n = 127 mod 576  (B = 17045651476 + 77309411328 m), 2 helpers -/
namespace c576_127
theorem r45 : shortcutStep^[33] 17045651476 = 28473614 ∧ oddc 33 17045651476 = 15 := by decide
theorem r46 : shortcutStep^[33] 153410863283 = 768787537 ∧ oddc 33 153410863283 = 16 := by decide
theorem r47 : shortcutStep^[31] 12784238731 = 768787544 ∧ oddc 31 12784238731 = 17 := by decide
theorem r48 : shortcutStep^[31] 115058148578 = 28473614 ∧ oddc 31 115058148578 = 12 := by decide
theorem r49 : shortcutStep^[33] 17045651467 = 768787544 ∧ oddc 33 17045651467 = 18 := by decide
theorem r50 : shortcutStep^[33] 153410863202 = 768787537 ∧ oddc 33 153410863202 = 16 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (17045651476 + 77309411328*m)) :
    P (17045651476 + 77309411328*m) ↔ P (9*(17045651476 + 77309411328*m) - 1) := by
  have hB : Bottom (17045651476 + 77309411328*m) := Or.inl ((mod_fact 17045651476 77309411328 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (17045651476 + 77309411328*m) ↔ P (28473614 + 129140163*m) := form_run hp 17045651476 33 15 28473614 2 77309411328 129140163 m r45.1 r45.2 (by norm_num) (by norm_num)
  have s9 : P (153410863283 + 695784701952*m) ↔ P (768787537 + 3486784401*m) := form_run hp 153410863283 33 16 768787537 4 695784701952 3486784401 m r46.1 r46.2 (by norm_num) (by norm_num)
  have q1 : P (12784238731 + 57982058496*m) ↔ P (115058148578 + 521838526464*m) := by
    rw [← nine 12784238731 57982058496 115058148578 521838526464 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 12784238731 57982058496 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 12784238731 57982058496 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (12784238731 + 57982058496*m) ↔ P (768787544 + 3486784401*m) := form_run hp 12784238731 31 17 768787544 3 57982058496 3486784401 m r47.1 r47.2 (by norm_num) (by norm_num)
  have up1 : P (115058148578 + 521838526464*m) ↔ P (28473614 + 129140163*m) := form_run hp 115058148578 31 12 28473614 5 521838526464 129140163 m r48.1 r48.2 (by norm_num) (by norm_num)
  have t1 : P (28473614 + 129140163*m) ↔ P (768787544 + 3486784401*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (17045651467 + 77309411328*m) ↔ P (153410863202 + 695784701952*m) := by
    rw [← nine 17045651467 77309411328 153410863202 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 17045651467 77309411328 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 17045651467 77309411328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (17045651467 + 77309411328*m) ↔ P (768787544 + 3486784401*m) := form_run hp 17045651467 33 18 768787544 2 77309411328 3486784401 m r49.1 r49.2 (by norm_num) (by norm_num)
  have up2 : P (153410863202 + 695784701952*m) ↔ P (768787537 + 3486784401*m) := form_run hp 153410863202 33 16 768787537 4 695784701952 3486784401 m r50.1 r50.2 (by norm_num) (by norm_num)
  have t2 : P (768787544 + 3486784401*m) ↔ P (768787537 + 3486784401*m) := lo2.symm.trans (q2.trans up2)
  rw [nine 17045651476 77309411328 153410863283 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c576_127

/-! ### Class n = 145 mod 576  (B = 19461570580 + 77309411328 m), 6 helpers -/
namespace c576_145
theorem r51 : shortcutStep^[33] 19461570580 = 32509244 ∧ oddc 33 19461570580 = 15 := by decide
theorem r52 : shortcutStep^[33] 175154135219 = 292583183 ∧ oddc 33 175154135219 = 15 := by decide
theorem r53 : shortcutStep^[29] 3649044619 = 32509244 ∧ oddc 29 3649044619 = 14 := by decide
theorem r54 : shortcutStep^[29] 32841401570 = 10836416 ∧ oddc 29 32841401570 = 11 := by decide
theorem r55 : shortcutStep^[31] 14596178068 = 10836416 ∧ oddc 31 14596178068 = 13 := by decide
theorem r56 : shortcutStep^[31] 131365602611 = 292583185 ∧ oddc 31 131365602611 = 14 := by decide
theorem r57 : shortcutStep^[9] 1849414699 = 292583185 ∧ oddc 9 1849414699 = 4 := by decide
theorem r58 : shortcutStep^[9] 16644732290 = 2633248664 ∧ oddc 9 16644732290 = 4 := by decide
theorem r59 : shortcutStep^[27] 8210350162 = 2633248664 ∧ oddc 27 8210350162 = 16 := by decide
theorem r60 : shortcutStep^[27] 73893151457 = 71097713894 ∧ oddc 27 73893151457 = 17 := by decide
theorem r61 : shortcutStep^[24] 9236643931 = 71097713894 ∧ oddc 24 9236643931 = 17 := by decide
theorem r62 : shortcutStep^[24] 83129795378 = 32509243 ∧ oddc 24 83129795378 = 8 := by decide
theorem r63 : shortcutStep^[33] 19461570571 = 32509243 ∧ oddc 33 19461570571 = 15 := by decide
theorem r64 : shortcutStep^[33] 175154135138 = 292583183 ∧ oddc 33 175154135138 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (19461570580 + 77309411328*m)) :
    P (19461570580 + 77309411328*m) ↔ P (9*(19461570580 + 77309411328*m) - 1) := by
  have hB : Bottom (19461570580 + 77309411328*m) := Or.inl ((mod_fact 19461570580 77309411328 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (19461570580 + 77309411328*m) ↔ P (32509244 + 129140163*m) := form_run hp 19461570580 33 15 32509244 2 77309411328 129140163 m r51.1 r51.2 (by norm_num) (by norm_num)
  have s9 : P (175154135219 + 695784701952*m) ↔ P (292583183 + 1162261467*m) := form_run hp 175154135219 33 15 292583183 4 695784701952 1162261467 m r52.1 r52.2 (by norm_num) (by norm_num)
  have q1 : P (3649044619 + 14495514624*m) ↔ P (32841401570 + 130459631616*m) := by
    rw [← nine 3649044619 14495514624 32841401570 130459631616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 3649044619 14495514624 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 3649044619 14495514624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (3649044619 + 14495514624*m) ↔ P (32509244 + 129140163*m) := form_run hp 3649044619 29 14 32509244 3 14495514624 129140163 m r53.1 r53.2 (by norm_num) (by norm_num)
  have up1 : P (32841401570 + 130459631616*m) ↔ P (10836416 + 43046721*m) := form_run hp 32841401570 29 11 10836416 5 130459631616 43046721 m r54.1 r54.2 (by norm_num) (by norm_num)
  have t1 : P (32509244 + 129140163*m) ↔ P (10836416 + 43046721*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (14596178068 + 57982058496*m) ↔ P (131365602611 + 521838526464*m) := by
    rw [← nine 14596178068 57982058496 131365602611 521838526464 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 14596178068 57982058496 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 14596178068 57982058496 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (14596178068 + 57982058496*m) ↔ P (10836416 + 43046721*m) := form_run hp 14596178068 31 13 10836416 3 57982058496 43046721 m r55.1 r55.2 (by norm_num) (by norm_num)
  have up2 : P (131365602611 + 521838526464*m) ↔ P (292583185 + 1162261467*m) := form_run hp 131365602611 31 14 292583185 5 521838526464 1162261467 m r56.1 r56.2 (by norm_num) (by norm_num)
  have t2 : P (10836416 + 43046721*m) ↔ P (292583185 + 1162261467*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (1849414699 + 7346640384*m) ↔ P (16644732290 + 66119763456*m) := by
    rw [← nine 1849414699 7346640384 16644732290 66119763456 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1849414699 7346640384 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1849414699 7346640384 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (1849414699 + 7346640384*m) ↔ P (292583185 + 1162261467*m) := form_run hp 1849414699 9 4 292583185 15 7346640384 1162261467 m r57.1 r57.2 (by norm_num) (by norm_num)
  have up3 : P (16644732290 + 66119763456*m) ↔ P (2633248664 + 10460353203*m) := form_run hp 16644732290 9 4 2633248664 17 66119763456 10460353203 m r58.1 r58.2 (by norm_num) (by norm_num)
  have t3 : P (292583185 + 1162261467*m) ↔ P (2633248664 + 10460353203*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (8210350162 + 32614907904*m) ↔ P (73893151457 + 293534171136*m) := by
    rw [← nine 8210350162 32614907904 73893151457 293534171136 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 8210350162 32614907904 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 8210350162 32614907904 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (8210350162 + 32614907904*m) ↔ P (2633248664 + 10460353203*m) := form_run hp 8210350162 27 16 2633248664 5 32614907904 10460353203 m r59.1 r59.2 (by norm_num) (by norm_num)
  have up4 : P (73893151457 + 293534171136*m) ↔ P (71097713894 + 282429536481*m) := form_run hp 73893151457 27 17 71097713894 7 293534171136 282429536481 m r60.1 r60.2 (by norm_num) (by norm_num)
  have t4 : P (2633248664 + 10460353203*m) ↔ P (71097713894 + 282429536481*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (9236643931 + 36691771392*m) ↔ P (83129795378 + 330225942528*m) := by
    rw [← nine 9236643931 36691771392 83129795378 330225942528 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 9236643931 36691771392 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 9236643931 36691771392 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (9236643931 + 36691771392*m) ↔ P (71097713894 + 282429536481*m) := form_run hp 9236643931 24 17 71097713894 7 36691771392 282429536481 m r61.1 r61.2 (by norm_num) (by norm_num)
  have up5 : P (83129795378 + 330225942528*m) ↔ P (32509243 + 129140163*m) := form_run hp 83129795378 24 8 32509243 9 330225942528 129140163 m r62.1 r62.2 (by norm_num) (by norm_num)
  have t5 : P (71097713894 + 282429536481*m) ↔ P (32509243 + 129140163*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (19461570571 + 77309411328*m) ↔ P (175154135138 + 695784701952*m) := by
    rw [← nine 19461570571 77309411328 175154135138 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 19461570571 77309411328 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 19461570571 77309411328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (19461570571 + 77309411328*m) ↔ P (32509243 + 129140163*m) := form_run hp 19461570571 33 15 32509243 2 77309411328 129140163 m r63.1 r63.2 (by norm_num) (by norm_num)
  have up6 : P (175154135138 + 695784701952*m) ↔ P (292583183 + 1162261467*m) := form_run hp 175154135138 33 15 292583183 4 695784701952 1162261467 m r64.1 r64.2 (by norm_num) (by norm_num)
  have t6 : P (32509243 + 129140163*m) ↔ P (292583183 + 1162261467*m) := lo6.symm.trans (q6.trans up6)
  rw [nine 19461570580 77309411328 175154135219 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (s9.symm)))))))
end c576_145

/-! ### Class n = 289 mod 576  (B = 38788923412 + 77309411328 m), 5 helpers -/
namespace c576_289
theorem r65 : shortcutStep^[33] 38788923412 = 194382854 ∧ oddc 33 38788923412 = 16 := by decide
theorem r66 : shortcutStep^[33] 349100310707 = 5248336949 ∧ oddc 33 349100310707 = 17 := by decide
theorem r67 : shortcutStep^[31] 29091693115 = 21598096 ∧ oddc 31 29091693115 = 13 := by decide
theorem r68 : shortcutStep^[31] 261825238034 = 194382854 ∧ oddc 31 261825238034 = 13 := by decide
theorem r69 : shortcutStep^[29] 21818769652 = 21598096 ∧ oddc 29 21818769652 = 12 := by decide
theorem r70 : shortcutStep^[29] 196368926867 = 1749445667 ∧ oddc 29 196368926867 = 14 := by decide
theorem r71 : shortcutStep^[21] 20710785259 = 1749445667 ∧ oddc 21 20710785259 = 11 := by decide
theorem r72 : shortcutStep^[21] 186397067330 = 5248336997 ∧ oddc 21 186397067330 = 10 := by decide
theorem r73 : shortcutStep^[26] 8182038619 = 5248336997 ∧ oddc 26 8182038619 = 16 := by decide
theorem r74 : shortcutStep^[26] 73638347570 = 64794284 ∧ oddc 26 73638347570 = 10 := by decide
theorem r75 : shortcutStep^[6] 460759348 = 64794284 ∧ oddc 6 460759348 = 2 := by decide
theorem r76 : shortcutStep^[6] 4146834131 = 5248336949 ∧ oddc 6 4146834131 = 4 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (38788923412 + 77309411328*m)) :
    P (38788923412 + 77309411328*m) ↔ P (9*(38788923412 + 77309411328*m) - 1) := by
  have hB : Bottom (38788923412 + 77309411328*m) := Or.inl ((mod_fact 38788923412 77309411328 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (38788923412 + 77309411328*m) ↔ P (194382854 + 387420489*m) := form_run hp 38788923412 33 16 194382854 2 77309411328 387420489 m r65.1 r65.2 (by norm_num) (by norm_num)
  have s9 : P (349100310707 + 695784701952*m) ↔ P (5248336949 + 10460353203*m) := form_run hp 349100310707 33 17 5248336949 4 695784701952 10460353203 m r66.1 r66.2 (by norm_num) (by norm_num)
  have q1 : P (29091693115 + 57982058496*m) ↔ P (261825238034 + 521838526464*m) := by
    rw [← nine 29091693115 57982058496 261825238034 521838526464 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 29091693115 57982058496 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 29091693115 57982058496 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (29091693115 + 57982058496*m) ↔ P (21598096 + 43046721*m) := form_run hp 29091693115 31 13 21598096 3 57982058496 43046721 m r67.1 r67.2 (by norm_num) (by norm_num)
  have up1 : P (261825238034 + 521838526464*m) ↔ P (194382854 + 387420489*m) := form_run hp 261825238034 31 13 194382854 5 521838526464 387420489 m r68.1 r68.2 (by norm_num) (by norm_num)
  have t1 : P (194382854 + 387420489*m) ↔ P (21598096 + 43046721*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (21818769652 + 43486543872*m) ↔ P (196368926867 + 391378894848*m) := by
    rw [← nine 21818769652 43486543872 196368926867 391378894848 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 21818769652 43486543872 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 21818769652 43486543872 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (21818769652 + 43486543872*m) ↔ P (21598096 + 43046721*m) := form_run hp 21818769652 29 12 21598096 4 43486543872 43046721 m r69.1 r69.2 (by norm_num) (by norm_num)
  have up2 : P (196368926867 + 391378894848*m) ↔ P (1749445667 + 3486784401*m) := form_run hp 196368926867 29 14 1749445667 6 391378894848 3486784401 m r70.1 r70.2 (by norm_num) (by norm_num)
  have t2 : P (21598096 + 43046721*m) ↔ P (1749445667 + 3486784401*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (20710785259 + 41278242816*m) ↔ P (186397067330 + 371504185344*m) := by
    rw [← nine 20710785259 41278242816 186397067330 371504185344 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 20710785259 41278242816 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 20710785259 41278242816 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (20710785259 + 41278242816*m) ↔ P (1749445667 + 3486784401*m) := form_run hp 20710785259 21 11 1749445667 9 41278242816 3486784401 m r71.1 r71.2 (by norm_num) (by norm_num)
  have up3 : P (186397067330 + 371504185344*m) ↔ P (5248336997 + 10460353203*m) := form_run hp 186397067330 21 10 5248336997 11 371504185344 10460353203 m r72.1 r72.2 (by norm_num) (by norm_num)
  have t3 : P (1749445667 + 3486784401*m) ↔ P (5248336997 + 10460353203*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (8182038619 + 16307453952*m) ↔ P (73638347570 + 146767085568*m) := by
    rw [← nine 8182038619 16307453952 73638347570 146767085568 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 8182038619 16307453952 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 8182038619 16307453952 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (8182038619 + 16307453952*m) ↔ P (5248336997 + 10460353203*m) := form_run hp 8182038619 26 16 5248336997 5 16307453952 10460353203 m r73.1 r73.2 (by norm_num) (by norm_num)
  have up4 : P (73638347570 + 146767085568*m) ↔ P (64794284 + 129140163*m) := form_run hp 73638347570 26 10 64794284 7 146767085568 129140163 m r74.1 r74.2 (by norm_num) (by norm_num)
  have t4 : P (5248336997 + 10460353203*m) ↔ P (64794284 + 129140163*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (460759348 + 918330048*m) ↔ P (4146834131 + 8264970432*m) := by
    rw [← nine 460759348 918330048 4146834131 8264970432 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 460759348 918330048 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 460759348 918330048 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (460759348 + 918330048*m) ↔ P (64794284 + 129140163*m) := form_run hp 460759348 6 2 64794284 15 918330048 129140163 m r75.1 r75.2 (by norm_num) (by norm_num)
  have up5 : P (4146834131 + 8264970432*m) ↔ P (5248336949 + 10460353203*m) := form_run hp 4146834131 6 4 5248336949 17 8264970432 10460353203 m r76.1 r76.2 (by norm_num) (by norm_num)
  have t5 : P (64794284 + 129140163*m) ↔ P (5248336949 + 10460353203*m) := lo5.symm.trans (q5.trans up5)
  rw [nine 38788923412 77309411328 349100310707 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (s9.symm))))))
end c576_289

/-! ### Class n = 361 mod 576  (B = 48452599828 + 77309411328 m), 4 helpers -/
namespace c576_361
theorem r77 : shortcutStep^[33] 48452599828 = 728431244 ∧ oddc 33 48452599828 = 17 := by decide
theorem r78 : shortcutStep^[33] 436073398451 = 242810411 ∧ oddc 33 436073398451 = 14 := by decide
theorem r79 : shortcutStep^[32] 24226300018 = 728431244 ∧ oddc 32 24226300018 = 17 := by decide
theorem r80 : shortcutStep^[32] 218036700161 = 26978935 ∧ oddc 32 218036700161 = 12 := by decide
theorem r81 : shortcutStep^[19] 718626772 = 26978935 ∧ oddc 19 718626772 = 9 := by decide
theorem r82 : shortcutStep^[19] 6467640947 = 26978933 ∧ oddc 19 6467640947 = 7 := by decide
theorem r83 : shortcutStep^[22] 638779348 = 80936804 ∧ oddc 22 638779348 = 12 := by decide
theorem r84 : shortcutStep^[22] 5749014131 = 26978933 ∧ oddc 22 5749014131 = 9 := by decide
theorem r85 : shortcutStep^[33] 48452599819 = 80936804 ∧ oddc 33 48452599819 = 15 := by decide
theorem r86 : shortcutStep^[33] 436073398370 = 242810411 ∧ oddc 33 436073398370 = 14 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (48452599828 + 77309411328*m)) :
    P (48452599828 + 77309411328*m) ↔ P (9*(48452599828 + 77309411328*m) - 1) := by
  have hB : Bottom (48452599828 + 77309411328*m) := Or.inl ((mod_fact 48452599828 77309411328 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (48452599828 + 77309411328*m) ↔ P (728431244 + 1162261467*m) := form_run hp 48452599828 33 17 728431244 2 77309411328 1162261467 m r77.1 r77.2 (by norm_num) (by norm_num)
  have s9 : P (436073398451 + 695784701952*m) ↔ P (242810411 + 387420489*m) := form_run hp 436073398451 33 14 242810411 4 695784701952 387420489 m r78.1 r78.2 (by norm_num) (by norm_num)
  have q1 : P (24226300018 + 38654705664*m) ↔ P (218036700161 + 347892350976*m) := by
    rw [← nine 24226300018 38654705664 218036700161 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 24226300018 38654705664 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 24226300018 38654705664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (24226300018 + 38654705664*m) ↔ P (728431244 + 1162261467*m) := form_run hp 24226300018 32 17 728431244 2 38654705664 1162261467 m r79.1 r79.2 (by norm_num) (by norm_num)
  have up1 : P (218036700161 + 347892350976*m) ↔ P (26978935 + 43046721*m) := form_run hp 218036700161 32 12 26978935 4 347892350976 43046721 m r80.1 r80.2 (by norm_num) (by norm_num)
  have t1 : P (728431244 + 1162261467*m) ↔ P (26978935 + 43046721*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (718626772 + 1146617856*m) ↔ P (6467640947 + 10319560704*m) := by
    rw [← nine 718626772 1146617856 6467640947 10319560704 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 718626772 1146617856 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 718626772 1146617856 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (718626772 + 1146617856*m) ↔ P (26978935 + 43046721*m) := form_run hp 718626772 19 9 26978935 7 1146617856 43046721 m r81.1 r81.2 (by norm_num) (by norm_num)
  have up2 : P (6467640947 + 10319560704*m) ↔ P (26978933 + 43046721*m) := form_run hp 6467640947 19 7 26978933 9 10319560704 43046721 m r82.1 r82.2 (by norm_num) (by norm_num)
  have t2 : P (26978935 + 43046721*m) ↔ P (26978933 + 43046721*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (638779348 + 1019215872*m) ↔ P (5749014131 + 9172942848*m) := by
    rw [← nine 638779348 1019215872 5749014131 9172942848 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 638779348 1019215872 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 638779348 1019215872 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (638779348 + 1019215872*m) ↔ P (80936804 + 129140163*m) := form_run hp 638779348 22 12 80936804 5 1019215872 129140163 m r83.1 r83.2 (by norm_num) (by norm_num)
  have up3 : P (5749014131 + 9172942848*m) ↔ P (26978933 + 43046721*m) := form_run hp 5749014131 22 9 26978933 7 9172942848 43046721 m r84.1 r84.2 (by norm_num) (by norm_num)
  have t3 : P (26978933 + 43046721*m) ↔ P (80936804 + 129140163*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (48452599819 + 77309411328*m) ↔ P (436073398370 + 695784701952*m) := by
    rw [← nine 48452599819 77309411328 436073398370 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 48452599819 77309411328 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 48452599819 77309411328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (48452599819 + 77309411328*m) ↔ P (80936804 + 129140163*m) := form_run hp 48452599819 33 15 80936804 2 77309411328 129140163 m r85.1 r85.2 (by norm_num) (by norm_num)
  have up4 : P (436073398370 + 695784701952*m) ↔ P (242810411 + 387420489*m) := form_run hp 436073398370 33 14 242810411 4 695784701952 387420489 m r86.1 r86.2 (by norm_num) (by norm_num)
  have t4 : P (80936804 + 129140163*m) ↔ P (242810411 + 387420489*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 48452599828 77309411328 436073398451 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c576_361

/-! ### Class n = 433 mod 576  (B = 58116276244 + 77309411328 m), 4 helpers -/
namespace c576_433
theorem r87 : shortcutStep^[33] 58116276244 = 32359775 ∧ oddc 33 58116276244 = 14 := by decide
theorem r88 : shortcutStep^[33] 523046486195 = 2621141750 ∧ oddc 33 523046486195 = 16 := by decide
theorem r89 : shortcutStep^[31] 43587207595 = 32359775 ∧ oddc 31 43587207595 = 13 := by decide
theorem r90 : shortcutStep^[31] 392284868354 = 7863425318 ∧ oddc 31 392284868354 = 16 := by decide
theorem r91 : shortcutStep^[27] 24517804276 = 10786592 ∧ oddc 27 24517804276 = 10 := by decide
theorem r92 : shortcutStep^[27] 220660238483 = 7863425318 ∧ oddc 27 220660238483 = 14 := by decide
theorem r93 : shortcutStep^[29] 32690405620 = 10786592 ∧ oddc 29 32690405620 = 11 := by decide
theorem r94 : shortcutStep^[29] 294213650579 = 291237974 ∧ oddc 29 294213650579 = 12 := by decide
theorem r95 : shortcutStep^[33] 58116276235 = 291237974 ∧ oddc 33 58116276235 = 16 := by decide
theorem r96 : shortcutStep^[33] 523046486114 = 2621141750 ∧ oddc 33 523046486114 = 16 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (58116276244 + 77309411328*m)) :
    P (58116276244 + 77309411328*m) ↔ P (9*(58116276244 + 77309411328*m) - 1) := by
  have hB : Bottom (58116276244 + 77309411328*m) := Or.inl ((mod_fact 58116276244 77309411328 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (58116276244 + 77309411328*m) ↔ P (32359775 + 43046721*m) := form_run hp 58116276244 33 14 32359775 2 77309411328 43046721 m r87.1 r87.2 (by norm_num) (by norm_num)
  have s9 : P (523046486195 + 695784701952*m) ↔ P (2621141750 + 3486784401*m) := form_run hp 523046486195 33 16 2621141750 4 695784701952 3486784401 m r88.1 r88.2 (by norm_num) (by norm_num)
  have q1 : P (43587207595 + 57982058496*m) ↔ P (392284868354 + 521838526464*m) := by
    rw [← nine 43587207595 57982058496 392284868354 521838526464 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 43587207595 57982058496 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 43587207595 57982058496 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (43587207595 + 57982058496*m) ↔ P (32359775 + 43046721*m) := form_run hp 43587207595 31 13 32359775 3 57982058496 43046721 m r89.1 r89.2 (by norm_num) (by norm_num)
  have up1 : P (392284868354 + 521838526464*m) ↔ P (7863425318 + 10460353203*m) := form_run hp 392284868354 31 16 7863425318 5 521838526464 10460353203 m r90.1 r90.2 (by norm_num) (by norm_num)
  have t1 : P (32359775 + 43046721*m) ↔ P (7863425318 + 10460353203*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (24517804276 + 32614907904*m) ↔ P (220660238483 + 293534171136*m) := by
    rw [← nine 24517804276 32614907904 220660238483 293534171136 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 24517804276 32614907904 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 24517804276 32614907904 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (24517804276 + 32614907904*m) ↔ P (10786592 + 14348907*m) := form_run hp 24517804276 27 10 10786592 5 32614907904 14348907 m r91.1 r91.2 (by norm_num) (by norm_num)
  have up2 : P (220660238483 + 293534171136*m) ↔ P (7863425318 + 10460353203*m) := form_run hp 220660238483 27 14 7863425318 7 293534171136 10460353203 m r92.1 r92.2 (by norm_num) (by norm_num)
  have t2 : P (7863425318 + 10460353203*m) ↔ P (10786592 + 14348907*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (32690405620 + 43486543872*m) ↔ P (294213650579 + 391378894848*m) := by
    rw [← nine 32690405620 43486543872 294213650579 391378894848 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 32690405620 43486543872 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 32690405620 43486543872 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (32690405620 + 43486543872*m) ↔ P (10786592 + 14348907*m) := form_run hp 32690405620 29 11 10786592 4 43486543872 14348907 m r93.1 r93.2 (by norm_num) (by norm_num)
  have up3 : P (294213650579 + 391378894848*m) ↔ P (291237974 + 387420489*m) := form_run hp 294213650579 29 12 291237974 6 391378894848 387420489 m r94.1 r94.2 (by norm_num) (by norm_num)
  have t3 : P (10786592 + 14348907*m) ↔ P (291237974 + 387420489*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (58116276235 + 77309411328*m) ↔ P (523046486114 + 695784701952*m) := by
    rw [← nine 58116276235 77309411328 523046486114 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 58116276235 77309411328 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 58116276235 77309411328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (58116276235 + 77309411328*m) ↔ P (291237974 + 387420489*m) := form_run hp 58116276235 33 16 291237974 2 77309411328 387420489 m r95.1 r95.2 (by norm_num) (by norm_num)
  have up4 : P (523046486114 + 695784701952*m) ↔ P (2621141750 + 3486784401*m) := form_run hp 523046486114 33 16 2621141750 4 695784701952 3486784401 m r96.1 r96.2 (by norm_num) (by norm_num)
  have t4 : P (291237974 + 387420489*m) ↔ P (2621141750 + 3486784401*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 58116276244 77309411328 523046486195 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c576_433

/-! ### Class n = 523 mod 576  (B = 70195871764 + 77309411328 m), 4 helpers -/
namespace c576_523
theorem r97 : shortcutStep^[33] 70195871764 = 117257476 ∧ oddc 33 70195871764 = 15 := by decide
theorem r98 : shortcutStep^[33] 631762845875 = 351772424 ∧ oddc 33 631762845875 = 14 := by decide
theorem r99 : shortcutStep^[29] 13161726100 = 4342870 ∧ oddc 29 13161726100 = 11 := by decide
theorem r100 : shortcutStep^[29] 118455534899 = 117257476 ∧ oddc 29 118455534899 = 12 := by decide
theorem r101 : shortcutStep^[27] 3290431627 = 13028609 ∧ oddc 27 3290431627 = 12 := by decide
theorem r102 : shortcutStep^[27] 29613884642 = 4342870 ∧ oddc 27 29613884642 = 9 := by decide
theorem r103 : shortcutStep^[30] 8774483986 = 13028609 ∧ oddc 30 8774483986 = 13 := by decide
theorem r104 : shortcutStep^[30] 78970355873 = 28493566337 ∧ oddc 30 78970355873 = 18 := by decide
theorem r105 : shortcutStep^[26] 44420825179 = 28493566337 ∧ oddc 26 44420825179 = 16 := by decide
theorem r106 : shortcutStep^[26] 399787426610 = 351772424 ∧ oddc 26 399787426610 = 10 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (70195871764 + 77309411328*m)) :
    P (70195871764 + 77309411328*m) ↔ P (9*(70195871764 + 77309411328*m) - 1) := by
  have hB : Bottom (70195871764 + 77309411328*m) := Or.inl ((mod_fact 70195871764 77309411328 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (70195871764 + 77309411328*m) ↔ P (117257476 + 129140163*m) := form_run hp 70195871764 33 15 117257476 2 77309411328 129140163 m r97.1 r97.2 (by norm_num) (by norm_num)
  have s9 : P (631762845875 + 695784701952*m) ↔ P (351772424 + 387420489*m) := form_run hp 631762845875 33 14 351772424 4 695784701952 387420489 m r98.1 r98.2 (by norm_num) (by norm_num)
  have q1 : P (13161726100 + 14495514624*m) ↔ P (118455534899 + 130459631616*m) := by
    rw [← nine 13161726100 14495514624 118455534899 130459631616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 13161726100 14495514624 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 13161726100 14495514624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (13161726100 + 14495514624*m) ↔ P (4342870 + 4782969*m) := form_run hp 13161726100 29 11 4342870 3 14495514624 4782969 m r99.1 r99.2 (by norm_num) (by norm_num)
  have up1 : P (118455534899 + 130459631616*m) ↔ P (117257476 + 129140163*m) := form_run hp 118455534899 29 12 117257476 5 130459631616 129140163 m r100.1 r100.2 (by norm_num) (by norm_num)
  have t1 : P (117257476 + 129140163*m) ↔ P (4342870 + 4782969*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (3290431627 + 3623878656*m) ↔ P (29613884642 + 32614907904*m) := by
    rw [← nine 3290431627 3623878656 29613884642 32614907904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 3290431627 3623878656 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 3290431627 3623878656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (3290431627 + 3623878656*m) ↔ P (13028609 + 14348907*m) := form_run hp 3290431627 27 12 13028609 3 3623878656 14348907 m r101.1 r101.2 (by norm_num) (by norm_num)
  have up2 : P (29613884642 + 32614907904*m) ↔ P (4342870 + 4782969*m) := form_run hp 29613884642 27 9 4342870 5 32614907904 4782969 m r102.1 r102.2 (by norm_num) (by norm_num)
  have t2 : P (4342870 + 4782969*m) ↔ P (13028609 + 14348907*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (8774483986 + 9663676416*m) ↔ P (78970355873 + 86973087744*m) := by
    rw [← nine 8774483986 9663676416 78970355873 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 8774483986 9663676416 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 8774483986 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (8774483986 + 9663676416*m) ↔ P (13028609 + 14348907*m) := form_run hp 8774483986 30 13 13028609 2 9663676416 14348907 m r103.1 r103.2 (by norm_num) (by norm_num)
  have up3 : P (78970355873 + 86973087744*m) ↔ P (28493566337 + 31381059609*m) := form_run hp 78970355873 30 18 28493566337 4 86973087744 31381059609 m r104.1 r104.2 (by norm_num) (by norm_num)
  have t3 : P (13028609 + 14348907*m) ↔ P (28493566337 + 31381059609*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (44420825179 + 48922361856*m) ↔ P (399787426610 + 440301256704*m) := by
    rw [← nine 44420825179 48922361856 399787426610 440301256704 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 44420825179 48922361856 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 44420825179 48922361856 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (44420825179 + 48922361856*m) ↔ P (28493566337 + 31381059609*m) := form_run hp 44420825179 26 16 28493566337 6 48922361856 31381059609 m r105.1 r105.2 (by norm_num) (by norm_num)
  have up4 : P (399787426610 + 440301256704*m) ↔ P (351772424 + 387420489*m) := form_run hp 399787426610 26 10 351772424 8 440301256704 387420489 m r106.1 r106.2 (by norm_num) (by norm_num)
  have t4 : P (28493566337 + 31381059609*m) ↔ P (351772424 + 387420489*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 70195871764 77309411328 631762845875 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c576_523

/-! ### Class n = 1 mod 1152  (B = 134217748 + 154618822656 m), 4 helpers -/
namespace c1152_1
theorem r107 : shortcutStep^[34] 134217748 = 336305 ∧ oddc 34 134217748 = 16 := by decide
theorem r108 : shortcutStep^[34] 1207959731 = 9080174 ∧ oddc 34 1207959731 = 17 := by decide
theorem r109 : shortcutStep^[29] 37748980 = 1384 ∧ oddc 29 37748980 = 9 := by decide
theorem r110 : shortcutStep^[29] 339740819 = 336305 ∧ oddc 29 339740819 = 12 := by decide
theorem r111 : shortcutStep^[20] 663499 = 1384 ∧ oddc 20 663499 = 7 := by decide
theorem r112 : shortcutStep^[20] 5971490 = 112094 ∧ oddc 20 5971490 = 9 := by decide
theorem r113 : shortcutStep^[17] 746443 = 37367 ∧ oddc 17 746443 = 8 := by decide
theorem r114 : shortcutStep^[17] 6717986 = 112094 ∧ oddc 17 6717986 = 7 := by decide
theorem r115 : shortcutStep^[7] 1594324 = 37367 ∧ oddc 7 1594324 = 1 := by decide
theorem r116 : shortcutStep^[7] 14348915 = 9080174 ∧ oddc 7 14348915 = 4 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (134217748 + 154618822656*m)) :
    P (134217748 + 154618822656*m) ↔ P (9*(134217748 + 154618822656*m) - 1) := by
  have hB : Bottom (134217748 + 154618822656*m) := Or.inl ((mod_fact 134217748 154618822656 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (134217748 + 154618822656*m) ↔ P (336305 + 387420489*m) := form_run hp 134217748 34 16 336305 2 154618822656 387420489 m r107.1 r107.2 (by norm_num) (by norm_num)
  have s9 : P (1207959731 + 1391569403904*m) ↔ P (9080174 + 10460353203*m) := form_run hp 1207959731 34 17 9080174 4 1391569403904 10460353203 m r108.1 r108.2 (by norm_num) (by norm_num)
  have q1 : P (37748980 + 43486543872*m) ↔ P (339740819 + 391378894848*m) := by
    rw [← nine 37748980 43486543872 339740819 391378894848 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 37748980 43486543872 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 37748980 43486543872 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (37748980 + 43486543872*m) ↔ P (1384 + 1594323*m) := form_run hp 37748980 29 9 1384 4 43486543872 1594323 m r109.1 r109.2 (by norm_num) (by norm_num)
  have up1 : P (339740819 + 391378894848*m) ↔ P (336305 + 387420489*m) := form_run hp 339740819 29 12 336305 6 391378894848 387420489 m r110.1 r110.2 (by norm_num) (by norm_num)
  have t1 : P (336305 + 387420489*m) ↔ P (1384 + 1594323*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (663499 + 764411904*m) ↔ P (5971490 + 6879707136*m) := by
    rw [← nine 663499 764411904 5971490 6879707136 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 663499 764411904 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 663499 764411904 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (663499 + 764411904*m) ↔ P (1384 + 1594323*m) := form_run hp 663499 20 7 1384 6 764411904 1594323 m r111.1 r111.2 (by norm_num) (by norm_num)
  have up2 : P (5971490 + 6879707136*m) ↔ P (112094 + 129140163*m) := form_run hp 5971490 20 9 112094 8 6879707136 129140163 m r112.1 r112.2 (by norm_num) (by norm_num)
  have t2 : P (1384 + 1594323*m) ↔ P (112094 + 129140163*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (746443 + 859963392*m) ↔ P (6717986 + 7739670528*m) := by
    rw [← nine 746443 859963392 6717986 7739670528 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 746443 859963392 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 746443 859963392 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (746443 + 859963392*m) ↔ P (37367 + 43046721*m) := form_run hp 746443 17 8 37367 8 859963392 43046721 m r113.1 r113.2 (by norm_num) (by norm_num)
  have up3 : P (6717986 + 7739670528*m) ↔ P (112094 + 129140163*m) := form_run hp 6717986 17 7 112094 10 7739670528 129140163 m r114.1 r114.2 (by norm_num) (by norm_num)
  have t3 : P (112094 + 129140163*m) ↔ P (37367 + 43046721*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (1594324 + 1836660096*m) ↔ P (14348915 + 16529940864*m) := by
    rw [← nine 1594324 1836660096 14348915 16529940864 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1594324 1836660096 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1594324 1836660096 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (1594324 + 1836660096*m) ↔ P (37367 + 43046721*m) := form_run hp 1594324 7 1 37367 15 1836660096 43046721 m r115.1 r115.2 (by norm_num) (by norm_num)
  have up4 : P (14348915 + 16529940864*m) ↔ P (9080174 + 10460353203*m) := form_run hp 14348915 7 4 9080174 17 16529940864 10460353203 m r116.1 r116.2 (by norm_num) (by norm_num)
  have t4 : P (37367 + 43046721*m) ↔ P (9080174 + 10460353203*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 134217748 154618822656 1207959731 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c1152_1

/-! ### Class n = 217 mod 1152  (B = 29125246996 + 154618822656 m), 4 helpers -/
namespace c1152_217
theorem r117 : shortcutStep^[34] 29125246996 = 24325882 ∧ oddc 34 29125246996 = 15 := by decide
theorem r118 : shortcutStep^[34] 262127222963 = 656798800 ∧ oddc 34 262127222963 = 16 := by decide
theorem r119 : shortcutStep^[33] 14562623602 = 24325882 ∧ oddc 33 14562623602 = 15 := by decide
theorem r120 : shortcutStep^[33] 131063612417 = 24325883 ∧ oddc 33 131063612417 = 13 := by decide
theorem r121 : shortcutStep^[20] 431972308 = 24325883 ∧ oddc 20 431972308 = 10 := by decide
theorem r122 : shortcutStep^[20] 3887750771 = 72977638 ∧ oddc 20 3887750771 = 9 := by decide
theorem r123 : shortcutStep^[23] 383975380 = 72977645 ∧ oddc 23 383975380 = 13 := by decide
theorem r124 : shortcutStep^[23] 3455778419 = 72977638 ∧ oddc 23 3455778419 = 11 := by decide
theorem r125 : shortcutStep^[34] 29125246987 = 72977645 ∧ oddc 34 29125246987 = 16 := by decide
theorem r126 : shortcutStep^[34] 262127222882 = 656798800 ∧ oddc 34 262127222882 = 16 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (29125246996 + 154618822656*m)) :
    P (29125246996 + 154618822656*m) ↔ P (9*(29125246996 + 154618822656*m) - 1) := by
  have hB : Bottom (29125246996 + 154618822656*m) := Or.inl ((mod_fact 29125246996 154618822656 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (29125246996 + 154618822656*m) ↔ P (24325882 + 129140163*m) := form_run hp 29125246996 34 15 24325882 2 154618822656 129140163 m r117.1 r117.2 (by norm_num) (by norm_num)
  have s9 : P (262127222963 + 1391569403904*m) ↔ P (656798800 + 3486784401*m) := form_run hp 262127222963 34 16 656798800 4 1391569403904 3486784401 m r118.1 r118.2 (by norm_num) (by norm_num)
  have q1 : P (14562623602 + 77309411328*m) ↔ P (131063612417 + 695784701952*m) := by
    rw [← nine 14562623602 77309411328 131063612417 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 14562623602 77309411328 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 14562623602 77309411328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (14562623602 + 77309411328*m) ↔ P (24325882 + 129140163*m) := form_run hp 14562623602 33 15 24325882 2 77309411328 129140163 m r119.1 r119.2 (by norm_num) (by norm_num)
  have up1 : P (131063612417 + 695784701952*m) ↔ P (24325883 + 129140163*m) := form_run hp 131063612417 33 13 24325883 4 695784701952 129140163 m r120.1 r120.2 (by norm_num) (by norm_num)
  have t1 : P (24325882 + 129140163*m) ↔ P (24325883 + 129140163*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (431972308 + 2293235712*m) ↔ P (3887750771 + 20639121408*m) := by
    rw [← nine 431972308 2293235712 3887750771 20639121408 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 431972308 2293235712 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 431972308 2293235712 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (431972308 + 2293235712*m) ↔ P (24325883 + 129140163*m) := form_run hp 431972308 20 10 24325883 7 2293235712 129140163 m r121.1 r121.2 (by norm_num) (by norm_num)
  have up2 : P (3887750771 + 20639121408*m) ↔ P (72977638 + 387420489*m) := form_run hp 3887750771 20 9 72977638 9 20639121408 387420489 m r122.1 r122.2 (by norm_num) (by norm_num)
  have t2 : P (24325883 + 129140163*m) ↔ P (72977638 + 387420489*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (383975380 + 2038431744*m) ↔ P (3455778419 + 18345885696*m) := by
    rw [← nine 383975380 2038431744 3455778419 18345885696 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 383975380 2038431744 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 383975380 2038431744 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (383975380 + 2038431744*m) ↔ P (72977645 + 387420489*m) := form_run hp 383975380 23 13 72977645 5 2038431744 387420489 m r123.1 r123.2 (by norm_num) (by norm_num)
  have up3 : P (3455778419 + 18345885696*m) ↔ P (72977638 + 387420489*m) := form_run hp 3455778419 23 11 72977638 7 18345885696 387420489 m r124.1 r124.2 (by norm_num) (by norm_num)
  have t3 : P (72977638 + 387420489*m) ↔ P (72977645 + 387420489*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (29125246987 + 154618822656*m) ↔ P (262127222882 + 1391569403904*m) := by
    rw [← nine 29125246987 154618822656 262127222882 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 29125246987 154618822656 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 29125246987 154618822656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (29125246987 + 154618822656*m) ↔ P (72977645 + 387420489*m) := form_run hp 29125246987 34 16 72977645 2 154618822656 387420489 m r125.1 r125.2 (by norm_num) (by norm_num)
  have up4 : P (262127222882 + 1391569403904*m) ↔ P (656798800 + 3486784401*m) := form_run hp 262127222882 34 16 656798800 4 1391569403904 3486784401 m r126.1 r126.2 (by norm_num) (by norm_num)
  have t4 : P (72977645 + 387420489*m) ↔ P (656798800 + 3486784401*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 29125246996 154618822656 262127222963 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c1152_217

end CollatzConjecture.ThreeRow224Height25p1
