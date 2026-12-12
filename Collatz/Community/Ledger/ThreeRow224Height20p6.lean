import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 224 at the original Three wallet, exact height 20: class theorems, part 6 of 14

Generated chain certificates consumed by `ThreeRow224Height20.q224_height20`; see that file. -/

namespace CollatzConjecture.ThreeRow224Height20p6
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

/-! ### Class n = 1337 mod 4608  (B = 5607784468 + 19327352832 m), 11 helpers -/
namespace c4608_1337
theorem r557 : shortcutStep^[31] 5607784468 = 462589 ∧ oddc 31 5607784468 = 11 := by decide
theorem r558 : shortcutStep^[31] 50470060211 = 112409117 ∧ oddc 31 50470060211 = 14 := by decide
theorem r559 : shortcutStep^[22] 98574292 = 462589 ∧ oddc 22 98574292 = 9 := by decide
theorem r560 : shortcutStep^[22] 887168627 = 112409066 ∧ oddc 22 887168627 = 12 := by decide
theorem r561 : shortcutStep^[19] 110896075 = 462590 ∧ oddc 19 110896075 = 7 := by decide
theorem r562 : shortcutStep^[19] 998064674 = 112409066 ∧ oddc 19 998064674 = 10 := by decide
theorem r563 : shortcutStep^[23] 65716372 = 4163314 ∧ oddc 23 65716372 = 12 := by decide
theorem r564 : shortcutStep^[23] 591447347 = 462590 ∧ oddc 23 591447347 = 8 := by decide
theorem r565 : shortcutStep^[24] 43810930 = 4163314 ∧ oddc 24 43810930 = 13 := by decide
theorem r566 : shortcutStep^[24] 394298369 = 4163318 ∧ oddc 24 394298369 = 11 := by decide
theorem r567 : shortcutStep^[25] 87621652 = 4163318 ∧ oddc 25 87621652 = 13 := by decide
theorem r568 : shortcutStep^[25] 788594867 = 4163302 ∧ oddc 25 788594867 = 11 := by decide
theorem r569 : shortcutStep^[30] 2803892491 = 4163302 ∧ oddc 30 2803892491 = 13 := by decide
theorem r570 : shortcutStep^[30] 25235032418 = 337227374 ∧ oddc 30 25235032418 = 15 := by decide
theorem r571 : shortcutStep^[14] 842117554 = 337227380 ∧ oddc 14 842117554 = 8 := by decide
theorem r572 : shortcutStep^[14] 7579057985 = 337227374 ∧ oddc 14 7579057985 = 6 := by decide
theorem r573 : shortcutStep^[10] 473691124 = 337227380 ∧ oddc 10 473691124 = 6 := by decide
theorem r574 : shortcutStep^[10] 4263220115 = 1011682118 ∧ oddc 10 4263220115 = 5 := by decide
theorem r575 : shortcutStep^[22] 887169106 = 1011682118 ∧ oddc 22 887169106 = 14 := by decide
theorem r576 : shortcutStep^[22] 7984521953 = 337227371 ∧ oddc 22 7984521953 = 11 := by decide
theorem r577 : shortcutStep^[18] 4491293554 = 337227371 ∧ oddc 18 4491293554 = 9 := by decide
theorem r578 : shortcutStep^[18] 40421641985 = 37469708 ∧ oddc 18 40421641985 = 5 := by decide
theorem r579 : shortcutStep^[31] 5607784459 = 37469708 ∧ oddc 31 5607784459 = 15 := by decide
theorem r580 : shortcutStep^[31] 50470060130 = 112409117 ∧ oddc 31 50470060130 = 14 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (5607784468 + 19327352832*m)) :
    P (5607784468 + 19327352832*m) ↔ P (9*(5607784468 + 19327352832*m) - 1) := by
  have hB : Bottom (5607784468 + 19327352832*m) := Or.inl ((mod_fact 5607784468 19327352832 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (5607784468 + 19327352832*m) ↔ P (462589 + 1594323*m) := form_run hp 5607784468 31 11 462589 2 19327352832 1594323 m r557.1 r557.2 (by norm_num) (by norm_num)
  have s9 : P (50470060211 + 173946175488*m) ↔ P (112409117 + 387420489*m) := form_run hp 50470060211 31 14 112409117 4 173946175488 387420489 m r558.1 r558.2 (by norm_num) (by norm_num)
  have q1 : P (98574292 + 339738624*m) ↔ P (887168627 + 3057647616*m) := by
    rw [← nine 98574292 339738624 887168627 3057647616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 98574292 339738624 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 98574292 339738624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (98574292 + 339738624*m) ↔ P (462589 + 1594323*m) := form_run hp 98574292 22 9 462589 4 339738624 1594323 m r559.1 r559.2 (by norm_num) (by norm_num)
  have up1 : P (887168627 + 3057647616*m) ↔ P (112409066 + 387420489*m) := form_run hp 887168627 22 12 112409066 6 3057647616 387420489 m r560.1 r560.2 (by norm_num) (by norm_num)
  have t1 : P (462589 + 1594323*m) ↔ P (112409066 + 387420489*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (110896075 + 382205952*m) ↔ P (998064674 + 3439853568*m) := by
    rw [← nine 110896075 382205952 998064674 3439853568 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 110896075 382205952 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 110896075 382205952 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (110896075 + 382205952*m) ↔ P (462590 + 1594323*m) := form_run hp 110896075 19 7 462590 6 382205952 1594323 m r561.1 r561.2 (by norm_num) (by norm_num)
  have up2 : P (998064674 + 3439853568*m) ↔ P (112409066 + 387420489*m) := form_run hp 998064674 19 10 112409066 8 3439853568 387420489 m r562.1 r562.2 (by norm_num) (by norm_num)
  have t2 : P (112409066 + 387420489*m) ↔ P (462590 + 1594323*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (65716372 + 226492416*m) ↔ P (591447347 + 2038431744*m) := by
    rw [← nine 65716372 226492416 591447347 2038431744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 65716372 226492416 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 65716372 226492416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (65716372 + 226492416*m) ↔ P (4163314 + 14348907*m) := form_run hp 65716372 23 12 4163314 3 226492416 14348907 m r563.1 r563.2 (by norm_num) (by norm_num)
  have up3 : P (591447347 + 2038431744*m) ↔ P (462590 + 1594323*m) := form_run hp 591447347 23 8 462590 5 2038431744 1594323 m r564.1 r564.2 (by norm_num) (by norm_num)
  have t3 : P (462590 + 1594323*m) ↔ P (4163314 + 14348907*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (43810930 + 150994944*m) ↔ P (394298369 + 1358954496*m) := by
    rw [← nine 43810930 150994944 394298369 1358954496 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 43810930 150994944 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 43810930 150994944 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (43810930 + 150994944*m) ↔ P (4163314 + 14348907*m) := form_run hp 43810930 24 13 4163314 2 150994944 14348907 m r565.1 r565.2 (by norm_num) (by norm_num)
  have up4 : P (394298369 + 1358954496*m) ↔ P (4163318 + 14348907*m) := form_run hp 394298369 24 11 4163318 4 1358954496 14348907 m r566.1 r566.2 (by norm_num) (by norm_num)
  have t4 : P (4163314 + 14348907*m) ↔ P (4163318 + 14348907*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (87621652 + 301989888*m) ↔ P (788594867 + 2717908992*m) := by
    rw [← nine 87621652 301989888 788594867 2717908992 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 87621652 301989888 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 87621652 301989888 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (87621652 + 301989888*m) ↔ P (4163318 + 14348907*m) := form_run hp 87621652 25 13 4163318 2 301989888 14348907 m r567.1 r567.2 (by norm_num) (by norm_num)
  have up5 : P (788594867 + 2717908992*m) ↔ P (4163302 + 14348907*m) := form_run hp 788594867 25 11 4163302 4 2717908992 14348907 m r568.1 r568.2 (by norm_num) (by norm_num)
  have t5 : P (4163318 + 14348907*m) ↔ P (4163302 + 14348907*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (2803892491 + 9663676416*m) ↔ P (25235032418 + 86973087744*m) := by
    rw [← nine 2803892491 9663676416 25235032418 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2803892491 9663676416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2803892491 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (2803892491 + 9663676416*m) ↔ P (4163302 + 14348907*m) := form_run hp 2803892491 30 13 4163302 2 9663676416 14348907 m r569.1 r569.2 (by norm_num) (by norm_num)
  have up6 : P (25235032418 + 86973087744*m) ↔ P (337227374 + 1162261467*m) := form_run hp 25235032418 30 15 337227374 4 86973087744 1162261467 m r570.1 r570.2 (by norm_num) (by norm_num)
  have t6 : P (4163302 + 14348907*m) ↔ P (337227374 + 1162261467*m) := lo6.symm.trans (q6.trans up6)
  have q7 : P (842117554 + 2902376448*m) ↔ P (7579057985 + 26121388032*m) := by
    rw [← nine 842117554 2902376448 7579057985 26121388032 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 842117554 2902376448 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 842117554 2902376448 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (842117554 + 2902376448*m) ↔ P (337227380 + 1162261467*m) := form_run hp 842117554 14 8 337227380 11 2902376448 1162261467 m r571.1 r571.2 (by norm_num) (by norm_num)
  have up7 : P (7579057985 + 26121388032*m) ↔ P (337227374 + 1162261467*m) := form_run hp 7579057985 14 6 337227374 13 26121388032 1162261467 m r572.1 r572.2 (by norm_num) (by norm_num)
  have t7 : P (337227374 + 1162261467*m) ↔ P (337227380 + 1162261467*m) := up7.symm.trans (q7.symm.trans lo7)
  have q8 : P (473691124 + 1632586752*m) ↔ P (4263220115 + 14693280768*m) := by
    rw [← nine 473691124 1632586752 4263220115 14693280768 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 473691124 1632586752 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 473691124 1632586752 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo8 : P (473691124 + 1632586752*m) ↔ P (337227380 + 1162261467*m) := form_run hp 473691124 10 6 337227380 13 1632586752 1162261467 m r573.1 r573.2 (by norm_num) (by norm_num)
  have up8 : P (4263220115 + 14693280768*m) ↔ P (1011682118 + 3486784401*m) := form_run hp 4263220115 10 5 1011682118 15 14693280768 3486784401 m r574.1 r574.2 (by norm_num) (by norm_num)
  have t8 : P (337227380 + 1162261467*m) ↔ P (1011682118 + 3486784401*m) := lo8.symm.trans (q8.trans up8)
  have q9 : P (887169106 + 3057647616*m) ↔ P (7984521953 + 27518828544*m) := by
    rw [← nine 887169106 3057647616 7984521953 27518828544 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 887169106 3057647616 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 887169106 3057647616 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo9 : P (887169106 + 3057647616*m) ↔ P (1011682118 + 3486784401*m) := form_run hp 887169106 22 14 1011682118 6 3057647616 3486784401 m r575.1 r575.2 (by norm_num) (by norm_num)
  have up9 : P (7984521953 + 27518828544*m) ↔ P (337227371 + 1162261467*m) := form_run hp 7984521953 22 11 337227371 8 27518828544 1162261467 m r576.1 r576.2 (by norm_num) (by norm_num)
  have t9 : P (1011682118 + 3486784401*m) ↔ P (337227371 + 1162261467*m) := lo9.symm.trans (q9.trans up9)
  have q10 : P (4491293554 + 15479341056*m) ↔ P (40421641985 + 139314069504*m) := by
    rw [← nine 4491293554 15479341056 40421641985 139314069504 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 4491293554 15479341056 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 4491293554 15479341056 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo10 : P (4491293554 + 15479341056*m) ↔ P (337227371 + 1162261467*m) := form_run hp 4491293554 18 9 337227371 10 15479341056 1162261467 m r577.1 r577.2 (by norm_num) (by norm_num)
  have up10 : P (40421641985 + 139314069504*m) ↔ P (37469708 + 129140163*m) := form_run hp 40421641985 18 5 37469708 12 139314069504 129140163 m r578.1 r578.2 (by norm_num) (by norm_num)
  have t10 : P (337227371 + 1162261467*m) ↔ P (37469708 + 129140163*m) := lo10.symm.trans (q10.trans up10)
  have q11 : P (5607784459 + 19327352832*m) ↔ P (50470060130 + 173946175488*m) := by
    rw [← nine 5607784459 19327352832 50470060130 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 5607784459 19327352832 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 5607784459 19327352832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo11 : P (5607784459 + 19327352832*m) ↔ P (37469708 + 129140163*m) := form_run hp 5607784459 31 15 37469708 2 19327352832 129140163 m r579.1 r579.2 (by norm_num) (by norm_num)
  have up11 : P (50470060130 + 173946175488*m) ↔ P (112409117 + 387420489*m) := form_run hp 50470060130 31 14 112409117 4 173946175488 387420489 m r580.1 r580.2 (by norm_num) (by norm_num)
  have t11 : P (37469708 + 129140163*m) ↔ P (112409117 + 387420489*m) := lo11.symm.trans (q11.trans up11)
  rw [nine 5607784468 19327352832 50470060211 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (t8.trans (t9.trans (t10.trans (t11.trans (s9.symm))))))))))))
end c4608_1337

/-! ### Class n = 1769 mod 4608  (B = 7419723796 + 19327352832 m), 5 helpers -/
namespace c4608_1769
theorem r581 : shortcutStep^[31] 7419723796 = 16525534 ∧ oddc 31 7419723796 = 14 := by decide
theorem r582 : shortcutStep^[31] 66777514163 = 16525532 ∧ oddc 31 66777514163 = 12 := by decide
theorem r583 : shortcutStep^[27] 1391198347 = 16525534 ∧ oddc 27 1391198347 = 13 := by decide
theorem r584 : shortcutStep^[27] 12520785122 = 446189417 ∧ oddc 27 12520785122 = 14 := by decide
theorem r585 : shortcutStep^[25] 115933195 = 612058 ∧ oddc 25 115933195 = 11 := by decide
theorem r586 : shortcutStep^[25] 1043398754 = 446189417 ∧ oddc 25 1043398754 = 15 := by decide
theorem r587 : shortcutStep^[25] 1043398900 = 612058 ∧ oddc 25 1043398900 = 9 := by decide
theorem r588 : shortcutStep^[25] 9390590099 = 49576607 ∧ oddc 25 9390590099 = 11 := by decide
theorem r589 : shortcutStep^[26] 2086797682 = 49576607 ∧ oddc 26 2086797682 = 13 := by decide
theorem r590 : shortcutStep^[26] 18781179137 = 5508512 ∧ oddc 26 18781179137 = 9 := by decide
theorem r591 : shortcutStep^[27] 1391198194 = 16525532 ∧ oddc 27 1391198194 = 13 := by decide
theorem r592 : shortcutStep^[27] 12520783745 = 5508512 ∧ oddc 27 12520783745 = 10 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (7419723796 + 19327352832*m)) :
    P (7419723796 + 19327352832*m) ↔ P (9*(7419723796 + 19327352832*m) - 1) := by
  have hB : Bottom (7419723796 + 19327352832*m) := Or.inl ((mod_fact 7419723796 19327352832 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (7419723796 + 19327352832*m) ↔ P (16525534 + 43046721*m) := form_run hp 7419723796 31 14 16525534 2 19327352832 43046721 m r581.1 r581.2 (by norm_num) (by norm_num)
  have s9 : P (66777514163 + 173946175488*m) ↔ P (16525532 + 43046721*m) := form_run hp 66777514163 31 12 16525532 4 173946175488 43046721 m r582.1 r582.2 (by norm_num) (by norm_num)
  have q1 : P (1391198347 + 3623878656*m) ↔ P (12520785122 + 32614907904*m) := by
    rw [← nine 1391198347 3623878656 12520785122 32614907904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1391198347 3623878656 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1391198347 3623878656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (1391198347 + 3623878656*m) ↔ P (16525534 + 43046721*m) := form_run hp 1391198347 27 13 16525534 3 3623878656 43046721 m r583.1 r583.2 (by norm_num) (by norm_num)
  have up1 : P (12520785122 + 32614907904*m) ↔ P (446189417 + 1162261467*m) := form_run hp 12520785122 27 14 446189417 5 32614907904 1162261467 m r584.1 r584.2 (by norm_num) (by norm_num)
  have t1 : P (16525534 + 43046721*m) ↔ P (446189417 + 1162261467*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (115933195 + 301989888*m) ↔ P (1043398754 + 2717908992*m) := by
    rw [← nine 115933195 301989888 1043398754 2717908992 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 115933195 301989888 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 115933195 301989888 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (115933195 + 301989888*m) ↔ P (612058 + 1594323*m) := form_run hp 115933195 25 11 612058 2 301989888 1594323 m r585.1 r585.2 (by norm_num) (by norm_num)
  have up2 : P (1043398754 + 2717908992*m) ↔ P (446189417 + 1162261467*m) := form_run hp 1043398754 25 15 446189417 4 2717908992 1162261467 m r586.1 r586.2 (by norm_num) (by norm_num)
  have t2 : P (446189417 + 1162261467*m) ↔ P (612058 + 1594323*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (1043398900 + 2717908992*m) ↔ P (9390590099 + 24461180928*m) := by
    rw [← nine 1043398900 2717908992 9390590099 24461180928 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1043398900 2717908992 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1043398900 2717908992 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (1043398900 + 2717908992*m) ↔ P (612058 + 1594323*m) := form_run hp 1043398900 25 9 612058 4 2717908992 1594323 m r587.1 r587.2 (by norm_num) (by norm_num)
  have up3 : P (9390590099 + 24461180928*m) ↔ P (49576607 + 129140163*m) := form_run hp 9390590099 25 11 49576607 6 24461180928 129140163 m r588.1 r588.2 (by norm_num) (by norm_num)
  have t3 : P (612058 + 1594323*m) ↔ P (49576607 + 129140163*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (2086797682 + 5435817984*m) ↔ P (18781179137 + 48922361856*m) := by
    rw [← nine 2086797682 5435817984 18781179137 48922361856 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 2086797682 5435817984 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2086797682 5435817984 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (2086797682 + 5435817984*m) ↔ P (49576607 + 129140163*m) := form_run hp 2086797682 26 13 49576607 4 5435817984 129140163 m r589.1 r589.2 (by norm_num) (by norm_num)
  have up4 : P (18781179137 + 48922361856*m) ↔ P (5508512 + 14348907*m) := form_run hp 18781179137 26 9 5508512 6 48922361856 14348907 m r590.1 r590.2 (by norm_num) (by norm_num)
  have t4 : P (49576607 + 129140163*m) ↔ P (5508512 + 14348907*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (1391198194 + 3623878656*m) ↔ P (12520783745 + 32614907904*m) := by
    rw [← nine 1391198194 3623878656 12520783745 32614907904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 1391198194 3623878656 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1391198194 3623878656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (1391198194 + 3623878656*m) ↔ P (16525532 + 43046721*m) := form_run hp 1391198194 27 13 16525532 3 3623878656 43046721 m r591.1 r591.2 (by norm_num) (by norm_num)
  have up5 : P (12520783745 + 32614907904*m) ↔ P (5508512 + 14348907*m) := form_run hp 12520783745 27 10 5508512 5 32614907904 14348907 m r592.1 r592.2 (by norm_num) (by norm_num)
  have t5 : P (5508512 + 14348907*m) ↔ P (16525532 + 43046721*m) := up5.symm.trans (q5.symm.trans lo5)
  rw [nine 7419723796 19327352832 66777514163 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (s9.symm))))))
end c4608_1769

/-! ### Class n = 1895 mod 4608  (B = 7948206100 + 19327352832 m), 3 helpers -/
namespace c4608_1895
theorem r593 : shortcutStep^[31] 7948206100 = 5900864 ∧ oddc 31 7948206100 = 13 := by decide
theorem r594 : shortcutStep^[31] 71533854899 = 1433909830 ∧ oddc 31 71533854899 = 16 := by decide
theorem r595 : shortcutStep^[19] 4243830130 = 5900864 ∧ oddc 19 4243830130 = 6 := by decide
theorem r596 : shortcutStep^[19] 38194471169 = 159323327 ∧ oddc 19 38194471169 = 7 := by decide
theorem r597 : shortcutStep^[30] 3974103316 = 655652 ∧ oddc 30 3974103316 = 11 := by decide
theorem r598 : shortcutStep^[30] 35766929843 = 159323327 ∧ oddc 30 35766929843 = 14 := by decide
theorem r599 : shortcutStep^[31] 7948206091 = 655652 ∧ oddc 31 7948206091 = 11 := by decide
theorem r600 : shortcutStep^[31] 71533854818 = 1433909830 ∧ oddc 31 71533854818 = 16 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (7948206100 + 19327352832*m)) :
    P (7948206100 + 19327352832*m) ↔ P (9*(7948206100 + 19327352832*m) - 1) := by
  have hB : Bottom (7948206100 + 19327352832*m) := Or.inl ((mod_fact 7948206100 19327352832 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (7948206100 + 19327352832*m) ↔ P (5900864 + 14348907*m) := form_run hp 7948206100 31 13 5900864 2 19327352832 14348907 m r593.1 r593.2 (by norm_num) (by norm_num)
  have s9 : P (71533854899 + 173946175488*m) ↔ P (1433909830 + 3486784401*m) := form_run hp 71533854899 31 16 1433909830 4 173946175488 3486784401 m r594.1 r594.2 (by norm_num) (by norm_num)
  have q1 : P (4243830130 + 10319560704*m) ↔ P (38194471169 + 92876046336*m) := by
    rw [← nine 4243830130 10319560704 38194471169 92876046336 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 4243830130 10319560704 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 4243830130 10319560704 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (4243830130 + 10319560704*m) ↔ P (5900864 + 14348907*m) := form_run hp 4243830130 19 6 5900864 9 10319560704 14348907 m r595.1 r595.2 (by norm_num) (by norm_num)
  have up1 : P (38194471169 + 92876046336*m) ↔ P (159323327 + 387420489*m) := form_run hp 38194471169 19 7 159323327 11 92876046336 387420489 m r596.1 r596.2 (by norm_num) (by norm_num)
  have t1 : P (5900864 + 14348907*m) ↔ P (159323327 + 387420489*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (3974103316 + 9663676416*m) ↔ P (35766929843 + 86973087744*m) := by
    rw [← nine 3974103316 9663676416 35766929843 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 3974103316 9663676416 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 3974103316 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (3974103316 + 9663676416*m) ↔ P (655652 + 1594323*m) := form_run hp 3974103316 30 11 655652 2 9663676416 1594323 m r597.1 r597.2 (by norm_num) (by norm_num)
  have up2 : P (35766929843 + 86973087744*m) ↔ P (159323327 + 387420489*m) := form_run hp 35766929843 30 14 159323327 4 86973087744 387420489 m r598.1 r598.2 (by norm_num) (by norm_num)
  have t2 : P (159323327 + 387420489*m) ↔ P (655652 + 1594323*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (7948206091 + 19327352832*m) ↔ P (71533854818 + 173946175488*m) := by
    rw [← nine 7948206091 19327352832 71533854818 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 7948206091 19327352832 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 7948206091 19327352832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (7948206091 + 19327352832*m) ↔ P (655652 + 1594323*m) := form_run hp 7948206091 31 11 655652 2 19327352832 1594323 m r599.1 r599.2 (by norm_num) (by norm_num)
  have up3 : P (71533854818 + 173946175488*m) ↔ P (1433909830 + 3486784401*m) := form_run hp 71533854818 31 16 1433909830 4 173946175488 3486784401 m r600.1 r600.2 (by norm_num) (by norm_num)
  have t3 : P (655652 + 1594323*m) ↔ P (1433909830 + 3486784401*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 7948206100 19327352832 71533854899 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c4608_1895

/-! ### Class n = 2435 mod 4608  (B = 10213130260 + 19327352832 m), 3 helpers -/
namespace c4608_2435
theorem r601 : shortcutStep^[31] 10213130260 = 2527460 ∧ oddc 31 10213130260 = 12 := by decide
theorem r602 : shortcutStep^[31] 91918172339 = 204724154 ∧ oddc 31 91918172339 = 14 := by decide
theorem r603 : shortcutStep^[22] 1615749067 = 2527460 ∧ oddc 22 1615749067 = 8 := by decide
theorem r604 : shortcutStep^[22] 14541741602 = 68241383 ∧ oddc 22 14541741602 = 9 := by decide
theorem r605 : shortcutStep^[22] 1615749076 = 68241386 ∧ oddc 22 1615749076 = 11 := by decide
theorem r606 : shortcutStep^[22] 14541741683 = 68241383 ∧ oddc 22 14541741683 = 9 := by decide
theorem r607 : shortcutStep^[31] 10213130251 = 68241386 ∧ oddc 31 10213130251 = 15 := by decide
theorem r608 : shortcutStep^[31] 91918172258 = 204724154 ∧ oddc 31 91918172258 = 14 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (10213130260 + 19327352832*m)) :
    P (10213130260 + 19327352832*m) ↔ P (9*(10213130260 + 19327352832*m) - 1) := by
  have hB : Bottom (10213130260 + 19327352832*m) := Or.inl ((mod_fact 10213130260 19327352832 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (10213130260 + 19327352832*m) ↔ P (2527460 + 4782969*m) := form_run hp 10213130260 31 12 2527460 2 19327352832 4782969 m r601.1 r601.2 (by norm_num) (by norm_num)
  have s9 : P (91918172339 + 173946175488*m) ↔ P (204724154 + 387420489*m) := form_run hp 91918172339 31 14 204724154 4 173946175488 387420489 m r602.1 r602.2 (by norm_num) (by norm_num)
  have q1 : P (1615749067 + 3057647616*m) ↔ P (14541741602 + 27518828544*m) := by
    rw [← nine 1615749067 3057647616 14541741602 27518828544 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1615749067 3057647616 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1615749067 3057647616 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (1615749067 + 3057647616*m) ↔ P (2527460 + 4782969*m) := form_run hp 1615749067 22 8 2527460 6 3057647616 4782969 m r603.1 r603.2 (by norm_num) (by norm_num)
  have up1 : P (14541741602 + 27518828544*m) ↔ P (68241383 + 129140163*m) := form_run hp 14541741602 22 9 68241383 8 27518828544 129140163 m r604.1 r604.2 (by norm_num) (by norm_num)
  have t1 : P (2527460 + 4782969*m) ↔ P (68241383 + 129140163*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (1615749076 + 3057647616*m) ↔ P (14541741683 + 27518828544*m) := by
    rw [← nine 1615749076 3057647616 14541741683 27518828544 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1615749076 3057647616 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1615749076 3057647616 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (1615749076 + 3057647616*m) ↔ P (68241386 + 129140163*m) := form_run hp 1615749076 22 11 68241386 6 3057647616 129140163 m r605.1 r605.2 (by norm_num) (by norm_num)
  have up2 : P (14541741683 + 27518828544*m) ↔ P (68241383 + 129140163*m) := form_run hp 14541741683 22 9 68241383 8 27518828544 129140163 m r606.1 r606.2 (by norm_num) (by norm_num)
  have t2 : P (68241383 + 129140163*m) ↔ P (68241386 + 129140163*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (10213130251 + 19327352832*m) ↔ P (91918172258 + 173946175488*m) := by
    rw [← nine 10213130251 19327352832 91918172258 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 10213130251 19327352832 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 10213130251 19327352832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (10213130251 + 19327352832*m) ↔ P (68241386 + 129140163*m) := form_run hp 10213130251 31 15 68241386 2 19327352832 129140163 m r607.1 r607.2 (by norm_num) (by norm_num)
  have up3 : P (91918172258 + 173946175488*m) ↔ P (204724154 + 387420489*m) := form_run hp 91918172258 31 14 204724154 4 173946175488 387420489 m r608.1 r608.2 (by norm_num) (by norm_num)
  have t3 : P (68241386 + 129140163*m) ↔ P (204724154 + 387420489*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 10213130260 19327352832 91918172339 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c4608_2435

/-! ### Class n = 3623 mod 4608  (B = 15195963412 + 19327352832 m), 2 helpers -/
namespace c4608_3623
theorem r609 : shortcutStep^[31] 15195963412 = 3760568 ∧ oddc 31 15195963412 = 12 := by decide
theorem r610 : shortcutStep^[31] 136763670707 = 2741453981 ∧ oddc 31 136763670707 = 16 := by decide
theorem r611 : shortcutStep^[23] 534233035 = 11281706 ∧ oddc 23 534233035 = 11 := by decide
theorem r612 : shortcutStep^[23] 4808097314 = 3760568 ∧ oddc 23 4808097314 = 8 := by decide
theorem r613 : shortcutStep^[31] 15195963403 = 11281706 ∧ oddc 31 15195963403 = 13 := by decide
theorem r614 : shortcutStep^[31] 136763670626 = 2741453981 ∧ oddc 31 136763670626 = 16 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (15195963412 + 19327352832*m)) :
    P (15195963412 + 19327352832*m) ↔ P (9*(15195963412 + 19327352832*m) - 1) := by
  have hB : Bottom (15195963412 + 19327352832*m) := Or.inl ((mod_fact 15195963412 19327352832 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (15195963412 + 19327352832*m) ↔ P (3760568 + 4782969*m) := form_run hp 15195963412 31 12 3760568 2 19327352832 4782969 m r609.1 r609.2 (by norm_num) (by norm_num)
  have s9 : P (136763670707 + 173946175488*m) ↔ P (2741453981 + 3486784401*m) := form_run hp 136763670707 31 16 2741453981 4 173946175488 3486784401 m r610.1 r610.2 (by norm_num) (by norm_num)
  have q1 : P (534233035 + 679477248*m) ↔ P (4808097314 + 6115295232*m) := by
    rw [← nine 534233035 679477248 4808097314 6115295232 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 534233035 679477248 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 534233035 679477248 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (534233035 + 679477248*m) ↔ P (11281706 + 14348907*m) := form_run hp 534233035 23 11 11281706 4 679477248 14348907 m r611.1 r611.2 (by norm_num) (by norm_num)
  have up1 : P (4808097314 + 6115295232*m) ↔ P (3760568 + 4782969*m) := form_run hp 4808097314 23 8 3760568 6 6115295232 4782969 m r612.1 r612.2 (by norm_num) (by norm_num)
  have t1 : P (3760568 + 4782969*m) ↔ P (11281706 + 14348907*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (15195963403 + 19327352832*m) ↔ P (136763670626 + 173946175488*m) := by
    rw [← nine 15195963403 19327352832 136763670626 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 15195963403 19327352832 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 15195963403 19327352832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (15195963403 + 19327352832*m) ↔ P (11281706 + 14348907*m) := form_run hp 15195963403 31 13 11281706 2 19327352832 14348907 m r613.1 r613.2 (by norm_num) (by norm_num)
  have up2 : P (136763670626 + 173946175488*m) ↔ P (2741453981 + 3486784401*m) := form_run hp 136763670626 31 16 2741453981 4 173946175488 3486784401 m r614.1 r614.2 (by norm_num) (by norm_num)
  have t2 : P (11281706 + 14348907*m) ↔ P (2741453981 + 3486784401*m) := lo2.symm.trans (q2.trans up2)
  rw [nine 15195963412 19327352832 136763670707 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c4608_3623

/-! ### Class n = 4019 mod 4608  (B = 16856907796 + 19327352832 m), 9 helpers -/
namespace c4608_4019
theorem r615 : shortcutStep^[31] 16856907796 = 12514814 ∧ oddc 31 16856907796 = 13 := by decide
theorem r616 : shortcutStep^[31] 151712170163 = 112633316 ∧ oddc 31 151712170163 = 13 := by decide
theorem r617 : shortcutStep^[12] 210949291 = 12514814 ∧ oddc 12 210949291 = 5 := by decide
theorem r618 : shortcutStep^[12] 1898543618 = 337899977 ∧ oddc 12 1898543618 = 6 := by decide
theorem r619 : shortcutStep^[22] 2666815732 = 37544444 ∧ oddc 22 2666815732 = 10 := by decide
theorem r620 : shortcutStep^[22] 24001341587 = 337899977 ∧ oddc 22 24001341587 = 10 := by decide
theorem r621 : shortcutStep^[9] 8789554 = 4171607 ∧ oddc 9 8789554 = 5 := by decide
theorem r622 : shortcutStep^[9] 79105985 = 37544444 ∧ oddc 9 79105985 = 5 := by decide
theorem r623 : shortcutStep^[9] 26368660 = 4171607 ∧ oddc 9 26368660 = 4 := by decide
theorem r624 : shortcutStep^[9] 237317939 = 37544440 ∧ oddc 9 237317939 = 4 := by decide
theorem r625 : shortcutStep^[29] 12642680980 = 37544440 ∧ oddc 29 12642680980 = 13 := by decide
theorem r626 : shortcutStep^[29] 113784128819 = 337899950 ∧ oddc 29 113784128819 = 13 := by decide
theorem r627 : shortcutStep^[9] 711953803 = 1013699852 ∧ oddc 9 711953803 = 6 := by decide
theorem r628 : shortcutStep^[9] 6407584226 = 337899950 ∧ oddc 9 6407584226 = 3 := by decide
theorem r629 : shortcutStep^[23] 16000893163 = 1013699852 ∧ oddc 23 16000893163 = 12 := by decide
theorem r630 : shortcutStep^[23] 144008038466 = 9123298643 ∧ oddc 23 144008038466 = 12 := by decide
theorem r631 : shortcutStep^[12] 1898543476 = 12514813 ∧ oddc 12 1898543476 = 3 := by decide
theorem r632 : shortcutStep^[12] 17086891283 = 9123298643 ∧ oddc 12 17086891283 = 7 := by decide
theorem r633 : shortcutStep^[31] 16856907787 = 12514813 ∧ oddc 31 16856907787 = 13 := by decide
theorem r634 : shortcutStep^[31] 151712170082 = 112633316 ∧ oddc 31 151712170082 = 13 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (16856907796 + 19327352832*m)) :
    P (16856907796 + 19327352832*m) ↔ P (9*(16856907796 + 19327352832*m) - 1) := by
  have hB : Bottom (16856907796 + 19327352832*m) := Or.inl ((mod_fact 16856907796 19327352832 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (16856907796 + 19327352832*m) ↔ P (12514814 + 14348907*m) := form_run hp 16856907796 31 13 12514814 2 19327352832 14348907 m r615.1 r615.2 (by norm_num) (by norm_num)
  have s9 : P (151712170163 + 173946175488*m) ↔ P (112633316 + 129140163*m) := form_run hp 151712170163 31 13 112633316 4 173946175488 129140163 m r616.1 r616.2 (by norm_num) (by norm_num)
  have q1 : P (210949291 + 241864704*m) ↔ P (1898543618 + 2176782336*m) := by
    rw [← nine 210949291 241864704 1898543618 2176782336 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 210949291 241864704 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 210949291 241864704 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (210949291 + 241864704*m) ↔ P (12514814 + 14348907*m) := form_run hp 210949291 12 5 12514814 10 241864704 14348907 m r617.1 r617.2 (by norm_num) (by norm_num)
  have up1 : P (1898543618 + 2176782336*m) ↔ P (337899977 + 387420489*m) := form_run hp 1898543618 12 6 337899977 12 2176782336 387420489 m r618.1 r618.2 (by norm_num) (by norm_num)
  have t1 : P (12514814 + 14348907*m) ↔ P (337899977 + 387420489*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (2666815732 + 3057647616*m) ↔ P (24001341587 + 27518828544*m) := by
    rw [← nine 2666815732 3057647616 24001341587 27518828544 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 2666815732 3057647616 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 2666815732 3057647616 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (2666815732 + 3057647616*m) ↔ P (37544444 + 43046721*m) := form_run hp 2666815732 22 10 37544444 6 3057647616 43046721 m r619.1 r619.2 (by norm_num) (by norm_num)
  have up2 : P (24001341587 + 27518828544*m) ↔ P (337899977 + 387420489*m) := form_run hp 24001341587 22 10 337899977 8 27518828544 387420489 m r620.1 r620.2 (by norm_num) (by norm_num)
  have t2 : P (337899977 + 387420489*m) ↔ P (37544444 + 43046721*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (8789554 + 10077696*m) ↔ P (79105985 + 90699264*m) := by
    rw [← nine 8789554 10077696 79105985 90699264 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 8789554 10077696 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 8789554 10077696 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (8789554 + 10077696*m) ↔ P (4171607 + 4782969*m) := form_run hp 8789554 9 5 4171607 9 10077696 4782969 m r621.1 r621.2 (by norm_num) (by norm_num)
  have up3 : P (79105985 + 90699264*m) ↔ P (37544444 + 43046721*m) := form_run hp 79105985 9 5 37544444 11 90699264 43046721 m r622.1 r622.2 (by norm_num) (by norm_num)
  have t3 : P (37544444 + 43046721*m) ↔ P (4171607 + 4782969*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (26368660 + 30233088*m) ↔ P (237317939 + 272097792*m) := by
    rw [← nine 26368660 30233088 237317939 272097792 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 26368660 30233088 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 26368660 30233088 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (26368660 + 30233088*m) ↔ P (4171607 + 4782969*m) := form_run hp 26368660 9 4 4171607 10 30233088 4782969 m r623.1 r623.2 (by norm_num) (by norm_num)
  have up4 : P (237317939 + 272097792*m) ↔ P (37544440 + 43046721*m) := form_run hp 237317939 9 4 37544440 12 272097792 43046721 m r624.1 r624.2 (by norm_num) (by norm_num)
  have t4 : P (4171607 + 4782969*m) ↔ P (37544440 + 43046721*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (12642680980 + 14495514624*m) ↔ P (113784128819 + 130459631616*m) := by
    rw [← nine 12642680980 14495514624 113784128819 130459631616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 12642680980 14495514624 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 12642680980 14495514624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (12642680980 + 14495514624*m) ↔ P (37544440 + 43046721*m) := form_run hp 12642680980 29 13 37544440 3 14495514624 43046721 m r625.1 r625.2 (by norm_num) (by norm_num)
  have up5 : P (113784128819 + 130459631616*m) ↔ P (337899950 + 387420489*m) := form_run hp 113784128819 29 13 337899950 5 130459631616 387420489 m r626.1 r626.2 (by norm_num) (by norm_num)
  have t5 : P (37544440 + 43046721*m) ↔ P (337899950 + 387420489*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (711953803 + 816293376*m) ↔ P (6407584226 + 7346640384*m) := by
    rw [← nine 711953803 816293376 6407584226 7346640384 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 711953803 816293376 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 711953803 816293376 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (711953803 + 816293376*m) ↔ P (1013699852 + 1162261467*m) := form_run hp 711953803 9 6 1013699852 13 816293376 1162261467 m r627.1 r627.2 (by norm_num) (by norm_num)
  have up6 : P (6407584226 + 7346640384*m) ↔ P (337899950 + 387420489*m) := form_run hp 6407584226 9 3 337899950 15 7346640384 387420489 m r628.1 r628.2 (by norm_num) (by norm_num)
  have t6 : P (337899950 + 387420489*m) ↔ P (1013699852 + 1162261467*m) := up6.symm.trans (q6.symm.trans lo6)
  have q7 : P (16000893163 + 18345885696*m) ↔ P (144008038466 + 165112971264*m) := by
    rw [← nine 16000893163 18345885696 144008038466 165112971264 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 16000893163 18345885696 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 16000893163 18345885696 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (16000893163 + 18345885696*m) ↔ P (1013699852 + 1162261467*m) := form_run hp 16000893163 23 12 1013699852 7 18345885696 1162261467 m r629.1 r629.2 (by norm_num) (by norm_num)
  have up7 : P (144008038466 + 165112971264*m) ↔ P (9123298643 + 10460353203*m) := form_run hp 144008038466 23 12 9123298643 9 165112971264 10460353203 m r630.1 r630.2 (by norm_num) (by norm_num)
  have t7 : P (1013699852 + 1162261467*m) ↔ P (9123298643 + 10460353203*m) := lo7.symm.trans (q7.trans up7)
  have q8 : P (1898543476 + 2176782336*m) ↔ P (17086891283 + 19591041024*m) := by
    rw [← nine 1898543476 2176782336 17086891283 19591041024 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1898543476 2176782336 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1898543476 2176782336 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo8 : P (1898543476 + 2176782336*m) ↔ P (12514813 + 14348907*m) := form_run hp 1898543476 12 3 12514813 12 2176782336 14348907 m r631.1 r631.2 (by norm_num) (by norm_num)
  have up8 : P (17086891283 + 19591041024*m) ↔ P (9123298643 + 10460353203*m) := form_run hp 17086891283 12 7 9123298643 14 19591041024 10460353203 m r632.1 r632.2 (by norm_num) (by norm_num)
  have t8 : P (9123298643 + 10460353203*m) ↔ P (12514813 + 14348907*m) := up8.symm.trans (q8.symm.trans lo8)
  have q9 : P (16856907787 + 19327352832*m) ↔ P (151712170082 + 173946175488*m) := by
    rw [← nine 16856907787 19327352832 151712170082 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 16856907787 19327352832 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 16856907787 19327352832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo9 : P (16856907787 + 19327352832*m) ↔ P (12514813 + 14348907*m) := form_run hp 16856907787 31 13 12514813 2 19327352832 14348907 m r633.1 r633.2 (by norm_num) (by norm_num)
  have up9 : P (151712170082 + 173946175488*m) ↔ P (112633316 + 129140163*m) := form_run hp 151712170082 31 13 112633316 4 173946175488 129140163 m r634.1 r634.2 (by norm_num) (by norm_num)
  have t9 : P (12514813 + 14348907*m) ↔ P (112633316 + 129140163*m) := lo9.symm.trans (q9.trans up9)
  rw [nine 16856907796 19327352832 151712170163 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (t8.trans (t9.trans (s9.symm))))))))))
end c4608_4019

/-! ### Class n = 4073 mod 4608  (B = 17083400212 + 19327352832 m), 7 helpers -/
namespace c4608_4073
theorem r635 : shortcutStep^[31] 17083400212 = 114146684 ∧ oddc 31 17083400212 = 15 := by decide
theorem r636 : shortcutStep^[31] 153750601907 = 114146678 ∧ oddc 31 153750601907 = 13 := by decide
theorem r637 : shortcutStep^[27] 3203137675 = 114146684 ∧ oddc 27 3203137675 = 14 := by decide
theorem r638 : shortcutStep^[27] 28828239074 = 342440050 ∧ oddc 27 28828239074 = 13 := by decide
theorem r639 : shortcutStep^[25] 266928139 = 4227659 ∧ oddc 25 266928139 = 12 := by decide
theorem r640 : shortcutStep^[25] 2402353250 = 342440050 ∧ oddc 25 2402353250 = 14 := by decide
theorem r641 : shortcutStep^[25] 2402353396 = 4227659 ∧ oddc 25 2402353396 = 10 := by decide
theorem r642 : shortcutStep^[25] 21621180563 = 38048896 ∧ oddc 25 21621180563 = 10 := by decide
theorem r643 : shortcutStep^[26] 4804706674 = 38048896 ∧ oddc 26 4804706674 = 12 := by decide
theorem r644 : shortcutStep^[26] 43242360065 = 4227655 ∧ oddc 26 43242360065 = 8 := by decide
theorem r645 : shortcutStep^[30] 8541700210 = 4227655 ∧ oddc 30 8541700210 = 12 := by decide
theorem r646 : shortcutStep^[30] 76875301889 = 1027320104 ∧ oddc 30 76875301889 = 15 := by decide
theorem r647 : shortcutStep^[30] 8541700219 = 1027320104 ∧ oddc 30 8541700219 = 17 := by decide
theorem r648 : shortcutStep^[30] 76875301970 = 9245880908 ∧ oddc 30 76875301970 = 17 := by decide
theorem r649 : shortcutStep^[23] 16215884011 = 114146678 ∧ oddc 23 16215884011 = 10 := by decide
theorem r650 : shortcutStep^[23] 145942956098 = 9245880908 ∧ oddc 23 145942956098 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (17083400212 + 19327352832*m)) :
    P (17083400212 + 19327352832*m) ↔ P (9*(17083400212 + 19327352832*m) - 1) := by
  have hB : Bottom (17083400212 + 19327352832*m) := Or.inl ((mod_fact 17083400212 19327352832 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (17083400212 + 19327352832*m) ↔ P (114146684 + 129140163*m) := form_run hp 17083400212 31 15 114146684 2 19327352832 129140163 m r635.1 r635.2 (by norm_num) (by norm_num)
  have s9 : P (153750601907 + 173946175488*m) ↔ P (114146678 + 129140163*m) := form_run hp 153750601907 31 13 114146678 4 173946175488 129140163 m r636.1 r636.2 (by norm_num) (by norm_num)
  have q1 : P (3203137675 + 3623878656*m) ↔ P (28828239074 + 32614907904*m) := by
    rw [← nine 3203137675 3623878656 28828239074 32614907904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 3203137675 3623878656 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 3203137675 3623878656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (3203137675 + 3623878656*m) ↔ P (114146684 + 129140163*m) := form_run hp 3203137675 27 14 114146684 3 3623878656 129140163 m r637.1 r637.2 (by norm_num) (by norm_num)
  have up1 : P (28828239074 + 32614907904*m) ↔ P (342440050 + 387420489*m) := form_run hp 28828239074 27 13 342440050 5 32614907904 387420489 m r638.1 r638.2 (by norm_num) (by norm_num)
  have t1 : P (114146684 + 129140163*m) ↔ P (342440050 + 387420489*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (266928139 + 301989888*m) ↔ P (2402353250 + 2717908992*m) := by
    rw [← nine 266928139 301989888 2402353250 2717908992 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 266928139 301989888 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 266928139 301989888 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (266928139 + 301989888*m) ↔ P (4227659 + 4782969*m) := form_run hp 266928139 25 12 4227659 2 301989888 4782969 m r639.1 r639.2 (by norm_num) (by norm_num)
  have up2 : P (2402353250 + 2717908992*m) ↔ P (342440050 + 387420489*m) := form_run hp 2402353250 25 14 342440050 4 2717908992 387420489 m r640.1 r640.2 (by norm_num) (by norm_num)
  have t2 : P (342440050 + 387420489*m) ↔ P (4227659 + 4782969*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (2402353396 + 2717908992*m) ↔ P (21621180563 + 24461180928*m) := by
    rw [← nine 2402353396 2717908992 21621180563 24461180928 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 2402353396 2717908992 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 2402353396 2717908992 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (2402353396 + 2717908992*m) ↔ P (4227659 + 4782969*m) := form_run hp 2402353396 25 10 4227659 4 2717908992 4782969 m r641.1 r641.2 (by norm_num) (by norm_num)
  have up3 : P (21621180563 + 24461180928*m) ↔ P (38048896 + 43046721*m) := form_run hp 21621180563 25 10 38048896 6 24461180928 43046721 m r642.1 r642.2 (by norm_num) (by norm_num)
  have t3 : P (4227659 + 4782969*m) ↔ P (38048896 + 43046721*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (4804706674 + 5435817984*m) ↔ P (43242360065 + 48922361856*m) := by
    rw [← nine 4804706674 5435817984 43242360065 48922361856 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 4804706674 5435817984 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 4804706674 5435817984 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (4804706674 + 5435817984*m) ↔ P (38048896 + 43046721*m) := form_run hp 4804706674 26 12 38048896 4 5435817984 43046721 m r643.1 r643.2 (by norm_num) (by norm_num)
  have up4 : P (43242360065 + 48922361856*m) ↔ P (4227655 + 4782969*m) := form_run hp 43242360065 26 8 4227655 6 48922361856 4782969 m r644.1 r644.2 (by norm_num) (by norm_num)
  have t4 : P (38048896 + 43046721*m) ↔ P (4227655 + 4782969*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (8541700210 + 9663676416*m) ↔ P (76875301889 + 86973087744*m) := by
    rw [← nine 8541700210 9663676416 76875301889 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 8541700210 9663676416 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 8541700210 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (8541700210 + 9663676416*m) ↔ P (4227655 + 4782969*m) := form_run hp 8541700210 30 12 4227655 2 9663676416 4782969 m r645.1 r645.2 (by norm_num) (by norm_num)
  have up5 : P (76875301889 + 86973087744*m) ↔ P (1027320104 + 1162261467*m) := form_run hp 76875301889 30 15 1027320104 4 86973087744 1162261467 m r646.1 r646.2 (by norm_num) (by norm_num)
  have t5 : P (4227655 + 4782969*m) ↔ P (1027320104 + 1162261467*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (8541700219 + 9663676416*m) ↔ P (76875301970 + 86973087744*m) := by
    rw [← nine 8541700219 9663676416 76875301970 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 8541700219 9663676416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 8541700219 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (8541700219 + 9663676416*m) ↔ P (1027320104 + 1162261467*m) := form_run hp 8541700219 30 17 1027320104 2 9663676416 1162261467 m r647.1 r647.2 (by norm_num) (by norm_num)
  have up6 : P (76875301970 + 86973087744*m) ↔ P (9245880908 + 10460353203*m) := form_run hp 76875301970 30 17 9245880908 4 86973087744 10460353203 m r648.1 r648.2 (by norm_num) (by norm_num)
  have t6 : P (1027320104 + 1162261467*m) ↔ P (9245880908 + 10460353203*m) := lo6.symm.trans (q6.trans up6)
  have q7 : P (16215884011 + 18345885696*m) ↔ P (145942956098 + 165112971264*m) := by
    rw [← nine 16215884011 18345885696 145942956098 165112971264 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 16215884011 18345885696 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 16215884011 18345885696 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (16215884011 + 18345885696*m) ↔ P (114146678 + 129140163*m) := form_run hp 16215884011 23 10 114146678 7 18345885696 129140163 m r649.1 r649.2 (by norm_num) (by norm_num)
  have up7 : P (145942956098 + 165112971264*m) ↔ P (9245880908 + 10460353203*m) := form_run hp 145942956098 23 12 9245880908 9 165112971264 10460353203 m r650.1 r650.2 (by norm_num) (by norm_num)
  have t7 : P (9245880908 + 10460353203*m) ↔ P (114146678 + 129140163*m) := up7.symm.trans (q7.symm.trans lo7)
  rw [nine 17083400212 19327352832 153750601907 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (s9.symm))))))))
end c4608_4073

/-! ### Class n = 4199 mod 4608  (B = 17611882516 + 19327352832 m), 6 helpers -/
namespace c4608_4199
theorem r651 : shortcutStep^[31] 17611882516 = 39225953 ∧ oddc 31 17611882516 = 14 := by decide
theorem r652 : shortcutStep^[31] 158506942643 = 9531906092 ∧ oddc 31 158506942643 = 17 := by decide
theorem r653 : shortcutStep^[28] 6604456267 = 13075319 ∧ oddc 28 6604456267 = 12 := by decide
theorem r654 : shortcutStep^[28] 59440106402 = 39225953 ∧ oddc 28 59440106402 = 11 := by decide
theorem r655 : shortcutStep^[10] 18366427 = 13075319 ∧ oddc 10 18366427 = 6 := by decide
theorem r656 : shortcutStep^[10] 165297842 = 13075318 ∧ oddc 10 165297842 = 4 := by decide
theorem r657 : shortcutStep^[25] 275185675 = 4358441 ∧ oddc 25 275185675 = 12 := by decide
theorem r658 : shortcutStep^[25] 2476671074 = 13075318 ∧ oddc 25 2476671074 = 11 := by decide
theorem r659 : shortcutStep^[17] 261211348 = 4358441 ∧ oddc 17 261211348 = 7 := by decide
theorem r660 : shortcutStep^[17] 2350902131 = 13075316 ∧ oddc 17 2350902131 = 6 := by decide
theorem r661 : shortcutStep^[11] 110198548 = 484271 ∧ oddc 11 110198548 = 2 := by decide
theorem r662 : shortcutStep^[11] 991786931 = 13075316 ∧ oddc 11 991786931 = 3 := by decide
theorem r663 : shortcutStep^[31] 17611882507 = 484271 ∧ oddc 31 17611882507 = 10 := by decide
theorem r664 : shortcutStep^[31] 158506942562 = 9531906092 ∧ oddc 31 158506942562 = 17 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (17611882516 + 19327352832*m)) :
    P (17611882516 + 19327352832*m) ↔ P (9*(17611882516 + 19327352832*m) - 1) := by
  have hB : Bottom (17611882516 + 19327352832*m) := Or.inl ((mod_fact 17611882516 19327352832 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (17611882516 + 19327352832*m) ↔ P (39225953 + 43046721*m) := form_run hp 17611882516 31 14 39225953 2 19327352832 43046721 m r651.1 r651.2 (by norm_num) (by norm_num)
  have s9 : P (158506942643 + 173946175488*m) ↔ P (9531906092 + 10460353203*m) := form_run hp 158506942643 31 17 9531906092 4 173946175488 10460353203 m r652.1 r652.2 (by norm_num) (by norm_num)
  have q1 : P (6604456267 + 7247757312*m) ↔ P (59440106402 + 65229815808*m) := by
    rw [← nine 6604456267 7247757312 59440106402 65229815808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 6604456267 7247757312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 6604456267 7247757312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (6604456267 + 7247757312*m) ↔ P (13075319 + 14348907*m) := form_run hp 6604456267 28 12 13075319 3 7247757312 14348907 m r653.1 r653.2 (by norm_num) (by norm_num)
  have up1 : P (59440106402 + 65229815808*m) ↔ P (39225953 + 43046721*m) := form_run hp 59440106402 28 11 39225953 5 65229815808 43046721 m r654.1 r654.2 (by norm_num) (by norm_num)
  have t1 : P (39225953 + 43046721*m) ↔ P (13075319 + 14348907*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (18366427 + 20155392*m) ↔ P (165297842 + 181398528*m) := by
    rw [← nine 18366427 20155392 165297842 181398528 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 18366427 20155392 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 18366427 20155392 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (18366427 + 20155392*m) ↔ P (13075319 + 14348907*m) := form_run hp 18366427 10 6 13075319 9 20155392 14348907 m r655.1 r655.2 (by norm_num) (by norm_num)
  have up2 : P (165297842 + 181398528*m) ↔ P (13075318 + 14348907*m) := form_run hp 165297842 10 4 13075318 11 181398528 14348907 m r656.1 r656.2 (by norm_num) (by norm_num)
  have t2 : P (13075319 + 14348907*m) ↔ P (13075318 + 14348907*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (275185675 + 301989888*m) ↔ P (2476671074 + 2717908992*m) := by
    rw [← nine 275185675 301989888 2476671074 2717908992 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 275185675 301989888 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 275185675 301989888 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (275185675 + 301989888*m) ↔ P (4358441 + 4782969*m) := form_run hp 275185675 25 12 4358441 2 301989888 4782969 m r657.1 r657.2 (by norm_num) (by norm_num)
  have up3 : P (2476671074 + 2717908992*m) ↔ P (13075318 + 14348907*m) := form_run hp 2476671074 25 11 13075318 4 2717908992 14348907 m r658.1 r658.2 (by norm_num) (by norm_num)
  have t3 : P (13075318 + 14348907*m) ↔ P (4358441 + 4782969*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (261211348 + 286654464*m) ↔ P (2350902131 + 2579890176*m) := by
    rw [← nine 261211348 286654464 2350902131 2579890176 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 261211348 286654464 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 261211348 286654464 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (261211348 + 286654464*m) ↔ P (4358441 + 4782969*m) := form_run hp 261211348 17 7 4358441 7 286654464 4782969 m r659.1 r659.2 (by norm_num) (by norm_num)
  have up4 : P (2350902131 + 2579890176*m) ↔ P (13075316 + 14348907*m) := form_run hp 2350902131 17 6 13075316 9 2579890176 14348907 m r660.1 r660.2 (by norm_num) (by norm_num)
  have t4 : P (4358441 + 4782969*m) ↔ P (13075316 + 14348907*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (110198548 + 120932352*m) ↔ P (991786931 + 1088391168*m) := by
    rw [← nine 110198548 120932352 991786931 1088391168 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 110198548 120932352 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 110198548 120932352 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (110198548 + 120932352*m) ↔ P (484271 + 531441*m) := form_run hp 110198548 11 2 484271 10 120932352 531441 m r661.1 r661.2 (by norm_num) (by norm_num)
  have up5 : P (991786931 + 1088391168*m) ↔ P (13075316 + 14348907*m) := form_run hp 991786931 11 3 13075316 12 1088391168 14348907 m r662.1 r662.2 (by norm_num) (by norm_num)
  have t5 : P (13075316 + 14348907*m) ↔ P (484271 + 531441*m) := up5.symm.trans (q5.symm.trans lo5)
  have q6 : P (17611882507 + 19327352832*m) ↔ P (158506942562 + 173946175488*m) := by
    rw [← nine 17611882507 19327352832 158506942562 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 17611882507 19327352832 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 17611882507 19327352832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (17611882507 + 19327352832*m) ↔ P (484271 + 531441*m) := form_run hp 17611882507 31 10 484271 2 19327352832 531441 m r663.1 r663.2 (by norm_num) (by norm_num)
  have up6 : P (158506942562 + 173946175488*m) ↔ P (9531906092 + 10460353203*m) := form_run hp 158506942562 31 17 9531906092 4 173946175488 10460353203 m r664.1 r664.2 (by norm_num) (by norm_num)
  have t6 : P (484271 + 531441*m) ↔ P (9531906092 + 10460353203*m) := lo6.symm.trans (q6.trans up6)
  rw [nine 17611882516 19327352832 158506942643 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (s9.symm)))))))
end c4608_4199

/-! ### Class n = 131 mod 9216  (B = 549453844 + 38654705664 m), 1 helpers -/
namespace c9216_131
theorem r665 : shortcutStep^[32] 549453844 = 67988 ∧ oddc 32 549453844 = 12 := by decide
theorem r666 : shortcutStep^[32] 4945084595 = 5506955 ∧ oddc 32 4945084595 = 14 := by decide
theorem r667 : shortcutStep^[29] 206045236 = 67988 ∧ oddc 29 206045236 = 11 := by decide
theorem r668 : shortcutStep^[29] 1854407123 = 5506955 ∧ oddc 29 1854407123 = 13 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (549453844 + 38654705664*m)) :
    P (549453844 + 38654705664*m) ↔ P (9*(549453844 + 38654705664*m) - 1) := by
  have hB : Bottom (549453844 + 38654705664*m) := Or.inl ((mod_fact 549453844 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (549453844 + 38654705664*m) ↔ P (67988 + 4782969*m) := form_run hp 549453844 32 12 67988 2 38654705664 4782969 m r665.1 r665.2 (by norm_num) (by norm_num)
  have s9 : P (4945084595 + 347892350976*m) ↔ P (5506955 + 387420489*m) := form_run hp 4945084595 32 14 5506955 4 347892350976 387420489 m r666.1 r666.2 (by norm_num) (by norm_num)
  have q1 : P (206045236 + 14495514624*m) ↔ P (1854407123 + 130459631616*m) := by
    rw [← nine 206045236 14495514624 1854407123 130459631616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 206045236 14495514624 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 206045236 14495514624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (206045236 + 14495514624*m) ↔ P (67988 + 4782969*m) := form_run hp 206045236 29 11 67988 3 14495514624 4782969 m r667.1 r667.2 (by norm_num) (by norm_num)
  have up1 : P (1854407123 + 130459631616*m) ↔ P (5506955 + 387420489*m) := form_run hp 1854407123 29 13 5506955 5 130459631616 387420489 m r668.1 r668.2 (by norm_num) (by norm_num)
  have t1 : P (67988 + 4782969*m) ↔ P (5506955 + 387420489*m) := lo1.symm.trans (q1.trans up1)
  rw [nine 549453844 38654705664 4945084595 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (s9.symm))
end c9216_131

end CollatzConjecture.ThreeRow224Height20p6
