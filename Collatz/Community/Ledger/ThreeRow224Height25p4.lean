import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 224 at the original Three wallet, exact height 25: class theorems, part 4 of 6

Generated chain certificates consumed by `ThreeRow224Height25.q224_height25`; see that file. -/

namespace CollatzConjecture.ThreeRow224Height25p4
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

/-! ### Class n = 3529 mod 4608  (B = 473654362132 + 618475290624 m), 2 helpers -/
namespace c4608_3529
theorem r331 : shortcutStep^[36] 473654362132 = 296702888 ∧ oddc 36 473654362132 = 16 := by decide
theorem r332 : shortcutStep^[36] 4262889259187 = 8010977966 ∧ oddc 36 4262889259187 = 17 := by decide
theorem r333 : shortcutStep^[34] 355240772011 = 296702888 ∧ oddc 34 355240772011 = 15 := by decide
theorem r334 : shortcutStep^[34] 3197166948098 = 2670325991 ∧ oddc 34 3197166948098 = 15 := by decide
theorem r335 : shortcutStep^[36] 473654362123 = 2670325991 ∧ oddc 36 473654362123 = 18 := by decide
theorem r336 : shortcutStep^[36] 4262889259106 = 8010977966 ∧ oddc 36 4262889259106 = 17 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (473654362132 + 618475290624*m)) :
    P (473654362132 + 618475290624*m) ↔ P (9*(473654362132 + 618475290624*m) - 1) := by
  have hB : Bottom (473654362132 + 618475290624*m) := Or.inl ((mod_fact 473654362132 618475290624 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (473654362132 + 618475290624*m) ↔ P (296702888 + 387420489*m) := form_run hp 473654362132 36 16 296702888 2 618475290624 387420489 m r331.1 r331.2 (by norm_num) (by norm_num)
  have s9 : P (4262889259187 + 5566277615616*m) ↔ P (8010977966 + 10460353203*m) := form_run hp 4262889259187 36 17 8010977966 4 5566277615616 10460353203 m r332.1 r332.2 (by norm_num) (by norm_num)
  have q1 : P (355240772011 + 463856467968*m) ↔ P (3197166948098 + 4174708211712*m) := by
    rw [← nine 355240772011 463856467968 3197166948098 4174708211712 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 355240772011 463856467968 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 355240772011 463856467968 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (355240772011 + 463856467968*m) ↔ P (296702888 + 387420489*m) := form_run hp 355240772011 34 15 296702888 3 463856467968 387420489 m r333.1 r333.2 (by norm_num) (by norm_num)
  have up1 : P (3197166948098 + 4174708211712*m) ↔ P (2670325991 + 3486784401*m) := form_run hp 3197166948098 34 15 2670325991 5 4174708211712 3486784401 m r334.1 r334.2 (by norm_num) (by norm_num)
  have t1 : P (296702888 + 387420489*m) ↔ P (2670325991 + 3486784401*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (473654362123 + 618475290624*m) ↔ P (4262889259106 + 5566277615616*m) := by
    rw [← nine 473654362123 618475290624 4262889259106 5566277615616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 473654362123 618475290624 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 473654362123 618475290624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (473654362123 + 618475290624*m) ↔ P (2670325991 + 3486784401*m) := form_run hp 473654362123 36 18 2670325991 2 618475290624 3486784401 m r335.1 r335.2 (by norm_num) (by norm_num)
  have up2 : P (4262889259106 + 5566277615616*m) ↔ P (8010977966 + 10460353203*m) := form_run hp 4262889259106 36 17 8010977966 4 5566277615616 10460353203 m r336.1 r336.2 (by norm_num) (by norm_num)
  have t2 : P (2670325991 + 3486784401*m) ↔ P (8010977966 + 10460353203*m) := lo2.symm.trans (q2.trans up2)
  rw [nine 473654362132 618475290624 4262889259187 5566277615616 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c4608_3529

/-! ### Class n = 3727 mod 4608  (B = 500229472276 + 618475290624 m), 4 helpers -/
namespace c4608_3727
theorem r337 : shortcutStep^[36] 500229472276 = 940049587 ∧ oddc 36 500229472276 = 17 := by decide
theorem r338 : shortcutStep^[36] 4502065250483 = 8460446267 ∧ oddc 36 4502065250483 = 17 := by decide
theorem r339 : shortcutStep^[10] 1320453739 = 940049587 ∧ oddc 10 1320453739 = 6 := by decide
theorem r340 : shortcutStep^[10] 11884083650 = 25381338821 ∧ oddc 10 11884083650 = 7 := by decide
theorem r341 : shortcutStep^[31] 46896513067 = 940049590 ∧ oddc 31 46896513067 = 16 := by decide
theorem r342 : shortcutStep^[31] 422068617602 = 25381338821 ∧ oddc 31 422068617602 = 17 := by decide
theorem r343 : shortcutStep^[33] 62528684050 = 940049590 ∧ oddc 33 62528684050 = 17 := by decide
theorem r344 : shortcutStep^[33] 562758156449 = 76144016405 ∧ oddc 33 562758156449 = 19 := by decide
theorem r345 : shortcutStep^[26] 356120395867 = 8460446267 ∧ oddc 26 356120395867 = 13 := by decide
theorem r346 : shortcutStep^[26] 3205083562802 = 76144016405 ∧ oddc 26 3205083562802 = 13 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (500229472276 + 618475290624*m)) :
    P (500229472276 + 618475290624*m) ↔ P (9*(500229472276 + 618475290624*m) - 1) := by
  have hB : Bottom (500229472276 + 618475290624*m) := Or.inl ((mod_fact 500229472276 618475290624 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (500229472276 + 618475290624*m) ↔ P (940049587 + 1162261467*m) := form_run hp 500229472276 36 17 940049587 2 618475290624 1162261467 m r337.1 r337.2 (by norm_num) (by norm_num)
  have s9 : P (4502065250483 + 5566277615616*m) ↔ P (8460446267 + 10460353203*m) := form_run hp 4502065250483 36 17 8460446267 4 5566277615616 10460353203 m r338.1 r338.2 (by norm_num) (by norm_num)
  have q1 : P (1320453739 + 1632586752*m) ↔ P (11884083650 + 14693280768*m) := by
    rw [← nine 1320453739 1632586752 11884083650 14693280768 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1320453739 1632586752 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1320453739 1632586752 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (1320453739 + 1632586752*m) ↔ P (940049587 + 1162261467*m) := form_run hp 1320453739 10 6 940049587 13 1632586752 1162261467 m r339.1 r339.2 (by norm_num) (by norm_num)
  have up1 : P (11884083650 + 14693280768*m) ↔ P (25381338821 + 31381059609*m) := form_run hp 11884083650 10 7 25381338821 15 14693280768 31381059609 m r340.1 r340.2 (by norm_num) (by norm_num)
  have t1 : P (940049587 + 1162261467*m) ↔ P (25381338821 + 31381059609*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (46896513067 + 57982058496*m) ↔ P (422068617602 + 521838526464*m) := by
    rw [← nine 46896513067 57982058496 422068617602 521838526464 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 46896513067 57982058496 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 46896513067 57982058496 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (46896513067 + 57982058496*m) ↔ P (940049590 + 1162261467*m) := form_run hp 46896513067 31 16 940049590 3 57982058496 1162261467 m r341.1 r341.2 (by norm_num) (by norm_num)
  have up2 : P (422068617602 + 521838526464*m) ↔ P (25381338821 + 31381059609*m) := form_run hp 422068617602 31 17 25381338821 5 521838526464 31381059609 m r342.1 r342.2 (by norm_num) (by norm_num)
  have t2 : P (25381338821 + 31381059609*m) ↔ P (940049590 + 1162261467*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (62528684050 + 77309411328*m) ↔ P (562758156449 + 695784701952*m) := by
    rw [← nine 62528684050 77309411328 562758156449 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 62528684050 77309411328 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 62528684050 77309411328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (62528684050 + 77309411328*m) ↔ P (940049590 + 1162261467*m) := form_run hp 62528684050 33 17 940049590 2 77309411328 1162261467 m r343.1 r343.2 (by norm_num) (by norm_num)
  have up3 : P (562758156449 + 695784701952*m) ↔ P (76144016405 + 94143178827*m) := form_run hp 562758156449 33 19 76144016405 4 695784701952 94143178827 m r344.1 r344.2 (by norm_num) (by norm_num)
  have t3 : P (940049590 + 1162261467*m) ↔ P (76144016405 + 94143178827*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (356120395867 + 440301256704*m) ↔ P (3205083562802 + 3962711310336*m) := by
    rw [← nine 356120395867 440301256704 3205083562802 3962711310336 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 356120395867 440301256704 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 356120395867 440301256704 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (356120395867 + 440301256704*m) ↔ P (8460446267 + 10460353203*m) := form_run hp 356120395867 26 13 8460446267 8 440301256704 10460353203 m r345.1 r345.2 (by norm_num) (by norm_num)
  have up4 : P (3205083562802 + 3962711310336*m) ↔ P (76144016405 + 94143178827*m) := form_run hp 3205083562802 26 13 76144016405 10 3962711310336 94143178827 m r346.1 r346.2 (by norm_num) (by norm_num)
  have t4 : P (76144016405 + 94143178827*m) ↔ P (8460446267 + 10460353203*m) := up4.symm.trans (q4.symm.trans lo4)
  rw [nine 500229472276 618475290624 4502065250483 5566277615616 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c4608_3727

/-! ### Class n = 271 mod 9216  (B = 36373004308 + 1236950581248 m), 6 helpers -/
namespace c9216_271
theorem r347 : shortcutStep^[37] 36373004308 = 102530231 ∧ oddc 37 36373004308 = 18 := by decide
theorem r348 : shortcutStep^[37] 327357038771 = 922772047 ∧ oddc 37 327357038771 = 18 := by decide
theorem r349 : shortcutStep^[11] 96013675 = 102530231 ∧ oddc 11 96013675 = 7 := by decide
theorem r350 : shortcutStep^[11] 864123074 = 307590686 ∧ oddc 11 864123074 = 6 := by decide
theorem r351 : shortcutStep^[32] 3409969195 = 34176745 ∧ oddc 32 3409969195 = 16 := by decide
theorem r352 : shortcutStep^[32] 30689722754 = 307590686 ∧ oddc 32 30689722754 = 16 := by decide
theorem r353 : shortcutStep^[32] 30689722612 = 34176745 ∧ oddc 32 30689722612 = 14 := by decide
theorem r354 : shortcutStep^[32] 276207503507 = 102530228 ∧ oddc 32 276207503507 = 13 := by decide
theorem r355 : shortcutStep^[5] 1093655764 = 102530228 ∧ oddc 5 1093655764 = 1 := by decide
theorem r356 : shortcutStep^[5] 9842901875 = 8304948458 ∧ oddc 5 9842901875 = 3 := by decide
theorem r357 : shortcutStep^[18] 12289750363 = 8304948458 ∧ oddc 18 12289750363 = 11 := by decide
theorem r358 : shortcutStep^[18] 110607753266 = 922772051 ∧ oddc 18 110607753266 = 7 := by decide
theorem r359 : shortcutStep^[37] 36373004299 = 922772051 ∧ oddc 37 36373004299 = 20 := by decide
theorem r360 : shortcutStep^[37] 327357038690 = 922772047 ∧ oddc 37 327357038690 = 18 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (36373004308 + 1236950581248*m)) :
    P (36373004308 + 1236950581248*m) ↔ P (9*(36373004308 + 1236950581248*m) - 1) := by
  have hB : Bottom (36373004308 + 1236950581248*m) := Or.inl ((mod_fact 36373004308 1236950581248 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (36373004308 + 1236950581248*m) ↔ P (102530231 + 3486784401*m) := form_run hp 36373004308 37 18 102530231 2 1236950581248 3486784401 m r347.1 r347.2 (by norm_num) (by norm_num)
  have s9 : P (327357038771 + 11132555231232*m) ↔ P (922772047 + 31381059609*m) := form_run hp 327357038771 37 18 922772047 4 11132555231232 31381059609 m r348.1 r348.2 (by norm_num) (by norm_num)
  have q1 : P (96013675 + 3265173504*m) ↔ P (864123074 + 29386561536*m) := by
    rw [← nine 96013675 3265173504 864123074 29386561536 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 96013675 3265173504 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 96013675 3265173504 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (96013675 + 3265173504*m) ↔ P (102530231 + 3486784401*m) := form_run hp 96013675 11 7 102530231 13 3265173504 3486784401 m r349.1 r349.2 (by norm_num) (by norm_num)
  have up1 : P (864123074 + 29386561536*m) ↔ P (307590686 + 10460353203*m) := form_run hp 864123074 11 6 307590686 15 29386561536 10460353203 m r350.1 r350.2 (by norm_num) (by norm_num)
  have t1 : P (102530231 + 3486784401*m) ↔ P (307590686 + 10460353203*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (3409969195 + 115964116992*m) ↔ P (30689722754 + 1043677052928*m) := by
    rw [← nine 3409969195 115964116992 30689722754 1043677052928 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 3409969195 115964116992 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 3409969195 115964116992 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (3409969195 + 115964116992*m) ↔ P (34176745 + 1162261467*m) := form_run hp 3409969195 32 16 34176745 3 115964116992 1162261467 m r351.1 r351.2 (by norm_num) (by norm_num)
  have up2 : P (30689722754 + 1043677052928*m) ↔ P (307590686 + 10460353203*m) := form_run hp 30689722754 32 16 307590686 5 1043677052928 10460353203 m r352.1 r352.2 (by norm_num) (by norm_num)
  have t2 : P (307590686 + 10460353203*m) ↔ P (34176745 + 1162261467*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (30689722612 + 1043677052928*m) ↔ P (276207503507 + 9393093476352*m) := by
    rw [← nine 30689722612 1043677052928 276207503507 9393093476352 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 30689722612 1043677052928 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 30689722612 1043677052928 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (30689722612 + 1043677052928*m) ↔ P (34176745 + 1162261467*m) := form_run hp 30689722612 32 14 34176745 5 1043677052928 1162261467 m r353.1 r353.2 (by norm_num) (by norm_num)
  have up3 : P (276207503507 + 9393093476352*m) ↔ P (102530228 + 3486784401*m) := form_run hp 276207503507 32 13 102530228 7 9393093476352 3486784401 m r354.1 r354.2 (by norm_num) (by norm_num)
  have t3 : P (34176745 + 1162261467*m) ↔ P (102530228 + 3486784401*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (1093655764 + 37192366944*m) ↔ P (9842901875 + 334731302496*m) := by
    rw [← nine 1093655764 37192366944 9842901875 334731302496 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1093655764 37192366944 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1093655764 37192366944 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (1093655764 + 37192366944*m) ↔ P (102530228 + 3486784401*m) := form_run hp 1093655764 5 1 102530228 19 37192366944 3486784401 m r355.1 r355.2 (by norm_num) (by norm_num)
  have up4 : P (9842901875 + 334731302496*m) ↔ P (8304948458 + 282429536481*m) := form_run hp 9842901875 5 3 8304948458 21 334731302496 282429536481 m r356.1 r356.2 (by norm_num) (by norm_num)
  have t4 : P (102530228 + 3486784401*m) ↔ P (8304948458 + 282429536481*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (12289750363 + 417942208512*m) ↔ P (110607753266 + 3761479876608*m) := by
    rw [← nine 12289750363 417942208512 110607753266 3761479876608 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 12289750363 417942208512 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 12289750363 417942208512 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (12289750363 + 417942208512*m) ↔ P (8304948458 + 282429536481*m) := form_run hp 12289750363 18 11 8304948458 13 417942208512 282429536481 m r357.1 r357.2 (by norm_num) (by norm_num)
  have up5 : P (110607753266 + 3761479876608*m) ↔ P (922772051 + 31381059609*m) := form_run hp 110607753266 18 7 922772051 15 3761479876608 31381059609 m r358.1 r358.2 (by norm_num) (by norm_num)
  have t5 : P (8304948458 + 282429536481*m) ↔ P (922772051 + 31381059609*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (36373004299 + 1236950581248*m) ↔ P (327357038690 + 11132555231232*m) := by
    rw [← nine 36373004299 1236950581248 327357038690 11132555231232 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 36373004299 1236950581248 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 36373004299 1236950581248 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (36373004299 + 1236950581248*m) ↔ P (922772051 + 31381059609*m) := form_run hp 36373004299 37 20 922772051 2 1236950581248 31381059609 m r359.1 r359.2 (by norm_num) (by norm_num)
  have up6 : P (327357038690 + 11132555231232*m) ↔ P (922772047 + 31381059609*m) := form_run hp 327357038690 37 18 922772047 4 11132555231232 31381059609 m r360.1 r360.2 (by norm_num) (by norm_num)
  have t6 : P (922772051 + 31381059609*m) ↔ P (922772047 + 31381059609*m) := lo6.symm.trans (q6.trans up6)
  rw [nine 36373004308 1236950581248 327357038771 11132555231232 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (s9.symm)))))))
end c9216_271

/-! ### Class n = 1225 mod 9216  (B = 164416716820 + 1236950581248 m), 4 helpers -/
namespace c9216_1225
theorem r361 : shortcutStep^[37] 164416716820 = 463466897 ∧ oddc 37 164416716820 = 18 := by decide
theorem r362 : shortcutStep^[37] 1479750451379 = 463466894 ∧ oddc 37 1479750451379 = 16 := by decide
theorem r363 : shortcutStep^[35] 123312537883 = 1390400684 ∧ oddc 35 123312537883 = 18 := by decide
theorem r364 : shortcutStep^[35] 1109812840946 = 463466897 ∧ oddc 35 1109812840946 = 15 := by decide
theorem r365 : shortcutStep^[24] 131681894635 = 1390400684 ∧ oddc 24 131681894635 = 11 := by decide
theorem r366 : shortcutStep^[24] 1185137051714 = 112622455343 ∧ oddc 24 1185137051714 = 13 := by decide
theorem r367 : shortcutStep^[13] 15624365428 = 154488965 ∧ oddc 13 15624365428 = 4 := by decide
theorem r368 : shortcutStep^[13] 140619288851 = 112622455343 ∧ oddc 13 140619288851 = 8 := by decide
theorem r369 : shortcutStep^[37] 164416716811 = 154488965 ∧ oddc 37 164416716811 = 17 := by decide
theorem r370 : shortcutStep^[37] 1479750451298 = 463466894 ∧ oddc 37 1479750451298 = 16 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (164416716820 + 1236950581248*m)) :
    P (164416716820 + 1236950581248*m) ↔ P (9*(164416716820 + 1236950581248*m) - 1) := by
  have hB : Bottom (164416716820 + 1236950581248*m) := Or.inl ((mod_fact 164416716820 1236950581248 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (164416716820 + 1236950581248*m) ↔ P (463466897 + 3486784401*m) := form_run hp 164416716820 37 18 463466897 2 1236950581248 3486784401 m r361.1 r361.2 (by norm_num) (by norm_num)
  have s9 : P (1479750451379 + 11132555231232*m) ↔ P (463466894 + 3486784401*m) := form_run hp 1479750451379 37 16 463466894 4 11132555231232 3486784401 m r362.1 r362.2 (by norm_num) (by norm_num)
  have q1 : P (123312537883 + 927712935936*m) ↔ P (1109812840946 + 8349416423424*m) := by
    rw [← nine 123312537883 927712935936 1109812840946 8349416423424 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 123312537883 927712935936 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 123312537883 927712935936 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (123312537883 + 927712935936*m) ↔ P (1390400684 + 10460353203*m) := form_run hp 123312537883 35 18 1390400684 3 927712935936 10460353203 m r363.1 r363.2 (by norm_num) (by norm_num)
  have up1 : P (1109812840946 + 8349416423424*m) ↔ P (463466897 + 3486784401*m) := form_run hp 1109812840946 35 15 463466897 5 8349416423424 3486784401 m r364.1 r364.2 (by norm_num) (by norm_num)
  have t1 : P (463466897 + 3486784401*m) ↔ P (1390400684 + 10460353203*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (131681894635 + 990677827584*m) ↔ P (1185137051714 + 8916100448256*m) := by
    rw [← nine 131681894635 990677827584 1185137051714 8916100448256 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 131681894635 990677827584 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 131681894635 990677827584 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (131681894635 + 990677827584*m) ↔ P (1390400684 + 10460353203*m) := form_run hp 131681894635 24 11 1390400684 10 990677827584 10460353203 m r365.1 r365.2 (by norm_num) (by norm_num)
  have up2 : P (1185137051714 + 8916100448256*m) ↔ P (112622455343 + 847288609443*m) := form_run hp 1185137051714 24 13 112622455343 12 8916100448256 847288609443 m r366.1 r366.2 (by norm_num) (by norm_num)
  have t2 : P (1390400684 + 10460353203*m) ↔ P (112622455343 + 847288609443*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (15624365428 + 117546246144*m) ↔ P (140619288851 + 1057916215296*m) := by
    rw [← nine 15624365428 117546246144 140619288851 1057916215296 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 15624365428 117546246144 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 15624365428 117546246144 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (15624365428 + 117546246144*m) ↔ P (154488965 + 1162261467*m) := form_run hp 15624365428 13 4 154488965 15 117546246144 1162261467 m r367.1 r367.2 (by norm_num) (by norm_num)
  have up3 : P (140619288851 + 1057916215296*m) ↔ P (112622455343 + 847288609443*m) := form_run hp 140619288851 13 8 112622455343 17 1057916215296 847288609443 m r368.1 r368.2 (by norm_num) (by norm_num)
  have t3 : P (112622455343 + 847288609443*m) ↔ P (154488965 + 1162261467*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (164416716811 + 1236950581248*m) ↔ P (1479750451298 + 11132555231232*m) := by
    rw [← nine 164416716811 1236950581248 1479750451298 11132555231232 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 164416716811 1236950581248 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 164416716811 1236950581248 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (164416716811 + 1236950581248*m) ↔ P (154488965 + 1162261467*m) := form_run hp 164416716811 37 17 154488965 2 1236950581248 1162261467 m r369.1 r369.2 (by norm_num) (by norm_num)
  have up4 : P (1479750451298 + 11132555231232*m) ↔ P (463466894 + 3486784401*m) := form_run hp 1479750451298 37 16 463466894 4 11132555231232 3486784401 m r370.1 r370.2 (by norm_num) (by norm_num)
  have t4 : P (154488965 + 1162261467*m) ↔ P (463466894 + 3486784401*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 164416716820 1236950581248 1479750451379 11132555231232 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c9216_1225

/-! ### Class n = 2575 mod 9216  (B = 345610649620 + 1236950581248 m), 3 helpers -/
namespace c9216_2575
theorem r371 : shortcutStep^[37] 345610649620 = 108247370 ∧ oddc 37 345610649620 = 16 := by decide
theorem r372 : shortcutStep^[37] 3110495846579 = 2922678983 ∧ oddc 37 3110495846579 = 17 := by decide
theorem r373 : shortcutStep^[13] 3649228210 = 324742112 ∧ oddc 13 3649228210 = 6 := by decide
theorem r374 : shortcutStep^[13] 32843053889 = 108247370 ∧ oddc 13 32843053889 = 3 := by decide
theorem r375 : shortcutStep^[30] 72902246932 = 36082457 ∧ oddc 30 72902246932 = 12 := by decide
theorem r376 : shortcutStep^[30] 656120222387 = 324742112 ∧ oddc 30 656120222387 = 12 := by decide
theorem r377 : shortcutStep^[26] 13669171156 = 2922678983 ∧ oddc 26 13669171156 = 15 := by decide
theorem r378 : shortcutStep^[26] 123022540403 = 36082457 ∧ oddc 26 123022540403 = 9 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (345610649620 + 1236950581248*m)) :
    P (345610649620 + 1236950581248*m) ↔ P (9*(345610649620 + 1236950581248*m) - 1) := by
  have hB : Bottom (345610649620 + 1236950581248*m) := Or.inl ((mod_fact 345610649620 1236950581248 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (345610649620 + 1236950581248*m) ↔ P (108247370 + 387420489*m) := form_run hp 345610649620 37 16 108247370 2 1236950581248 387420489 m r371.1 r371.2 (by norm_num) (by norm_num)
  have s9 : P (3110495846579 + 11132555231232*m) ↔ P (2922678983 + 10460353203*m) := form_run hp 3110495846579 37 17 2922678983 4 11132555231232 10460353203 m r372.1 r372.2 (by norm_num) (by norm_num)
  have q1 : P (3649228210 + 13060694016*m) ↔ P (32843053889 + 117546246144*m) := by
    rw [← nine 3649228210 13060694016 32843053889 117546246144 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 3649228210 13060694016 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 3649228210 13060694016 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (3649228210 + 13060694016*m) ↔ P (324742112 + 1162261467*m) := form_run hp 3649228210 13 6 324742112 13 13060694016 1162261467 m r373.1 r373.2 (by norm_num) (by norm_num)
  have up1 : P (32843053889 + 117546246144*m) ↔ P (108247370 + 387420489*m) := form_run hp 32843053889 13 3 108247370 15 117546246144 387420489 m r374.1 r374.2 (by norm_num) (by norm_num)
  have t1 : P (108247370 + 387420489*m) ↔ P (324742112 + 1162261467*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (72902246932 + 260919263232*m) ↔ P (656120222387 + 2348273369088*m) := by
    rw [← nine 72902246932 260919263232 656120222387 2348273369088 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 72902246932 260919263232 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 72902246932 260919263232 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (72902246932 + 260919263232*m) ↔ P (36082457 + 129140163*m) := form_run hp 72902246932 30 12 36082457 5 260919263232 129140163 m r375.1 r375.2 (by norm_num) (by norm_num)
  have up2 : P (656120222387 + 2348273369088*m) ↔ P (324742112 + 1162261467*m) := form_run hp 656120222387 30 12 324742112 7 2348273369088 1162261467 m r376.1 r376.2 (by norm_num) (by norm_num)
  have t2 : P (324742112 + 1162261467*m) ↔ P (36082457 + 129140163*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (13669171156 + 48922361856*m) ↔ P (123022540403 + 440301256704*m) := by
    rw [← nine 13669171156 48922361856 123022540403 440301256704 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 13669171156 48922361856 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 13669171156 48922361856 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (13669171156 + 48922361856*m) ↔ P (2922678983 + 10460353203*m) := form_run hp 13669171156 26 15 2922678983 6 48922361856 10460353203 m r377.1 r377.2 (by norm_num) (by norm_num)
  have up3 : P (123022540403 + 440301256704*m) ↔ P (36082457 + 129140163*m) := form_run hp 123022540403 26 9 36082457 8 440301256704 129140163 m r378.1 r378.2 (by norm_num) (by norm_num)
  have t3 : P (36082457 + 129140163*m) ↔ P (2922678983 + 10460353203*m) := up3.symm.trans (q3.symm.trans lo3)
  rw [nine 345610649620 1236950581248 3110495846579 11132555231232 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c9216_2575

/-! ### Class n = 5833 mod 9216  (B = 782892007444 + 1236950581248 m), 3 helpers -/
namespace c9216_5833
theorem r379 : shortcutStep^[37] 782892007444 = 735619699 ∧ oddc 37 782892007444 = 17 := by decide
theorem r380 : shortcutStep^[37] 7046028066995 = 6620577284 ∧ oddc 37 7046028066995 = 17 := by decide
theorem r381 : shortcutStep^[28] 123855962203 = 536266760267 ∧ oddc 28 123855962203 = 19 := by decide
theorem r382 : shortcutStep^[28] 1114703659826 = 735619699 ∧ oddc 28 1114703659826 = 11 := by decide
theorem r383 : shortcutStep^[30] 495423848818 = 2206859096 ∧ oddc 30 495423848818 = 14 := by decide
theorem r384 : shortcutStep^[30] 4458814639361 = 536266760267 ∧ oddc 30 4458814639361 = 17 := by decide
theorem r385 : shortcutStep^[37] 782892007435 = 2206859096 ∧ oddc 37 782892007435 = 18 := by decide
theorem r386 : shortcutStep^[37] 7046028066914 = 6620577284 ∧ oddc 37 7046028066914 = 17 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (782892007444 + 1236950581248*m)) :
    P (782892007444 + 1236950581248*m) ↔ P (9*(782892007444 + 1236950581248*m) - 1) := by
  have hB : Bottom (782892007444 + 1236950581248*m) := Or.inl ((mod_fact 782892007444 1236950581248 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (782892007444 + 1236950581248*m) ↔ P (735619699 + 1162261467*m) := form_run hp 782892007444 37 17 735619699 2 1236950581248 1162261467 m r379.1 r379.2 (by norm_num) (by norm_num)
  have s9 : P (7046028066995 + 11132555231232*m) ↔ P (6620577284 + 10460353203*m) := form_run hp 7046028066995 37 17 6620577284 4 11132555231232 10460353203 m r380.1 r380.2 (by norm_num) (by norm_num)
  have q1 : P (123855962203 + 195689447424*m) ↔ P (1114703659826 + 1761205026816*m) := by
    rw [← nine 123855962203 195689447424 1114703659826 1761205026816 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 123855962203 195689447424 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 123855962203 195689447424 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (123855962203 + 195689447424*m) ↔ P (536266760267 + 847288609443*m) := form_run hp 123855962203 28 19 536266760267 6 195689447424 847288609443 m r381.1 r381.2 (by norm_num) (by norm_num)
  have up1 : P (1114703659826 + 1761205026816*m) ↔ P (735619699 + 1162261467*m) := form_run hp 1114703659826 28 11 735619699 8 1761205026816 1162261467 m r382.1 r382.2 (by norm_num) (by norm_num)
  have t1 : P (735619699 + 1162261467*m) ↔ P (536266760267 + 847288609443*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (495423848818 + 782757789696*m) ↔ P (4458814639361 + 7044820107264*m) := by
    rw [← nine 495423848818 782757789696 4458814639361 7044820107264 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 495423848818 782757789696 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 495423848818 782757789696 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (495423848818 + 782757789696*m) ↔ P (2206859096 + 3486784401*m) := form_run hp 495423848818 30 14 2206859096 6 782757789696 3486784401 m r383.1 r383.2 (by norm_num) (by norm_num)
  have up2 : P (4458814639361 + 7044820107264*m) ↔ P (536266760267 + 847288609443*m) := form_run hp 4458814639361 30 17 536266760267 8 7044820107264 847288609443 m r384.1 r384.2 (by norm_num) (by norm_num)
  have t2 : P (536266760267 + 847288609443*m) ↔ P (2206859096 + 3486784401*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (782892007435 + 1236950581248*m) ↔ P (7046028066914 + 11132555231232*m) := by
    rw [← nine 782892007435 1236950581248 7046028066914 11132555231232 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 782892007435 1236950581248 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 782892007435 1236950581248 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (782892007435 + 1236950581248*m) ↔ P (2206859096 + 3486784401*m) := form_run hp 782892007435 37 18 2206859096 2 1236950581248 3486784401 m r385.1 r385.2 (by norm_num) (by norm_num)
  have up3 : P (7046028066914 + 11132555231232*m) ↔ P (6620577284 + 10460353203*m) := form_run hp 7046028066914 37 17 6620577284 4 11132555231232 10460353203 m r386.1 r386.2 (by norm_num) (by norm_num)
  have t3 : P (2206859096 + 3486784401*m) ↔ P (6620577284 + 10460353203*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 782892007444 1236950581248 7046028066995 11132555231232 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c9216_5833

/-! ### Class n = 7183 mod 9216  (B = 964085940244 + 1236950581248 m), 3 helpers -/
namespace c9216_7183
theorem r387 : shortcutStep^[37] 964085940244 = 905872844 ∧ oddc 37 964085940244 = 17 := by decide
theorem r388 : shortcutStep^[37] 8676773462195 = 24458566754 ∧ oddc 37 8676773462195 = 18 := by decide
theorem r389 : shortcutStep^[13] 10179575218 = 301957615 ∧ oddc 13 10179575218 = 5 := by decide
theorem r390 : shortcutStep^[13] 91616176961 = 905872844 ∧ oddc 13 91616176961 = 4 := by decide
theorem r391 : shortcutStep^[34] 120510742546 = 301957615 ∧ oddc 34 120510742546 = 16 := by decide
theorem r392 : shortcutStep^[34] 1084596682913 = 220127100788 ∧ oddc 34 1084596682913 = 20 := by decide
theorem r393 : shortcutStep^[27] 686346338395 = 24458566754 ∧ oddc 27 686346338395 = 14 := by decide
theorem r394 : shortcutStep^[27] 6177117045554 = 220127100788 ∧ oddc 27 6177117045554 = 14 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (964085940244 + 1236950581248*m)) :
    P (964085940244 + 1236950581248*m) ↔ P (9*(964085940244 + 1236950581248*m) - 1) := by
  have hB : Bottom (964085940244 + 1236950581248*m) := Or.inl ((mod_fact 964085940244 1236950581248 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (964085940244 + 1236950581248*m) ↔ P (905872844 + 1162261467*m) := form_run hp 964085940244 37 17 905872844 2 1236950581248 1162261467 m r387.1 r387.2 (by norm_num) (by norm_num)
  have s9 : P (8676773462195 + 11132555231232*m) ↔ P (24458566754 + 31381059609*m) := form_run hp 8676773462195 37 18 24458566754 4 11132555231232 31381059609 m r388.1 r388.2 (by norm_num) (by norm_num)
  have q1 : P (10179575218 + 13060694016*m) ↔ P (91616176961 + 117546246144*m) := by
    rw [← nine 10179575218 13060694016 91616176961 117546246144 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 10179575218 13060694016 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 10179575218 13060694016 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (10179575218 + 13060694016*m) ↔ P (301957615 + 387420489*m) := form_run hp 10179575218 13 5 301957615 13 13060694016 387420489 m r389.1 r389.2 (by norm_num) (by norm_num)
  have up1 : P (91616176961 + 117546246144*m) ↔ P (905872844 + 1162261467*m) := form_run hp 91616176961 13 4 905872844 15 117546246144 1162261467 m r390.1 r390.2 (by norm_num) (by norm_num)
  have t1 : P (905872844 + 1162261467*m) ↔ P (301957615 + 387420489*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (120510742546 + 154618822656*m) ↔ P (1084596682913 + 1391569403904*m) := by
    rw [← nine 120510742546 154618822656 1084596682913 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 120510742546 154618822656 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 120510742546 154618822656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (120510742546 + 154618822656*m) ↔ P (301957615 + 387420489*m) := form_run hp 120510742546 34 16 301957615 2 154618822656 387420489 m r391.1 r391.2 (by norm_num) (by norm_num)
  have up2 : P (1084596682913 + 1391569403904*m) ↔ P (220127100788 + 282429536481*m) := form_run hp 1084596682913 34 20 220127100788 4 1391569403904 282429536481 m r392.1 r392.2 (by norm_num) (by norm_num)
  have t2 : P (301957615 + 387420489*m) ↔ P (220127100788 + 282429536481*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (686346338395 + 880602513408*m) ↔ P (6177117045554 + 7925422620672*m) := by
    rw [← nine 686346338395 880602513408 6177117045554 7925422620672 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 686346338395 880602513408 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 686346338395 880602513408 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (686346338395 + 880602513408*m) ↔ P (24458566754 + 31381059609*m) := form_run hp 686346338395 27 14 24458566754 8 880602513408 31381059609 m r393.1 r393.2 (by norm_num) (by norm_num)
  have up3 : P (6177117045554 + 7925422620672*m) ↔ P (220127100788 + 282429536481*m) := form_run hp 6177117045554 27 14 220127100788 10 7925422620672 282429536481 m r394.1 r394.2 (by norm_num) (by norm_num)
  have t3 : P (220127100788 + 282429536481*m) ↔ P (24458566754 + 31381059609*m) := up3.symm.trans (q3.symm.trans lo3)
  rw [nine 964085940244 1236950581248 8676773462195 11132555231232 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c9216_7183

/-! ### Class n = 8623 mod 9216  (B = 1157359468564 + 1236950581248 m), 2 helpers -/
namespace c9216_8623
theorem r395 : shortcutStep^[37] 1157359468564 = 362492066 ∧ oddc 37 1157359468564 = 16 := by decide
theorem r396 : shortcutStep^[37] 10416235217075 = 29361857318 ∧ oddc 37 10416235217075 = 18 := by decide
theorem r397 : shortcutStep^[29] 1098587308276 = 362492066 ∧ oddc 29 1098587308276 = 11 := by decide
theorem r398 : shortcutStep^[29] 9887285774483 = 29361857321 ∧ oddc 29 9887285774483 = 13 := by decide
theorem r399 : shortcutStep^[37] 1157359468555 = 29361857321 ∧ oddc 37 1157359468555 = 20 := by decide
theorem r400 : shortcutStep^[37] 10416235216994 = 29361857318 ∧ oddc 37 10416235216994 = 18 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (1157359468564 + 1236950581248*m)) :
    P (1157359468564 + 1236950581248*m) ↔ P (9*(1157359468564 + 1236950581248*m) - 1) := by
  have hB : Bottom (1157359468564 + 1236950581248*m) := Or.inl ((mod_fact 1157359468564 1236950581248 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (1157359468564 + 1236950581248*m) ↔ P (362492066 + 387420489*m) := form_run hp 1157359468564 37 16 362492066 2 1236950581248 387420489 m r395.1 r395.2 (by norm_num) (by norm_num)
  have s9 : P (10416235217075 + 11132555231232*m) ↔ P (29361857318 + 31381059609*m) := form_run hp 10416235217075 37 18 29361857318 4 11132555231232 31381059609 m r396.1 r396.2 (by norm_num) (by norm_num)
  have q1 : P (1098587308276 + 1174136684544*m) ↔ P (9887285774483 + 10567230160896*m) := by
    rw [← nine 1098587308276 1174136684544 9887285774483 10567230160896 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1098587308276 1174136684544 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1098587308276 1174136684544 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (1098587308276 + 1174136684544*m) ↔ P (362492066 + 387420489*m) := form_run hp 1098587308276 29 11 362492066 7 1174136684544 387420489 m r397.1 r397.2 (by norm_num) (by norm_num)
  have up1 : P (9887285774483 + 10567230160896*m) ↔ P (29361857321 + 31381059609*m) := form_run hp 9887285774483 29 13 29361857321 9 10567230160896 31381059609 m r398.1 r398.2 (by norm_num) (by norm_num)
  have t1 : P (362492066 + 387420489*m) ↔ P (29361857321 + 31381059609*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (1157359468555 + 1236950581248*m) ↔ P (10416235216994 + 11132555231232*m) := by
    rw [← nine 1157359468555 1236950581248 10416235216994 11132555231232 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1157359468555 1236950581248 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1157359468555 1236950581248 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (1157359468555 + 1236950581248*m) ↔ P (29361857321 + 31381059609*m) := form_run hp 1157359468555 37 20 29361857321 2 1236950581248 31381059609 m r399.1 r399.2 (by norm_num) (by norm_num)
  have up2 : P (10416235216994 + 11132555231232*m) ↔ P (29361857318 + 31381059609*m) := form_run hp 10416235216994 37 18 29361857318 4 11132555231232 31381059609 m r400.1 r400.2 (by norm_num) (by norm_num)
  have t2 : P (29361857321 + 31381059609*m) ↔ P (29361857318 + 31381059609*m) := lo2.symm.trans (q2.trans up2)
  rw [nine 1157359468564 1236950581248 10416235217075 11132555231232 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c9216_8623

/-! ### Class n = 9199 mod 9216  (B = 1234668879892 + 1236950581248 m), 2 helpers -/
namespace c9216_9199
theorem r401 : shortcutStep^[37] 1234668879892 = 1160117540 ∧ oddc 37 1234668879892 = 17 := by decide
theorem r402 : shortcutStep^[37] 11112019919027 = 31323173543 ∧ oddc 37 11112019919027 = 18 := by decide
theorem r403 : shortcutStep^[35] 926001660043 = 281908561916 ∧ oddc 35 926001660043 = 21 := by decide
theorem r404 : shortcutStep^[35] 8334014940386 = 1160117540 ∧ oddc 35 8334014940386 = 14 := by decide
theorem r405 : shortcutStep^[37] 1234668879883 = 281908561916 ∧ oddc 37 1234668879883 = 22 := by decide
theorem r406 : shortcutStep^[37] 11112019918946 = 31323173543 ∧ oddc 37 11112019918946 = 18 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (1234668879892 + 1236950581248*m)) :
    P (1234668879892 + 1236950581248*m) ↔ P (9*(1234668879892 + 1236950581248*m) - 1) := by
  have hB : Bottom (1234668879892 + 1236950581248*m) := Or.inl ((mod_fact 1234668879892 1236950581248 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (1234668879892 + 1236950581248*m) ↔ P (1160117540 + 1162261467*m) := form_run hp 1234668879892 37 17 1160117540 2 1236950581248 1162261467 m r401.1 r401.2 (by norm_num) (by norm_num)
  have s9 : P (11112019919027 + 11132555231232*m) ↔ P (31323173543 + 31381059609*m) := form_run hp 11112019919027 37 18 31323173543 4 11132555231232 31381059609 m r402.1 r402.2 (by norm_num) (by norm_num)
  have q1 : P (926001660043 + 927712935936*m) ↔ P (8334014940386 + 8349416423424*m) := by
    rw [← nine 926001660043 927712935936 8334014940386 8349416423424 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 926001660043 927712935936 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 926001660043 927712935936 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (926001660043 + 927712935936*m) ↔ P (281908561916 + 282429536481*m) := form_run hp 926001660043 35 21 281908561916 3 927712935936 282429536481 m r403.1 r403.2 (by norm_num) (by norm_num)
  have up1 : P (8334014940386 + 8349416423424*m) ↔ P (1160117540 + 1162261467*m) := form_run hp 8334014940386 35 14 1160117540 5 8349416423424 1162261467 m r404.1 r404.2 (by norm_num) (by norm_num)
  have t1 : P (1160117540 + 1162261467*m) ↔ P (281908561916 + 282429536481*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (1234668879883 + 1236950581248*m) ↔ P (11112019918946 + 11132555231232*m) := by
    rw [← nine 1234668879883 1236950581248 11112019918946 11132555231232 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1234668879883 1236950581248 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1234668879883 1236950581248 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (1234668879883 + 1236950581248*m) ↔ P (281908561916 + 282429536481*m) := form_run hp 1234668879883 37 22 281908561916 2 1236950581248 282429536481 m r405.1 r405.2 (by norm_num) (by norm_num)
  have up2 : P (11112019918946 + 11132555231232*m) ↔ P (31323173543 + 31381059609*m) := form_run hp 11112019918946 37 18 31323173543 4 11132555231232 31381059609 m r406.1 r406.2 (by norm_num) (by norm_num)
  have t2 : P (281908561916 + 282429536481*m) ↔ P (31323173543 + 31381059609*m) := lo2.symm.trans (q2.trans up2)
  rw [nine 1234668879892 1236950581248 11112019919027 11132555231232 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c9216_9199

/-! ### Class n = 2287 mod 18432  (B = 306955943956 + 2473901162496 m), 2 helpers -/
namespace c18432_2287
theorem r407 : shortcutStep^[38] 306955943956 = 1297896479 ∧ oddc 38 306955943956 = 19 := by decide
theorem r408 : shortcutStep^[38] 2762603495603 = 3893689418 ∧ oddc 38 2762603495603 = 18 := by decide
theorem r409 : shortcutStep^[36] 230216958091 = 105129614333 ∧ oddc 36 230216958091 = 22 := by decide
theorem r410 : shortcutStep^[36] 2071952622818 = 1297896479 ∧ oddc 36 2071952622818 = 16 := by decide
theorem r411 : shortcutStep^[38] 306955943947 = 105129614333 ∧ oddc 38 306955943947 = 23 := by decide
theorem r412 : shortcutStep^[38] 2762603495522 = 3893689418 ∧ oddc 38 2762603495522 = 18 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (306955943956 + 2473901162496*m)) :
    P (306955943956 + 2473901162496*m) ↔ P (9*(306955943956 + 2473901162496*m) - 1) := by
  have hB : Bottom (306955943956 + 2473901162496*m) := Or.inl ((mod_fact 306955943956 2473901162496 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (306955943956 + 2473901162496*m) ↔ P (1297896479 + 10460353203*m) := form_run hp 306955943956 38 19 1297896479 2 2473901162496 10460353203 m r407.1 r407.2 (by norm_num) (by norm_num)
  have s9 : P (2762603495603 + 22265110462464*m) ↔ P (3893689418 + 31381059609*m) := form_run hp 2762603495603 38 18 3893689418 4 22265110462464 31381059609 m r408.1 r408.2 (by norm_num) (by norm_num)
  have q1 : P (230216958091 + 1855425871872*m) ↔ P (2071952622818 + 16698832846848*m) := by
    rw [← nine 230216958091 1855425871872 2071952622818 16698832846848 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 230216958091 1855425871872 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 230216958091 1855425871872 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (230216958091 + 1855425871872*m) ↔ P (105129614333 + 847288609443*m) := form_run hp 230216958091 36 22 105129614333 3 1855425871872 847288609443 m r409.1 r409.2 (by norm_num) (by norm_num)
  have up1 : P (2071952622818 + 16698832846848*m) ↔ P (1297896479 + 10460353203*m) := form_run hp 2071952622818 36 16 1297896479 5 16698832846848 10460353203 m r410.1 r410.2 (by norm_num) (by norm_num)
  have t1 : P (1297896479 + 10460353203*m) ↔ P (105129614333 + 847288609443*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (306955943947 + 2473901162496*m) ↔ P (2762603495522 + 22265110462464*m) := by
    rw [← nine 306955943947 2473901162496 2762603495522 22265110462464 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 306955943947 2473901162496 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 306955943947 2473901162496 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (306955943947 + 2473901162496*m) ↔ P (105129614333 + 847288609443*m) := form_run hp 306955943947 38 23 105129614333 2 2473901162496 847288609443 m r411.1 r411.2 (by norm_num) (by norm_num)
  have up2 : P (2762603495522 + 22265110462464*m) ↔ P (3893689418 + 31381059609*m) := form_run hp 2762603495522 38 18 3893689418 4 22265110462464 31381059609 m r412.1 r412.2 (by norm_num) (by norm_num)
  have t2 : P (105129614333 + 847288609443*m) ↔ P (3893689418 + 31381059609*m) := lo2.symm.trans (q2.trans up2)
  rw [nine 306955943956 2473901162496 2762603495603 22265110462464 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c18432_2287

/-! ### Class n = 3439 mod 18432  (B = 461574766612 + 2473901162496 m), 2 helpers -/
namespace c18432_3439
theorem r413 : shortcutStep^[38] 461574766612 = 1951668553 ∧ oddc 38 461574766612 = 19 := by decide
theorem r414 : shortcutStep^[38] 4154172899507 = 17565016931 ∧ oddc 38 4154172899507 = 19 := by decide
theorem r415 : shortcutStep^[37] 230787383410 = 1951668553 ∧ oddc 37 230787383410 = 19 := by decide
theorem r416 : shortcutStep^[37] 2077086450689 = 2677186 ∧ oddc 37 2077086450689 = 11 := by decide
theorem r417 : shortcutStep^[35] 173090537515 = 2677186 ∧ oddc 35 173090537515 = 12 := by decide
theorem r418 : shortcutStep^[35] 1557814837634 = 17565016931 ∧ oddc 35 1557814837634 = 18 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (461574766612 + 2473901162496*m)) :
    P (461574766612 + 2473901162496*m) ↔ P (9*(461574766612 + 2473901162496*m) - 1) := by
  have hB : Bottom (461574766612 + 2473901162496*m) := Or.inl ((mod_fact 461574766612 2473901162496 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (461574766612 + 2473901162496*m) ↔ P (1951668553 + 10460353203*m) := form_run hp 461574766612 38 19 1951668553 2 2473901162496 10460353203 m r413.1 r413.2 (by norm_num) (by norm_num)
  have s9 : P (4154172899507 + 22265110462464*m) ↔ P (17565016931 + 94143178827*m) := form_run hp 4154172899507 38 19 17565016931 4 22265110462464 94143178827 m r414.1 r414.2 (by norm_num) (by norm_num)
  have q1 : P (230787383410 + 1236950581248*m) ↔ P (2077086450689 + 11132555231232*m) := by
    rw [← nine 230787383410 1236950581248 2077086450689 11132555231232 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 230787383410 1236950581248 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 230787383410 1236950581248 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (230787383410 + 1236950581248*m) ↔ P (1951668553 + 10460353203*m) := form_run hp 230787383410 37 19 1951668553 2 1236950581248 10460353203 m r415.1 r415.2 (by norm_num) (by norm_num)
  have up1 : P (2077086450689 + 11132555231232*m) ↔ P (2677186 + 14348907*m) := form_run hp 2077086450689 37 11 2677186 4 11132555231232 14348907 m r416.1 r416.2 (by norm_num) (by norm_num)
  have t1 : P (1951668553 + 10460353203*m) ↔ P (2677186 + 14348907*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (173090537515 + 927712935936*m) ↔ P (1557814837634 + 8349416423424*m) := by
    rw [← nine 173090537515 927712935936 1557814837634 8349416423424 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 173090537515 927712935936 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 173090537515 927712935936 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (173090537515 + 927712935936*m) ↔ P (2677186 + 14348907*m) := form_run hp 173090537515 35 12 2677186 3 927712935936 14348907 m r417.1 r417.2 (by norm_num) (by norm_num)
  have up2 : P (1557814837634 + 8349416423424*m) ↔ P (17565016931 + 94143178827*m) := form_run hp 1557814837634 35 18 17565016931 5 8349416423424 94143178827 m r418.1 r418.2 (by norm_num) (by norm_num)
  have t2 : P (2677186 + 14348907*m) ↔ P (17565016931 + 94143178827*m) := lo2.symm.trans (q2.trans up2)
  rw [nine 461574766612 2473901162496 4154172899507 22265110462464 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c18432_3439

/-! ### Class n = 4015 mod 18432  (B = 538884177940 + 2473901162496 m), 4 helpers -/
namespace c18432_4015
theorem r419 : shortcutStep^[38] 538884177940 = 759518198 ∧ oddc 38 538884177940 = 18 := by decide
theorem r420 : shortcutStep^[38] 4849957601459 = 6835663757 ∧ oddc 38 4849957601459 = 18 := by decide
theorem r421 : shortcutStep^[37] 269442089074 = 759518198 ∧ oddc 37 269442089074 = 18 := by decide
theorem r422 : shortcutStep^[37] 2424978801665 = 9376768 ∧ oddc 37 2424978801665 = 12 := by decide
theorem r423 : shortcutStep^[35] 202081566763 = 9376768 ∧ oddc 35 202081566763 = 13 := by decide
theorem r424 : shortcutStep^[35] 1818734100866 = 184562921425 ∧ oddc 35 1818734100866 = 20 := by decide
theorem r425 : shortcutStep^[17] 409677238171 = 184562921425 ∧ oddc 17 409677238171 = 10 := by decide
theorem r426 : shortcutStep^[17] 3687095143538 = 61520973808 ∧ oddc 17 3687095143538 = 7 := by decide
theorem r427 : shortcutStep^[25] 431594127451 = 61520973808 ∧ oddc 25 431594127451 = 14 := by decide
theorem r428 : shortcutStep^[25] 3884347147058 = 6835663757 ∧ oddc 25 3884347147058 = 10 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (538884177940 + 2473901162496*m)) :
    P (538884177940 + 2473901162496*m) ↔ P (9*(538884177940 + 2473901162496*m) - 1) := by
  have hB : Bottom (538884177940 + 2473901162496*m) := Or.inl ((mod_fact 538884177940 2473901162496 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (538884177940 + 2473901162496*m) ↔ P (759518198 + 3486784401*m) := form_run hp 538884177940 38 18 759518198 2 2473901162496 3486784401 m r419.1 r419.2 (by norm_num) (by norm_num)
  have s9 : P (4849957601459 + 22265110462464*m) ↔ P (6835663757 + 31381059609*m) := form_run hp 4849957601459 38 18 6835663757 4 22265110462464 31381059609 m r420.1 r420.2 (by norm_num) (by norm_num)
  have q1 : P (269442089074 + 1236950581248*m) ↔ P (2424978801665 + 11132555231232*m) := by
    rw [← nine 269442089074 1236950581248 2424978801665 11132555231232 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 269442089074 1236950581248 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 269442089074 1236950581248 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (269442089074 + 1236950581248*m) ↔ P (759518198 + 3486784401*m) := form_run hp 269442089074 37 18 759518198 2 1236950581248 3486784401 m r421.1 r421.2 (by norm_num) (by norm_num)
  have up1 : P (2424978801665 + 11132555231232*m) ↔ P (9376768 + 43046721*m) := form_run hp 2424978801665 37 12 9376768 4 11132555231232 43046721 m r422.1 r422.2 (by norm_num) (by norm_num)
  have t1 : P (759518198 + 3486784401*m) ↔ P (9376768 + 43046721*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (202081566763 + 927712935936*m) ↔ P (1818734100866 + 8349416423424*m) := by
    rw [← nine 202081566763 927712935936 1818734100866 8349416423424 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 202081566763 927712935936 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 202081566763 927712935936 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (202081566763 + 927712935936*m) ↔ P (9376768 + 43046721*m) := form_run hp 202081566763 35 13 9376768 3 927712935936 43046721 m r423.1 r423.2 (by norm_num) (by norm_num)
  have up2 : P (1818734100866 + 8349416423424*m) ↔ P (184562921425 + 847288609443*m) := form_run hp 1818734100866 35 20 184562921425 5 8349416423424 847288609443 m r424.1 r424.2 (by norm_num) (by norm_num)
  have t2 : P (9376768 + 43046721*m) ↔ P (184562921425 + 847288609443*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (409677238171 + 1880739938304*m) ↔ P (3687095143538 + 16926659444736*m) := by
    rw [← nine 409677238171 1880739938304 3687095143538 16926659444736 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 409677238171 1880739938304 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 409677238171 1880739938304 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (409677238171 + 1880739938304*m) ↔ P (184562921425 + 847288609443*m) := form_run hp 409677238171 17 10 184562921425 15 1880739938304 847288609443 m r425.1 r425.2 (by norm_num) (by norm_num)
  have up3 : P (3687095143538 + 16926659444736*m) ↔ P (61520973808 + 282429536481*m) := form_run hp 3687095143538 17 7 61520973808 17 16926659444736 282429536481 m r426.1 r426.2 (by norm_num) (by norm_num)
  have t3 : P (184562921425 + 847288609443*m) ↔ P (61520973808 + 282429536481*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (431594127451 + 1981355655168*m) ↔ P (3884347147058 + 17832200896512*m) := by
    rw [← nine 431594127451 1981355655168 3884347147058 17832200896512 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 431594127451 1981355655168 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 431594127451 1981355655168 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (431594127451 + 1981355655168*m) ↔ P (61520973808 + 282429536481*m) := form_run hp 431594127451 25 14 61520973808 10 1981355655168 282429536481 m r427.1 r427.2 (by norm_num) (by norm_num)
  have up4 : P (3884347147058 + 17832200896512*m) ↔ P (6835663757 + 31381059609*m) := form_run hp 3884347147058 25 10 6835663757 12 17832200896512 31381059609 m r428.1 r428.2 (by norm_num) (by norm_num)
  have t4 : P (61520973808 + 282429536481*m) ↔ P (6835663757 + 31381059609*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 538884177940 2473901162496 4849957601459 22265110462464 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c18432_4015

end CollatzConjecture.ThreeRow224Height25p4
