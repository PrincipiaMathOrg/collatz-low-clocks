import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 224 at the original Three wallet, exact height 20: class theorems, part 12 of 14

Generated chain certificates consumed by `ThreeRow224Height20.q224_height20`; see that file. -/

namespace CollatzConjecture.ThreeRow224Height20p12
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

/-! ### Class n = 30371 mod 36864  (B = 127385206804 + 154618822656 m), 3 helpers -/
namespace c36864_30371
theorem r1109 : shortcutStep^[34] 127385206804 = 35464736 ∧ oddc 34 127385206804 = 14 := by decide
theorem r1110 : shortcutStep^[34] 1146466861235 = 957547826 ∧ oddc 34 1146466861235 = 15 := by decide
theorem r1111 : shortcutStep^[32] 95538905659 = 35464736 ∧ oddc 32 95538905659 = 13 := by decide
theorem r1112 : shortcutStep^[32] 859850150930 = 106394204 ∧ oddc 32 859850150930 = 12 := by decide
theorem r1113 : shortcutStep^[31] 15923150866 = 106394204 ∧ oddc 31 15923150866 = 15 := by decide
theorem r1114 : shortcutStep^[31] 143308357793 = 77561373905 ∧ oddc 31 143308357793 = 19 := by decide
theorem r1115 : shortcutStep^[13] 32280789259 = 957547826 ∧ oddc 13 32280789259 = 5 := by decide
theorem r1116 : shortcutStep^[13] 290527103330 = 77561373905 ∧ oddc 13 290527103330 = 7 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (127385206804 + 154618822656*m)) :
    P (127385206804 + 154618822656*m) ↔ P (9*(127385206804 + 154618822656*m) - 1) := by
  have hB : Bottom (127385206804 + 154618822656*m) := Or.inl ((mod_fact 127385206804 154618822656 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (127385206804 + 154618822656*m) ↔ P (35464736 + 43046721*m) := form_run hp 127385206804 34 14 35464736 2 154618822656 43046721 m r1109.1 r1109.2 (by norm_num) (by norm_num)
  have s9 : P (1146466861235 + 1391569403904*m) ↔ P (957547826 + 1162261467*m) := form_run hp 1146466861235 34 15 957547826 4 1391569403904 1162261467 m r1110.1 r1110.2 (by norm_num) (by norm_num)
  have q1 : P (95538905659 + 115964116992*m) ↔ P (859850150930 + 1043677052928*m) := by
    rw [← nine 95538905659 115964116992 859850150930 1043677052928 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 95538905659 115964116992 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 95538905659 115964116992 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (95538905659 + 115964116992*m) ↔ P (35464736 + 43046721*m) := form_run hp 95538905659 32 13 35464736 3 115964116992 43046721 m r1111.1 r1111.2 (by norm_num) (by norm_num)
  have up1 : P (859850150930 + 1043677052928*m) ↔ P (106394204 + 129140163*m) := form_run hp 859850150930 32 12 106394204 5 1043677052928 129140163 m r1112.1 r1112.2 (by norm_num) (by norm_num)
  have t1 : P (35464736 + 43046721*m) ↔ P (106394204 + 129140163*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (15923150866 + 19327352832*m) ↔ P (143308357793 + 173946175488*m) := by
    rw [← nine 15923150866 19327352832 143308357793 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 15923150866 19327352832 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 15923150866 19327352832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (15923150866 + 19327352832*m) ↔ P (106394204 + 129140163*m) := form_run hp 15923150866 31 15 106394204 2 19327352832 129140163 m r1113.1 r1113.2 (by norm_num) (by norm_num)
  have up2 : P (143308357793 + 173946175488*m) ↔ P (77561373905 + 94143178827*m) := form_run hp 143308357793 31 19 77561373905 4 173946175488 94143178827 m r1114.1 r1114.2 (by norm_num) (by norm_num)
  have t2 : P (106394204 + 129140163*m) ↔ P (77561373905 + 94143178827*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (32280789259 + 39182082048*m) ↔ P (290527103330 + 352638738432*m) := by
    rw [← nine 32280789259 39182082048 290527103330 352638738432 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 32280789259 39182082048 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 32280789259 39182082048 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (32280789259 + 39182082048*m) ↔ P (957547826 + 1162261467*m) := form_run hp 32280789259 13 5 957547826 14 39182082048 1162261467 m r1115.1 r1115.2 (by norm_num) (by norm_num)
  have up3 : P (290527103330 + 352638738432*m) ↔ P (77561373905 + 94143178827*m) := form_run hp 290527103330 13 7 77561373905 16 352638738432 94143178827 m r1116.1 r1116.2 (by norm_num) (by norm_num)
  have t3 : P (77561373905 + 94143178827*m) ↔ P (957547826 + 1162261467*m) := up3.symm.trans (q3.symm.trans lo3)
  rw [nine 127385206804 154618822656 1146466861235 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c36864_30371

/-! ### Class n = 33539 mod 36864  (B = 140672761876 + 154618822656 m), 4 helpers -/
namespace c36864_33539
theorem r1117 : shortcutStep^[34] 140672761876 = 39164066 ∧ oddc 34 140672761876 = 14 := by decide
theorem r1118 : shortcutStep^[34] 1266054856883 = 3172289012 ∧ oddc 34 1266054856883 = 16 := by decide
theorem r1119 : shortcutStep^[32] 105504571531 = 3172289015 ∧ oddc 32 105504571531 = 17 := by decide
theorem r1120 : shortcutStep^[32] 949541143778 = 39164066 ∧ oddc 32 949541143778 = 11 := by decide
theorem r1121 : shortcutStep^[14] 71295998923 = 3172289015 ∧ oddc 14 71295998923 = 6 := by decide
theorem r1122 : shortcutStep^[14] 641663990306 = 9516867044 ∧ oddc 14 641663990306 = 5 := by decide
theorem r1123 : shortcutStep^[15] 15843555316 = 3172289017 ∧ oddc 15 15843555316 = 8 := by decide
theorem r1124 : shortcutStep^[15] 142591997843 = 9516867044 ∧ oddc 15 142591997843 = 7 := by decide
theorem r1125 : shortcutStep^[34] 140672761867 = 3172289017 ∧ oddc 34 140672761867 = 18 := by decide
theorem r1126 : shortcutStep^[34] 1266054856802 = 3172289012 ∧ oddc 34 1266054856802 = 16 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (140672761876 + 154618822656*m)) :
    P (140672761876 + 154618822656*m) ↔ P (9*(140672761876 + 154618822656*m) - 1) := by
  have hB : Bottom (140672761876 + 154618822656*m) := Or.inl ((mod_fact 140672761876 154618822656 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (140672761876 + 154618822656*m) ↔ P (39164066 + 43046721*m) := form_run hp 140672761876 34 14 39164066 2 154618822656 43046721 m r1117.1 r1117.2 (by norm_num) (by norm_num)
  have s9 : P (1266054856883 + 1391569403904*m) ↔ P (3172289012 + 3486784401*m) := form_run hp 1266054856883 34 16 3172289012 4 1391569403904 3486784401 m r1118.1 r1118.2 (by norm_num) (by norm_num)
  have q1 : P (105504571531 + 115964116992*m) ↔ P (949541143778 + 1043677052928*m) := by
    rw [← nine 105504571531 115964116992 949541143778 1043677052928 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 105504571531 115964116992 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 105504571531 115964116992 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (105504571531 + 115964116992*m) ↔ P (3172289015 + 3486784401*m) := form_run hp 105504571531 32 17 3172289015 3 115964116992 3486784401 m r1119.1 r1119.2 (by norm_num) (by norm_num)
  have up1 : P (949541143778 + 1043677052928*m) ↔ P (39164066 + 43046721*m) := form_run hp 949541143778 32 11 39164066 5 1043677052928 43046721 m r1120.1 r1120.2 (by norm_num) (by norm_num)
  have t1 : P (39164066 + 43046721*m) ↔ P (3172289015 + 3486784401*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (71295998923 + 78364164096*m) ↔ P (641663990306 + 705277476864*m) := by
    rw [← nine 71295998923 78364164096 641663990306 705277476864 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 71295998923 78364164096 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 71295998923 78364164096 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (71295998923 + 78364164096*m) ↔ P (3172289015 + 3486784401*m) := form_run hp 71295998923 14 6 3172289015 14 78364164096 3486784401 m r1121.1 r1121.2 (by norm_num) (by norm_num)
  have up2 : P (641663990306 + 705277476864*m) ↔ P (9516867044 + 10460353203*m) := form_run hp 641663990306 14 5 9516867044 16 705277476864 10460353203 m r1122.1 r1122.2 (by norm_num) (by norm_num)
  have t2 : P (3172289015 + 3486784401*m) ↔ P (9516867044 + 10460353203*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (15843555316 + 17414258688*m) ↔ P (142591997843 + 156728328192*m) := by
    rw [← nine 15843555316 17414258688 142591997843 156728328192 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 15843555316 17414258688 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 15843555316 17414258688 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (15843555316 + 17414258688*m) ↔ P (3172289017 + 3486784401*m) := form_run hp 15843555316 15 8 3172289017 12 17414258688 3486784401 m r1123.1 r1123.2 (by norm_num) (by norm_num)
  have up3 : P (142591997843 + 156728328192*m) ↔ P (9516867044 + 10460353203*m) := form_run hp 142591997843 15 7 9516867044 14 156728328192 10460353203 m r1124.1 r1124.2 (by norm_num) (by norm_num)
  have t3 : P (9516867044 + 10460353203*m) ↔ P (3172289017 + 3486784401*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (140672761867 + 154618822656*m) ↔ P (1266054856802 + 1391569403904*m) := by
    rw [← nine 140672761867 154618822656 1266054856802 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 140672761867 154618822656 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 140672761867 154618822656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (140672761867 + 154618822656*m) ↔ P (3172289017 + 3486784401*m) := form_run hp 140672761867 34 18 3172289017 2 154618822656 3486784401 m r1125.1 r1125.2 (by norm_num) (by norm_num)
  have up4 : P (1266054856802 + 1391569403904*m) ↔ P (3172289012 + 3486784401*m) := form_run hp 1266054856802 34 16 3172289012 4 1391569403904 3486784401 m r1126.1 r1126.2 (by norm_num) (by norm_num)
  have t4 : P (3172289017 + 3486784401*m) ↔ P (3172289012 + 3486784401*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 140672761876 154618822656 1266054856883 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c36864_33539

/-! ### Class n = 33827 mod 36864  (B = 141880721428 + 154618822656 m), 3 helpers -/
namespace c36864_33827
theorem r1127 : shortcutStep^[34] 141880721428 = 118501096 ∧ oddc 34 141880721428 = 15 := by decide
theorem r1128 : shortcutStep^[34] 1276926492851 = 9598588543 ∧ oddc 34 1276926492851 = 17 := by decide
theorem r1129 : shortcutStep^[30] 26602635403 = 118501094 ∧ oddc 30 26602635403 = 14 := by decide
theorem r1130 : shortcutStep^[30] 239423718626 = 118501096 ∧ oddc 30 239423718626 = 12 := by decide
theorem r1131 : shortcutStep^[27] 29927964763 = 118501094 ∧ oddc 27 29927964763 = 12 := by decide
theorem r1132 : shortcutStep^[27] 269351682866 = 1066509841 ∧ oddc 27 269351682866 = 12 := by decide
theorem r1133 : shortcutStep^[34] 141880721419 = 1066509841 ∧ oddc 34 141880721419 = 17 := by decide
theorem r1134 : shortcutStep^[34] 1276926492770 = 9598588543 ∧ oddc 34 1276926492770 = 17 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (141880721428 + 154618822656*m)) :
    P (141880721428 + 154618822656*m) ↔ P (9*(141880721428 + 154618822656*m) - 1) := by
  have hB : Bottom (141880721428 + 154618822656*m) := Or.inl ((mod_fact 141880721428 154618822656 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (141880721428 + 154618822656*m) ↔ P (118501096 + 129140163*m) := form_run hp 141880721428 34 15 118501096 2 154618822656 129140163 m r1127.1 r1127.2 (by norm_num) (by norm_num)
  have s9 : P (1276926492851 + 1391569403904*m) ↔ P (9598588543 + 10460353203*m) := form_run hp 1276926492851 34 17 9598588543 4 1391569403904 10460353203 m r1128.1 r1128.2 (by norm_num) (by norm_num)
  have q1 : P (26602635403 + 28991029248*m) ↔ P (239423718626 + 260919263232*m) := by
    rw [← nine 26602635403 28991029248 239423718626 260919263232 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 26602635403 28991029248 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 26602635403 28991029248 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (26602635403 + 28991029248*m) ↔ P (118501094 + 129140163*m) := form_run hp 26602635403 30 14 118501094 3 28991029248 129140163 m r1129.1 r1129.2 (by norm_num) (by norm_num)
  have up1 : P (239423718626 + 260919263232*m) ↔ P (118501096 + 129140163*m) := form_run hp 239423718626 30 12 118501096 5 260919263232 129140163 m r1130.1 r1130.2 (by norm_num) (by norm_num)
  have t1 : P (118501096 + 129140163*m) ↔ P (118501094 + 129140163*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (29927964763 + 32614907904*m) ↔ P (269351682866 + 293534171136*m) := by
    rw [← nine 29927964763 32614907904 269351682866 293534171136 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 29927964763 32614907904 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 29927964763 32614907904 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (29927964763 + 32614907904*m) ↔ P (118501094 + 129140163*m) := form_run hp 29927964763 27 12 118501094 5 32614907904 129140163 m r1131.1 r1131.2 (by norm_num) (by norm_num)
  have up2 : P (269351682866 + 293534171136*m) ↔ P (1066509841 + 1162261467*m) := form_run hp 269351682866 27 12 1066509841 7 293534171136 1162261467 m r1132.1 r1132.2 (by norm_num) (by norm_num)
  have t2 : P (118501094 + 129140163*m) ↔ P (1066509841 + 1162261467*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (141880721419 + 154618822656*m) ↔ P (1276926492770 + 1391569403904*m) := by
    rw [← nine 141880721419 154618822656 1276926492770 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 141880721419 154618822656 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 141880721419 154618822656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (141880721419 + 154618822656*m) ↔ P (1066509841 + 1162261467*m) := form_run hp 141880721419 34 17 1066509841 2 154618822656 1162261467 m r1133.1 r1133.2 (by norm_num) (by norm_num)
  have up3 : P (1276926492770 + 1391569403904*m) ↔ P (9598588543 + 10460353203*m) := form_run hp 1276926492770 34 17 9598588543 4 1391569403904 10460353203 m r1134.1 r1134.2 (by norm_num) (by norm_num)
  have t3 : P (1066509841 + 1162261467*m) ↔ P (9598588543 + 10460353203*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 141880721428 154618822656 1276926492851 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c36864_33827

/-! ### Class n = 419 mod 73728  (B = 1757413396 + 309237645312 m), 6 helpers -/
namespace c73728_419
theorem r1135 : shortcutStep^[35] 1757413396 = 27182 ∧ oddc 35 1757413396 = 12 := by decide
theorem r1136 : shortcutStep^[35] 15816720563 = 59446727 ∧ oddc 35 15816720563 = 17 := by decide
theorem r1137 : shortcutStep^[31] 329515147 = 19815587 ∧ oddc 31 329515147 = 17 := by decide
theorem r1138 : shortcutStep^[31] 2965636322 = 27182 ∧ oddc 31 2965636322 = 9 := by decide
theorem r1139 : shortcutStep^[28] 1112113396 = 19815587 ∧ oddc 28 1112113396 = 14 := by decide
theorem r1140 : shortcutStep^[28] 10009020563 = 535020626 ∧ oddc 28 10009020563 = 15 := by decide
theorem r1141 : shortcutStep^[11] 501016114 = 535020632 ∧ oddc 11 501016114 = 7 := by decide
theorem r1142 : shortcutStep^[11] 4509145025 = 535020626 ∧ oddc 11 4509145025 = 5 := by decide
theorem r1143 : shortcutStep^[20] 1055638891 = 535020632 ∧ oddc 20 1055638891 = 12 := by decide
theorem r1144 : shortcutStep^[20] 9500750018 = 178340210 ∧ oddc 20 9500750018 = 9 := by decide
theorem r1145 : shortcutStep^[28] 1112113387 = 2201731 ∧ oddc 28 1112113387 = 12 := by decide
theorem r1146 : shortcutStep^[28] 10009020482 = 178340210 ∧ oddc 28 10009020482 = 14 := by decide
theorem r1147 : shortcutStep^[35] 1757413387 = 2201731 ∧ oddc 35 1757413387 = 16 := by decide
theorem r1148 : shortcutStep^[35] 15816720482 = 59446727 ∧ oddc 35 15816720482 = 17 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (1757413396 + 309237645312*m)) :
    P (1757413396 + 309237645312*m) ↔ P (9*(1757413396 + 309237645312*m) - 1) := by
  have hB : Bottom (1757413396 + 309237645312*m) := Or.inl ((mod_fact 1757413396 309237645312 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (1757413396 + 309237645312*m) ↔ P (27182 + 4782969*m) := form_run hp 1757413396 35 12 27182 2 309237645312 4782969 m r1135.1 r1135.2 (by norm_num) (by norm_num)
  have s9 : P (15816720563 + 2783138807808*m) ↔ P (59446727 + 10460353203*m) := form_run hp 15816720563 35 17 59446727 4 2783138807808 10460353203 m r1136.1 r1136.2 (by norm_num) (by norm_num)
  have q1 : P (329515147 + 57982058496*m) ↔ P (2965636322 + 521838526464*m) := by
    rw [← nine 329515147 57982058496 2965636322 521838526464 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 329515147 57982058496 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 329515147 57982058496 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (329515147 + 57982058496*m) ↔ P (19815587 + 3486784401*m) := form_run hp 329515147 31 17 19815587 3 57982058496 3486784401 m r1137.1 r1137.2 (by norm_num) (by norm_num)
  have up1 : P (2965636322 + 521838526464*m) ↔ P (27182 + 4782969*m) := form_run hp 2965636322 31 9 27182 5 521838526464 4782969 m r1138.1 r1138.2 (by norm_num) (by norm_num)
  have t1 : P (27182 + 4782969*m) ↔ P (19815587 + 3486784401*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (1112113396 + 195689447424*m) ↔ P (10009020563 + 1761205026816*m) := by
    rw [← nine 1112113396 195689447424 10009020563 1761205026816 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1112113396 195689447424 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1112113396 195689447424 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (1112113396 + 195689447424*m) ↔ P (19815587 + 3486784401*m) := form_run hp 1112113396 28 14 19815587 6 195689447424 3486784401 m r1139.1 r1139.2 (by norm_num) (by norm_num)
  have up2 : P (10009020563 + 1761205026816*m) ↔ P (535020626 + 94143178827*m) := form_run hp 10009020563 28 15 535020626 8 1761205026816 94143178827 m r1140.1 r1140.2 (by norm_num) (by norm_num)
  have t2 : P (19815587 + 3486784401*m) ↔ P (535020626 + 94143178827*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (501016114 + 88159684608*m) ↔ P (4509145025 + 793437161472*m) := by
    rw [← nine 501016114 88159684608 4509145025 793437161472 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 501016114 88159684608 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 501016114 88159684608 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (501016114 + 88159684608*m) ↔ P (535020632 + 94143178827*m) := form_run hp 501016114 11 7 535020632 16 88159684608 94143178827 m r1141.1 r1141.2 (by norm_num) (by norm_num)
  have up3 : P (4509145025 + 793437161472*m) ↔ P (535020626 + 94143178827*m) := form_run hp 4509145025 11 5 535020626 18 793437161472 94143178827 m r1142.1 r1142.2 (by norm_num) (by norm_num)
  have t3 : P (535020626 + 94143178827*m) ↔ P (535020632 + 94143178827*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (1055638891 + 185752092672*m) ↔ P (9500750018 + 1671768834048*m) := by
    rw [← nine 1055638891 185752092672 9500750018 1671768834048 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1055638891 185752092672 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1055638891 185752092672 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (1055638891 + 185752092672*m) ↔ P (535020632 + 94143178827*m) := form_run hp 1055638891 20 12 535020632 11 185752092672 94143178827 m r1143.1 r1143.2 (by norm_num) (by norm_num)
  have up4 : P (9500750018 + 1671768834048*m) ↔ P (178340210 + 31381059609*m) := form_run hp 9500750018 20 9 178340210 13 1671768834048 31381059609 m r1144.1 r1144.2 (by norm_num) (by norm_num)
  have t4 : P (535020632 + 94143178827*m) ↔ P (178340210 + 31381059609*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (1112113387 + 195689447424*m) ↔ P (10009020482 + 1761205026816*m) := by
    rw [← nine 1112113387 195689447424 10009020482 1761205026816 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1112113387 195689447424 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1112113387 195689447424 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (1112113387 + 195689447424*m) ↔ P (2201731 + 387420489*m) := form_run hp 1112113387 28 12 2201731 6 195689447424 387420489 m r1145.1 r1145.2 (by norm_num) (by norm_num)
  have up5 : P (10009020482 + 1761205026816*m) ↔ P (178340210 + 31381059609*m) := form_run hp 10009020482 28 14 178340210 8 1761205026816 31381059609 m r1146.1 r1146.2 (by norm_num) (by norm_num)
  have t5 : P (178340210 + 31381059609*m) ↔ P (2201731 + 387420489*m) := up5.symm.trans (q5.symm.trans lo5)
  have q6 : P (1757413387 + 309237645312*m) ↔ P (15816720482 + 2783138807808*m) := by
    rw [← nine 1757413387 309237645312 15816720482 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1757413387 309237645312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1757413387 309237645312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (1757413387 + 309237645312*m) ↔ P (2201731 + 387420489*m) := form_run hp 1757413387 35 16 2201731 2 309237645312 387420489 m r1147.1 r1147.2 (by norm_num) (by norm_num)
  have up6 : P (15816720482 + 2783138807808*m) ↔ P (59446727 + 10460353203*m) := form_run hp 15816720482 35 17 59446727 4 2783138807808 10460353203 m r1148.1 r1148.2 (by norm_num) (by norm_num)
  have t6 : P (2201731 + 387420489*m) ↔ P (59446727 + 10460353203*m) := lo6.symm.trans (q6.trans up6)
  rw [nine 1757413396 309237645312 15816720563 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (s9.symm)))))))
end c73728_419

/-! ### Class n = 15107 mod 73728  (B = 63363350548 + 309237645312 m), 3 helpers -/
namespace c73728_15107
theorem r1149 : shortcutStep^[35] 63363350548 = 8820353 ∧ oddc 35 63363350548 = 14 := by decide
theorem r1150 : shortcutStep^[35] 570270154931 = 714448406 ∧ oddc 35 570270154931 = 16 := by decide
theorem r1151 : shortcutStep^[11] 223013332 = 8820353 ∧ oddc 11 223013332 = 4 := by decide
theorem r1152 : shortcutStep^[11] 2007119987 = 238149491 ∧ oddc 11 2007119987 = 5 := by decide
theorem r1153 : shortcutStep^[24] 2506070251 = 238149491 ∧ oddc 24 2506070251 = 13 := by decide
theorem r1154 : shortcutStep^[24] 22554632258 = 26461055 ∧ oddc 24 22554632258 = 9 := by decide
theorem r1155 : shortcutStep^[32] 23761256500 = 26461055 ∧ oddc 32 23761256500 = 14 := by decide
theorem r1156 : shortcutStep^[32] 213851308499 = 714448406 ∧ oddc 32 213851308499 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (63363350548 + 309237645312*m)) :
    P (63363350548 + 309237645312*m) ↔ P (9*(63363350548 + 309237645312*m) - 1) := by
  have hB : Bottom (63363350548 + 309237645312*m) := Or.inl ((mod_fact 63363350548 309237645312 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (63363350548 + 309237645312*m) ↔ P (8820353 + 43046721*m) := form_run hp 63363350548 35 14 8820353 2 309237645312 43046721 m r1149.1 r1149.2 (by norm_num) (by norm_num)
  have s9 : P (570270154931 + 2783138807808*m) ↔ P (714448406 + 3486784401*m) := form_run hp 570270154931 35 16 714448406 4 2783138807808 3486784401 m r1150.1 r1150.2 (by norm_num) (by norm_num)
  have q1 : P (223013332 + 1088391168*m) ↔ P (2007119987 + 9795520512*m) := by
    rw [← nine 223013332 1088391168 2007119987 9795520512 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 223013332 1088391168 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 223013332 1088391168 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (223013332 + 1088391168*m) ↔ P (8820353 + 43046721*m) := form_run hp 223013332 11 4 8820353 12 1088391168 43046721 m r1151.1 r1151.2 (by norm_num) (by norm_num)
  have up1 : P (2007119987 + 9795520512*m) ↔ P (238149491 + 1162261467*m) := form_run hp 2007119987 11 5 238149491 14 9795520512 1162261467 m r1152.1 r1152.2 (by norm_num) (by norm_num)
  have t1 : P (8820353 + 43046721*m) ↔ P (238149491 + 1162261467*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (2506070251 + 12230590464*m) ↔ P (22554632258 + 110075314176*m) := by
    rw [← nine 2506070251 12230590464 22554632258 110075314176 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2506070251 12230590464 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2506070251 12230590464 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (2506070251 + 12230590464*m) ↔ P (238149491 + 1162261467*m) := form_run hp 2506070251 24 13 238149491 6 12230590464 1162261467 m r1153.1 r1153.2 (by norm_num) (by norm_num)
  have up2 : P (22554632258 + 110075314176*m) ↔ P (26461055 + 129140163*m) := form_run hp 22554632258 24 9 26461055 8 110075314176 129140163 m r1154.1 r1154.2 (by norm_num) (by norm_num)
  have t2 : P (238149491 + 1162261467*m) ↔ P (26461055 + 129140163*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (23761256500 + 115964116992*m) ↔ P (213851308499 + 1043677052928*m) := by
    rw [← nine 23761256500 115964116992 213851308499 1043677052928 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 23761256500 115964116992 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 23761256500 115964116992 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (23761256500 + 115964116992*m) ↔ P (26461055 + 129140163*m) := form_run hp 23761256500 32 14 26461055 3 115964116992 129140163 m r1155.1 r1155.2 (by norm_num) (by norm_num)
  have up3 : P (213851308499 + 1043677052928*m) ↔ P (714448406 + 3486784401*m) := form_run hp 213851308499 32 15 714448406 5 1043677052928 3486784401 m r1156.1 r1156.2 (by norm_num) (by norm_num)
  have t3 : P (26461055 + 129140163*m) ↔ P (714448406 + 3486784401*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 63363350548 309237645312 570270154931 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c73728_15107

/-! ### Class n = 17411 mod 73728  (B = 73027026964 + 309237645312 m), 3 helpers -/
namespace c73728_17411
theorem r1157 : shortcutStep^[35] 73027026964 = 1129508 ∧ oddc 35 73027026964 = 12 := by decide
theorem r1158 : shortcutStep^[35] 657243242675 = 2470231255 ∧ oddc 35 657243242675 = 17 := by decide
theorem r1159 : shortcutStep^[22] 2166206932 = 1129508 ∧ oddc 22 2166206932 = 7 := by decide
theorem r1160 : shortcutStep^[22] 19495862387 = 30496682 ∧ oddc 22 19495862387 = 8 := by decide
theorem r1161 : shortcutStep^[25] 5776551892 = 2470231262 ∧ oddc 25 5776551892 = 15 := by decide
theorem r1162 : shortcutStep^[25] 51988967027 = 30496682 ∧ oddc 25 51988967027 = 9 := by decide
theorem r1163 : shortcutStep^[35] 73027026955 = 2470231262 ∧ oddc 35 73027026955 = 19 := by decide
theorem r1164 : shortcutStep^[35] 657243242594 = 2470231255 ∧ oddc 35 657243242594 = 17 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (73027026964 + 309237645312*m)) :
    P (73027026964 + 309237645312*m) ↔ P (9*(73027026964 + 309237645312*m) - 1) := by
  have hB : Bottom (73027026964 + 309237645312*m) := Or.inl ((mod_fact 73027026964 309237645312 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (73027026964 + 309237645312*m) ↔ P (1129508 + 4782969*m) := form_run hp 73027026964 35 12 1129508 2 309237645312 4782969 m r1157.1 r1157.2 (by norm_num) (by norm_num)
  have s9 : P (657243242675 + 2783138807808*m) ↔ P (2470231255 + 10460353203*m) := form_run hp 657243242675 35 17 2470231255 4 2783138807808 10460353203 m r1158.1 r1158.2 (by norm_num) (by norm_num)
  have q1 : P (2166206932 + 9172942848*m) ↔ P (19495862387 + 82556485632*m) := by
    rw [← nine 2166206932 9172942848 19495862387 82556485632 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 2166206932 9172942848 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 2166206932 9172942848 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (2166206932 + 9172942848*m) ↔ P (1129508 + 4782969*m) := form_run hp 2166206932 22 7 1129508 7 9172942848 4782969 m r1159.1 r1159.2 (by norm_num) (by norm_num)
  have up1 : P (19495862387 + 82556485632*m) ↔ P (30496682 + 129140163*m) := form_run hp 19495862387 22 8 30496682 9 82556485632 129140163 m r1160.1 r1160.2 (by norm_num) (by norm_num)
  have t1 : P (1129508 + 4782969*m) ↔ P (30496682 + 129140163*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (5776551892 + 24461180928*m) ↔ P (51988967027 + 220150628352*m) := by
    rw [← nine 5776551892 24461180928 51988967027 220150628352 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 5776551892 24461180928 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 5776551892 24461180928 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (5776551892 + 24461180928*m) ↔ P (2470231262 + 10460353203*m) := form_run hp 5776551892 25 15 2470231262 6 24461180928 10460353203 m r1161.1 r1161.2 (by norm_num) (by norm_num)
  have up2 : P (51988967027 + 220150628352*m) ↔ P (30496682 + 129140163*m) := form_run hp 51988967027 25 9 30496682 8 220150628352 129140163 m r1162.1 r1162.2 (by norm_num) (by norm_num)
  have t2 : P (30496682 + 129140163*m) ↔ P (2470231262 + 10460353203*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (73027026955 + 309237645312*m) ↔ P (657243242594 + 2783138807808*m) := by
    rw [← nine 73027026955 309237645312 657243242594 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 73027026955 309237645312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 73027026955 309237645312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (73027026955 + 309237645312*m) ↔ P (2470231262 + 10460353203*m) := form_run hp 73027026955 35 19 2470231262 2 309237645312 10460353203 m r1163.1 r1163.2 (by norm_num) (by norm_num)
  have up3 : P (657243242594 + 2783138807808*m) ↔ P (2470231255 + 10460353203*m) := form_run hp 657243242594 35 17 2470231255 4 2783138807808 10460353203 m r1164.1 r1164.2 (by norm_num) (by norm_num)
  have t3 : P (2470231262 + 10460353203*m) ↔ P (2470231255 + 10460353203*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 73027026964 309237645312 657243242675 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c73728_17411

/-! ### Class n = 35843 mod 73728  (B = 150336438292 + 309237645312 m), 5 helpers -/
namespace c73728_35843
theorem r1165 : shortcutStep^[35] 150336438292 = 258361 ∧ oddc 35 150336438292 = 10 := by decide
theorem r1166 : shortcutStep^[35] 1353027944627 = 5085319556 ∧ oddc 35 1353027944627 = 17 := by decide
theorem r1167 : shortcutStep^[26] 23783694283 = 258361 ∧ oddc 26 23783694283 = 6 := by decide
theorem r1168 : shortcutStep^[26] 214053248546 = 1695106520 ∧ oddc 26 214053248546 = 12 := by decide
theorem r1169 : shortcutStep^[12] 85717979083 = 1695106520 ∧ oddc 12 85717979083 = 4 := by decide
theorem r1170 : shortcutStep^[12] 771461811746 = 137303628119 ∧ oddc 12 771461811746 = 6 := by decide
theorem r1171 : shortcutStep^[24] 53513312347 = 137303628115 ∧ oddc 24 53513312347 = 16 := by decide
theorem r1172 : shortcutStep^[24] 481619811122 = 137303628119 ∧ oddc 24 481619811122 = 14 := by decide
theorem r1173 : shortcutStep^[27] 47567388754 = 45767876066 ∧ oddc 27 47567388754 = 17 := by decide
theorem r1174 : shortcutStep^[27] 428106498785 = 137303628115 ∧ oddc 27 428106498785 = 16 := by decide
theorem r1175 : shortcutStep^[35] 150336438283 = 45767876066 ∧ oddc 35 150336438283 = 21 := by decide
theorem r1176 : shortcutStep^[35] 1353027944546 = 5085319556 ∧ oddc 35 1353027944546 = 17 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (150336438292 + 309237645312*m)) :
    P (150336438292 + 309237645312*m) ↔ P (9*(150336438292 + 309237645312*m) - 1) := by
  have hB : Bottom (150336438292 + 309237645312*m) := Or.inl ((mod_fact 150336438292 309237645312 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (150336438292 + 309237645312*m) ↔ P (258361 + 531441*m) := form_run hp 150336438292 35 10 258361 2 309237645312 531441 m r1165.1 r1165.2 (by norm_num) (by norm_num)
  have s9 : P (1353027944627 + 2783138807808*m) ↔ P (5085319556 + 10460353203*m) := form_run hp 1353027944627 35 17 5085319556 4 2783138807808 10460353203 m r1166.1 r1166.2 (by norm_num) (by norm_num)
  have q1 : P (23783694283 + 48922361856*m) ↔ P (214053248546 + 440301256704*m) := by
    rw [← nine 23783694283 48922361856 214053248546 440301256704 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 23783694283 48922361856 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 23783694283 48922361856 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (23783694283 + 48922361856*m) ↔ P (258361 + 531441*m) := form_run hp 23783694283 26 6 258361 6 48922361856 531441 m r1167.1 r1167.2 (by norm_num) (by norm_num)
  have up1 : P (214053248546 + 440301256704*m) ↔ P (1695106520 + 3486784401*m) := form_run hp 214053248546 26 12 1695106520 8 440301256704 3486784401 m r1168.1 r1168.2 (by norm_num) (by norm_num)
  have t1 : P (258361 + 531441*m) ↔ P (1695106520 + 3486784401*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (85717979083 + 176319369216*m) ↔ P (771461811746 + 1586874322944*m) := by
    rw [← nine 85717979083 176319369216 771461811746 1586874322944 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 85717979083 176319369216 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 85717979083 176319369216 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (85717979083 + 176319369216*m) ↔ P (1695106520 + 3486784401*m) := form_run hp 85717979083 12 4 1695106520 16 176319369216 3486784401 m r1169.1 r1169.2 (by norm_num) (by norm_num)
  have up2 : P (771461811746 + 1586874322944*m) ↔ P (137303628119 + 282429536481*m) := form_run hp 771461811746 12 6 137303628119 18 1586874322944 282429536481 m r1170.1 r1170.2 (by norm_num) (by norm_num)
  have t2 : P (1695106520 + 3486784401*m) ↔ P (137303628119 + 282429536481*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (53513312347 + 110075314176*m) ↔ P (481619811122 + 990677827584*m) := by
    rw [← nine 53513312347 110075314176 481619811122 990677827584 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 53513312347 110075314176 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 53513312347 110075314176 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (53513312347 + 110075314176*m) ↔ P (137303628115 + 282429536481*m) := form_run hp 53513312347 24 16 137303628115 8 110075314176 282429536481 m r1171.1 r1171.2 (by norm_num) (by norm_num)
  have up3 : P (481619811122 + 990677827584*m) ↔ P (137303628119 + 282429536481*m) := form_run hp 481619811122 24 14 137303628119 10 990677827584 282429536481 m r1172.1 r1172.2 (by norm_num) (by norm_num)
  have t3 : P (137303628119 + 282429536481*m) ↔ P (137303628115 + 282429536481*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (47567388754 + 97844723712*m) ↔ P (428106498785 + 880602513408*m) := by
    rw [← nine 47567388754 97844723712 428106498785 880602513408 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 47567388754 97844723712 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 47567388754 97844723712 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (47567388754 + 97844723712*m) ↔ P (45767876066 + 94143178827*m) := form_run hp 47567388754 27 17 45767876066 6 97844723712 94143178827 m r1173.1 r1173.2 (by norm_num) (by norm_num)
  have up4 : P (428106498785 + 880602513408*m) ↔ P (137303628115 + 282429536481*m) := form_run hp 428106498785 27 16 137303628115 8 880602513408 282429536481 m r1174.1 r1174.2 (by norm_num) (by norm_num)
  have t4 : P (137303628115 + 282429536481*m) ↔ P (45767876066 + 94143178827*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (150336438283 + 309237645312*m) ↔ P (1353027944546 + 2783138807808*m) := by
    rw [← nine 150336438283 309237645312 1353027944546 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 150336438283 309237645312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 150336438283 309237645312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (150336438283 + 309237645312*m) ↔ P (45767876066 + 94143178827*m) := form_run hp 150336438283 35 21 45767876066 2 309237645312 94143178827 m r1175.1 r1175.2 (by norm_num) (by norm_num)
  have up5 : P (1353027944546 + 2783138807808*m) ↔ P (5085319556 + 10460353203*m) := form_run hp 1353027944546 35 17 5085319556 4 2783138807808 10460353203 m r1176.1 r1176.2 (by norm_num) (by norm_num)
  have t5 : P (45767876066 + 94143178827*m) ↔ P (5085319556 + 10460353203*m) := lo5.symm.trans (q5.trans up5)
  rw [nine 150336438292 309237645312 1353027944627 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (s9.symm))))))
end c73728_35843

/-! ### Class n = 37283 mod 73728  (B = 156376236052 + 309237645312 m), 4 helpers -/
namespace c73728_37283
theorem r1177 : shortcutStep^[35] 156376236052 = 7256000 ∧ oddc 35 156376236052 = 13 := by decide
theorem r1178 : shortcutStep^[35] 1407386124467 = 1763207776 ∧ oddc 35 1407386124467 = 16 := by decide
theorem r1179 : shortcutStep^[26] 8246403019 = 7256000 ∧ oddc 26 8246403019 = 10 := by decide
theorem r1180 : shortcutStep^[26] 74217627170 = 65303992 ∧ oddc 26 74217627170 = 10 := by decide
theorem r1181 : shortcutStep^[30] 131942449522 = 1763207783 ∧ oddc 30 131942449522 = 15 := by decide
theorem r1182 : shortcutStep^[30] 1187482045697 = 65303992 ∧ oddc 30 1187482045697 = 10 := by decide
theorem r1183 : shortcutStep^[16] 5870730331 = 587735927 ∧ oddc 16 5870730331 = 8 := by decide
theorem r1184 : shortcutStep^[16] 52836572978 = 1763207783 ∧ oddc 16 52836572978 = 7 := by decide
theorem r1185 : shortcutStep^[35] 156376236043 = 587735927 ∧ oddc 35 156376236043 = 17 := by decide
theorem r1186 : shortcutStep^[35] 1407386124386 = 1763207776 ∧ oddc 35 1407386124386 = 16 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (156376236052 + 309237645312*m)) :
    P (156376236052 + 309237645312*m) ↔ P (9*(156376236052 + 309237645312*m) - 1) := by
  have hB : Bottom (156376236052 + 309237645312*m) := Or.inl ((mod_fact 156376236052 309237645312 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (156376236052 + 309237645312*m) ↔ P (7256000 + 14348907*m) := form_run hp 156376236052 35 13 7256000 2 309237645312 14348907 m r1177.1 r1177.2 (by norm_num) (by norm_num)
  have s9 : P (1407386124467 + 2783138807808*m) ↔ P (1763207776 + 3486784401*m) := form_run hp 1407386124467 35 16 1763207776 4 2783138807808 3486784401 m r1178.1 r1178.2 (by norm_num) (by norm_num)
  have q1 : P (8246403019 + 16307453952*m) ↔ P (74217627170 + 146767085568*m) := by
    rw [← nine 8246403019 16307453952 74217627170 146767085568 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 8246403019 16307453952 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 8246403019 16307453952 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (8246403019 + 16307453952*m) ↔ P (7256000 + 14348907*m) := form_run hp 8246403019 26 10 7256000 5 16307453952 14348907 m r1179.1 r1179.2 (by norm_num) (by norm_num)
  have up1 : P (74217627170 + 146767085568*m) ↔ P (65303992 + 129140163*m) := form_run hp 74217627170 26 10 65303992 7 146767085568 129140163 m r1180.1 r1180.2 (by norm_num) (by norm_num)
  have t1 : P (7256000 + 14348907*m) ↔ P (65303992 + 129140163*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (131942449522 + 260919263232*m) ↔ P (1187482045697 + 2348273369088*m) := by
    rw [← nine 131942449522 260919263232 1187482045697 2348273369088 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 131942449522 260919263232 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 131942449522 260919263232 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (131942449522 + 260919263232*m) ↔ P (1763207783 + 3486784401*m) := form_run hp 131942449522 30 15 1763207783 5 260919263232 3486784401 m r1181.1 r1181.2 (by norm_num) (by norm_num)
  have up2 : P (1187482045697 + 2348273369088*m) ↔ P (65303992 + 129140163*m) := form_run hp 1187482045697 30 10 65303992 7 2348273369088 129140163 m r1182.1 r1182.2 (by norm_num) (by norm_num)
  have t2 : P (65303992 + 129140163*m) ↔ P (1763207783 + 3486784401*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (5870730331 + 11609505792*m) ↔ P (52836572978 + 104485552128*m) := by
    rw [← nine 5870730331 11609505792 52836572978 104485552128 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 5870730331 11609505792 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 5870730331 11609505792 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (5870730331 + 11609505792*m) ↔ P (587735927 + 1162261467*m) := form_run hp 5870730331 16 8 587735927 11 11609505792 1162261467 m r1183.1 r1183.2 (by norm_num) (by norm_num)
  have up3 : P (52836572978 + 104485552128*m) ↔ P (1763207783 + 3486784401*m) := form_run hp 52836572978 16 7 1763207783 13 104485552128 3486784401 m r1184.1 r1184.2 (by norm_num) (by norm_num)
  have t3 : P (1763207783 + 3486784401*m) ↔ P (587735927 + 1162261467*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (156376236043 + 309237645312*m) ↔ P (1407386124386 + 2783138807808*m) := by
    rw [← nine 156376236043 309237645312 1407386124386 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 156376236043 309237645312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 156376236043 309237645312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (156376236043 + 309237645312*m) ↔ P (587735927 + 1162261467*m) := form_run hp 156376236043 35 17 587735927 2 309237645312 1162261467 m r1185.1 r1185.2 (by norm_num) (by norm_num)
  have up4 : P (1407386124386 + 2783138807808*m) ↔ P (1763207776 + 3486784401*m) := form_run hp 1407386124386 35 16 1763207776 4 2783138807808 3486784401 m r1186.1 r1186.2 (by norm_num) (by norm_num)
  have t4 : P (587735927 + 1162261467*m) ↔ P (1763207776 + 3486784401*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 156376236052 309237645312 1407386124467 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c73728_37283

/-! ### Class n = 54275 mod 73728  (B = 227645849620 + 309237645312 m), 5 helpers -/
namespace c73728_54275
theorem r1187 : shortcutStep^[35] 227645849620 = 1173664 ∧ oddc 35 227645849620 = 11 := by decide
theorem r1188 : shortcutStep^[35] 2048812646579 = 23101223570 ∧ oddc 35 2048812646579 = 18 := by decide
theorem r1189 : shortcutStep^[20] 45580579156 = 1173664 ∧ oddc 20 45580579156 = 3 := by decide
theorem r1190 : shortcutStep^[20] 410225212403 = 2566802615 ∧ oddc 20 410225212403 = 8 := by decide
theorem r1191 : shortcutStep^[27] 2667724795 = 2566802615 ∧ oddc 27 2667724795 = 17 := by decide
theorem r1192 : shortcutStep^[27] 24009523154 = 2566802621 ∧ oddc 27 24009523154 = 15 := by decide
theorem r1193 : shortcutStep^[15] 115375841227 = 2566802621 ∧ oddc 15 115375841227 = 6 := by decide
theorem r1194 : shortcutStep^[15] 1038382571042 = 23101223581 ∧ oddc 15 1038382571042 = 6 := by decide
theorem r1195 : shortcutStep^[16] 25639075828 = 23101223591 ∧ oddc 16 25639075828 = 10 := by decide
theorem r1196 : shortcutStep^[16] 230751682451 = 23101223581 ∧ oddc 16 230751682451 = 8 := by decide
theorem r1197 : shortcutStep^[35] 227645849611 = 23101223591 ∧ oddc 35 227645849611 = 20 := by decide
theorem r1198 : shortcutStep^[35] 2048812646498 = 23101223570 ∧ oddc 35 2048812646498 = 18 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (227645849620 + 309237645312*m)) :
    P (227645849620 + 309237645312*m) ↔ P (9*(227645849620 + 309237645312*m) - 1) := by
  have hB : Bottom (227645849620 + 309237645312*m) := Or.inl ((mod_fact 227645849620 309237645312 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (227645849620 + 309237645312*m) ↔ P (1173664 + 1594323*m) := form_run hp 227645849620 35 11 1173664 2 309237645312 1594323 m r1187.1 r1187.2 (by norm_num) (by norm_num)
  have s9 : P (2048812646579 + 2783138807808*m) ↔ P (23101223570 + 31381059609*m) := form_run hp 2048812646579 35 18 23101223570 4 2783138807808 31381059609 m r1188.1 r1188.2 (by norm_num) (by norm_num)
  have q1 : P (45580579156 + 61917364224*m) ↔ P (410225212403 + 557256278016*m) := by
    rw [← nine 45580579156 61917364224 410225212403 557256278016 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 45580579156 61917364224 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 45580579156 61917364224 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (45580579156 + 61917364224*m) ↔ P (1173664 + 1594323*m) := form_run hp 45580579156 20 3 1173664 10 61917364224 1594323 m r1189.1 r1189.2 (by norm_num) (by norm_num)
  have up1 : P (410225212403 + 557256278016*m) ↔ P (2566802615 + 3486784401*m) := form_run hp 410225212403 20 8 2566802615 12 557256278016 3486784401 m r1190.1 r1190.2 (by norm_num) (by norm_num)
  have t1 : P (1173664 + 1594323*m) ↔ P (2566802615 + 3486784401*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (2667724795 + 3623878656*m) ↔ P (24009523154 + 32614907904*m) := by
    rw [← nine 2667724795 3623878656 24009523154 32614907904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2667724795 3623878656 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2667724795 3623878656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (2667724795 + 3623878656*m) ↔ P (2566802615 + 3486784401*m) := form_run hp 2667724795 27 17 2566802615 3 3623878656 3486784401 m r1191.1 r1191.2 (by norm_num) (by norm_num)
  have up2 : P (24009523154 + 32614907904*m) ↔ P (2566802621 + 3486784401*m) := form_run hp 24009523154 27 15 2566802621 5 32614907904 3486784401 m r1192.1 r1192.2 (by norm_num) (by norm_num)
  have t2 : P (2566802615 + 3486784401*m) ↔ P (2566802621 + 3486784401*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (115375841227 + 156728328192*m) ↔ P (1038382571042 + 1410554953728*m) := by
    rw [← nine 115375841227 156728328192 1038382571042 1410554953728 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 115375841227 156728328192 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 115375841227 156728328192 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (115375841227 + 156728328192*m) ↔ P (2566802621 + 3486784401*m) := form_run hp 115375841227 15 6 2566802621 14 156728328192 3486784401 m r1193.1 r1193.2 (by norm_num) (by norm_num)
  have up3 : P (1038382571042 + 1410554953728*m) ↔ P (23101223581 + 31381059609*m) := form_run hp 1038382571042 15 6 23101223581 16 1410554953728 31381059609 m r1194.1 r1194.2 (by norm_num) (by norm_num)
  have t3 : P (2566802621 + 3486784401*m) ↔ P (23101223581 + 31381059609*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (25639075828 + 34828517376*m) ↔ P (230751682451 + 313456656384*m) := by
    rw [← nine 25639075828 34828517376 230751682451 313456656384 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 25639075828 34828517376 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 25639075828 34828517376 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (25639075828 + 34828517376*m) ↔ P (23101223591 + 31381059609*m) := form_run hp 25639075828 16 10 23101223591 12 34828517376 31381059609 m r1195.1 r1195.2 (by norm_num) (by norm_num)
  have up4 : P (230751682451 + 313456656384*m) ↔ P (23101223581 + 31381059609*m) := form_run hp 230751682451 16 8 23101223581 14 313456656384 31381059609 m r1196.1 r1196.2 (by norm_num) (by norm_num)
  have t4 : P (23101223581 + 31381059609*m) ↔ P (23101223591 + 31381059609*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (227645849611 + 309237645312*m) ↔ P (2048812646498 + 2783138807808*m) := by
    rw [← nine 227645849611 309237645312 2048812646498 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 227645849611 309237645312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 227645849611 309237645312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (227645849611 + 309237645312*m) ↔ P (23101223591 + 31381059609*m) := form_run hp 227645849611 35 20 23101223591 2 309237645312 31381059609 m r1197.1 r1197.2 (by norm_num) (by norm_num)
  have up5 : P (2048812646498 + 2783138807808*m) ↔ P (23101223570 + 31381059609*m) := form_run hp 2048812646498 35 18 23101223570 4 2783138807808 31381059609 m r1198.1 r1198.2 (by norm_num) (by norm_num)
  have t5 : P (23101223591 + 31381059609*m) ↔ P (23101223570 + 31381059609*m) := lo5.symm.trans (q5.trans up5)
  rw [nine 227645849620 309237645312 2048812646579 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (s9.symm))))))
end c73728_54275

end CollatzConjecture.ThreeRow224Height20p12
