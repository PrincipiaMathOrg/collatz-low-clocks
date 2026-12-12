import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 224 at the original Three wallet, exact height 20: class theorems, part 13 of 14

Generated chain certificates consumed by `ThreeRow224Height20.q224_height20`; see that file. -/

namespace CollatzConjecture.ThreeRow224Height20p13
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

/-! ### Class n = 51971 mod 147456  (B = 217982173204 + 618475290624 m), 7 helpers -/
namespace c147456_51971
theorem r1199 : shortcutStep^[36] 217982173204 = 15171857 ∧ oddc 36 217982173204 = 14 := by decide
theorem r1200 : shortcutStep^[36] 1961839558835 = 409640101 ∧ oddc 36 1961839558835 = 15 := by decide
theorem r1201 : shortcutStep^[21] 43645661524 = 15171857 ∧ oddc 21 43645661524 = 6 := by decide
theorem r1202 : shortcutStep^[21] 392810953715 = 1228920302 ∧ oddc 21 392810953715 = 8 := by decide
theorem r1203 : shortcutStep^[23] 58194215380 = 409640102 ∧ oddc 23 58194215380 = 10 := by decide
theorem r1204 : shortcutStep^[23] 523747938419 = 1228920302 ∧ oddc 23 523747938419 = 9 := by decide
theorem r1205 : shortcutStep^[14] 82858560724 = 409640102 ∧ oddc 14 82858560724 = 4 := by decide
theorem r1206 : shortcutStep^[14] 745727046515 = 33180848201 ∧ oddc 14 745727046515 = 6 := by decide
theorem r1207 : shortcutStep^[14] 9206506747 = 33180848207 ∧ oddc 14 9206506747 = 10 := by decide
theorem r1208 : shortcutStep^[14] 82858560722 = 33180848201 ∧ oddc 14 82858560722 = 8 := by decide
theorem r1209 : shortcutStep^[16] 110478080971 = 33180848207 ∧ oddc 16 110478080971 = 9 := by decide
theorem r1210 : shortcutStep^[16] 994302728738 = 33180848203 ∧ oddc 16 994302728738 = 7 := by decide
theorem r1211 : shortcutStep^[17] 24550684660 = 11060282740 ∧ oddc 17 24550684660 = 10 := by decide
theorem r1212 : shortcutStep^[17] 220956161939 = 33180848203 ∧ oddc 17 220956161939 = 9 := by decide
theorem r1213 : shortcutStep^[36] 217982173195 = 11060282740 ∧ oddc 36 217982173195 = 20 := by decide
theorem r1214 : shortcutStep^[36] 1961839558754 = 409640101 ∧ oddc 36 1961839558754 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (217982173204 + 618475290624*m)) :
    P (217982173204 + 618475290624*m) ↔ P (9*(217982173204 + 618475290624*m) - 1) := by
  have hB : Bottom (217982173204 + 618475290624*m) := Or.inl ((mod_fact 217982173204 618475290624 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (217982173204 + 618475290624*m) ↔ P (15171857 + 43046721*m) := form_run hp 217982173204 36 14 15171857 2 618475290624 43046721 m r1199.1 r1199.2 (by norm_num) (by norm_num)
  have s9 : P (1961839558835 + 5566277615616*m) ↔ P (409640101 + 1162261467*m) := form_run hp 1961839558835 36 15 409640101 4 5566277615616 1162261467 m r1200.1 r1200.2 (by norm_num) (by norm_num)
  have q1 : P (43645661524 + 123834728448*m) ↔ P (392810953715 + 1114512556032*m) := by
    rw [← nine 43645661524 123834728448 392810953715 1114512556032 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 43645661524 123834728448 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 43645661524 123834728448 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (43645661524 + 123834728448*m) ↔ P (15171857 + 43046721*m) := form_run hp 43645661524 21 6 15171857 10 123834728448 43046721 m r1201.1 r1201.2 (by norm_num) (by norm_num)
  have up1 : P (392810953715 + 1114512556032*m) ↔ P (1228920302 + 3486784401*m) := form_run hp 392810953715 21 8 1228920302 12 1114512556032 3486784401 m r1202.1 r1202.2 (by norm_num) (by norm_num)
  have t1 : P (15171857 + 43046721*m) ↔ P (1228920302 + 3486784401*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (58194215380 + 165112971264*m) ↔ P (523747938419 + 1486016741376*m) := by
    rw [← nine 58194215380 165112971264 523747938419 1486016741376 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 58194215380 165112971264 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 58194215380 165112971264 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (58194215380 + 165112971264*m) ↔ P (409640102 + 1162261467*m) := form_run hp 58194215380 23 10 409640102 9 165112971264 1162261467 m r1203.1 r1203.2 (by norm_num) (by norm_num)
  have up2 : P (523747938419 + 1486016741376*m) ↔ P (1228920302 + 3486784401*m) := form_run hp 523747938419 23 9 1228920302 11 1486016741376 3486784401 m r1204.1 r1204.2 (by norm_num) (by norm_num)
  have t2 : P (1228920302 + 3486784401*m) ↔ P (409640102 + 1162261467*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (82858560724 + 235092492288*m) ↔ P (745727046515 + 2115832430592*m) := by
    rw [← nine 82858560724 235092492288 745727046515 2115832430592 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 82858560724 235092492288 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 82858560724 235092492288 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (82858560724 + 235092492288*m) ↔ P (409640102 + 1162261467*m) := form_run hp 82858560724 14 4 409640102 15 235092492288 1162261467 m r1205.1 r1205.2 (by norm_num) (by norm_num)
  have up3 : P (745727046515 + 2115832430592*m) ↔ P (33180848201 + 94143178827*m) := form_run hp 745727046515 14 6 33180848201 17 2115832430592 94143178827 m r1206.1 r1206.2 (by norm_num) (by norm_num)
  have t3 : P (409640102 + 1162261467*m) ↔ P (33180848201 + 94143178827*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (9206506747 + 26121388032*m) ↔ P (82858560722 + 235092492288*m) := by
    rw [← nine 9206506747 26121388032 82858560722 235092492288 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 9206506747 26121388032 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 9206506747 26121388032 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (9206506747 + 26121388032*m) ↔ P (33180848207 + 94143178827*m) := form_run hp 9206506747 14 10 33180848207 13 26121388032 94143178827 m r1207.1 r1207.2 (by norm_num) (by norm_num)
  have up4 : P (82858560722 + 235092492288*m) ↔ P (33180848201 + 94143178827*m) := form_run hp 82858560722 14 8 33180848201 15 235092492288 94143178827 m r1208.1 r1208.2 (by norm_num) (by norm_num)
  have t4 : P (33180848201 + 94143178827*m) ↔ P (33180848207 + 94143178827*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (110478080971 + 313456656384*m) ↔ P (994302728738 + 2821109907456*m) := by
    rw [← nine 110478080971 313456656384 994302728738 2821109907456 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 110478080971 313456656384 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 110478080971 313456656384 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (110478080971 + 313456656384*m) ↔ P (33180848207 + 94143178827*m) := form_run hp 110478080971 16 9 33180848207 14 313456656384 94143178827 m r1209.1 r1209.2 (by norm_num) (by norm_num)
  have up5 : P (994302728738 + 2821109907456*m) ↔ P (33180848203 + 94143178827*m) := form_run hp 994302728738 16 7 33180848203 16 2821109907456 94143178827 m r1210.1 r1210.2 (by norm_num) (by norm_num)
  have t5 : P (33180848207 + 94143178827*m) ↔ P (33180848203 + 94143178827*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (24550684660 + 69657034752*m) ↔ P (220956161939 + 626913312768*m) := by
    rw [← nine 24550684660 69657034752 220956161939 626913312768 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 24550684660 69657034752 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 24550684660 69657034752 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (24550684660 + 69657034752*m) ↔ P (11060282740 + 31381059609*m) := form_run hp 24550684660 17 10 11060282740 12 69657034752 31381059609 m r1211.1 r1211.2 (by norm_num) (by norm_num)
  have up6 : P (220956161939 + 626913312768*m) ↔ P (33180848203 + 94143178827*m) := form_run hp 220956161939 17 9 33180848203 14 626913312768 94143178827 m r1212.1 r1212.2 (by norm_num) (by norm_num)
  have t6 : P (33180848203 + 94143178827*m) ↔ P (11060282740 + 31381059609*m) := up6.symm.trans (q6.symm.trans lo6)
  have q7 : P (217982173195 + 618475290624*m) ↔ P (1961839558754 + 5566277615616*m) := by
    rw [← nine 217982173195 618475290624 1961839558754 5566277615616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 217982173195 618475290624 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 217982173195 618475290624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (217982173195 + 618475290624*m) ↔ P (11060282740 + 31381059609*m) := form_run hp 217982173195 36 20 11060282740 2 618475290624 31381059609 m r1213.1 r1213.2 (by norm_num) (by norm_num)
  have up7 : P (1961839558754 + 5566277615616*m) ↔ P (409640101 + 1162261467*m) := form_run hp 1961839558754 36 15 409640101 4 5566277615616 1162261467 m r1214.1 r1214.2 (by norm_num) (by norm_num)
  have t7 : P (11060282740 + 31381059609*m) ↔ P (409640101 + 1162261467*m) := lo7.symm.trans (q7.trans up7)
  rw [nine 217982173204 618475290624 1961839558835 5566277615616 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (s9.symm))))))))
end c147456_51971

/-! ### Class n = 72707 mod 147456  (B = 304955260948 + 618475290624 m), 5 helpers -/
namespace c147456_72707
theorem r1215 : shortcutStep^[36] 304955260948 = 2358368 ∧ oddc 36 304955260948 = 12 := by decide
theorem r1216 : shortcutStep^[36] 2744597348531 = 5157748079 ∧ oddc 36 2744597348531 = 17 := by decide
theorem r1217 : shortcutStep^[21] 61059920212 = 2358368 ∧ oddc 21 61059920212 = 4 := by decide
theorem r1218 : shortcutStep^[21] 549539281907 = 5157748073 ∧ oddc 21 549539281907 = 9 := by decide
theorem r1219 : shortcutStep^[28] 3573694459 = 5157748073 ∧ oddc 28 3573694459 = 18 := by decide
theorem r1220 : shortcutStep^[28] 32163250130 = 5157748082 ∧ oddc 28 32163250130 = 16 := by decide
theorem r1221 : shortcutStep^[16] 154557923275 = 5157748082 ∧ oddc 16 154557923275 = 7 := by decide
theorem r1222 : shortcutStep^[16] 1391021309474 = 46419732725 ∧ oddc 16 1391021309474 = 7 := by decide
theorem r1223 : shortcutStep^[17] 34346205172 = 46419732740 ∧ oddc 17 34346205172 = 11 := by decide
theorem r1224 : shortcutStep^[17] 309115846547 = 46419732725 ∧ oddc 17 309115846547 = 9 := by decide
theorem r1225 : shortcutStep^[36] 304955260939 = 46419732740 ∧ oddc 36 304955260939 = 21 := by decide
theorem r1226 : shortcutStep^[36] 2744597348450 = 5157748079 ∧ oddc 36 2744597348450 = 17 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (304955260948 + 618475290624*m)) :
    P (304955260948 + 618475290624*m) ↔ P (9*(304955260948 + 618475290624*m) - 1) := by
  have hB : Bottom (304955260948 + 618475290624*m) := Or.inl ((mod_fact 304955260948 618475290624 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (304955260948 + 618475290624*m) ↔ P (2358368 + 4782969*m) := form_run hp 304955260948 36 12 2358368 2 618475290624 4782969 m r1215.1 r1215.2 (by norm_num) (by norm_num)
  have s9 : P (2744597348531 + 5566277615616*m) ↔ P (5157748079 + 10460353203*m) := form_run hp 2744597348531 36 17 5157748079 4 5566277615616 10460353203 m r1216.1 r1216.2 (by norm_num) (by norm_num)
  have q1 : P (61059920212 + 123834728448*m) ↔ P (549539281907 + 1114512556032*m) := by
    rw [← nine 61059920212 123834728448 549539281907 1114512556032 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 61059920212 123834728448 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 61059920212 123834728448 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (61059920212 + 123834728448*m) ↔ P (2358368 + 4782969*m) := form_run hp 61059920212 21 4 2358368 10 123834728448 4782969 m r1217.1 r1217.2 (by norm_num) (by norm_num)
  have up1 : P (549539281907 + 1114512556032*m) ↔ P (5157748073 + 10460353203*m) := form_run hp 549539281907 21 9 5157748073 12 1114512556032 10460353203 m r1218.1 r1218.2 (by norm_num) (by norm_num)
  have t1 : P (2358368 + 4782969*m) ↔ P (5157748073 + 10460353203*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (3573694459 + 7247757312*m) ↔ P (32163250130 + 65229815808*m) := by
    rw [← nine 3573694459 7247757312 32163250130 65229815808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 3573694459 7247757312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 3573694459 7247757312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (3573694459 + 7247757312*m) ↔ P (5157748073 + 10460353203*m) := form_run hp 3573694459 28 18 5157748073 3 7247757312 10460353203 m r1219.1 r1219.2 (by norm_num) (by norm_num)
  have up2 : P (32163250130 + 65229815808*m) ↔ P (5157748082 + 10460353203*m) := form_run hp 32163250130 28 16 5157748082 5 65229815808 10460353203 m r1220.1 r1220.2 (by norm_num) (by norm_num)
  have t2 : P (5157748073 + 10460353203*m) ↔ P (5157748082 + 10460353203*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (154557923275 + 313456656384*m) ↔ P (1391021309474 + 2821109907456*m) := by
    rw [← nine 154557923275 313456656384 1391021309474 2821109907456 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 154557923275 313456656384 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 154557923275 313456656384 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (154557923275 + 313456656384*m) ↔ P (5157748082 + 10460353203*m) := form_run hp 154557923275 16 7 5157748082 14 313456656384 10460353203 m r1221.1 r1221.2 (by norm_num) (by norm_num)
  have up3 : P (1391021309474 + 2821109907456*m) ↔ P (46419732725 + 94143178827*m) := form_run hp 1391021309474 16 7 46419732725 16 2821109907456 94143178827 m r1222.1 r1222.2 (by norm_num) (by norm_num)
  have t3 : P (5157748082 + 10460353203*m) ↔ P (46419732725 + 94143178827*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (34346205172 + 69657034752*m) ↔ P (309115846547 + 626913312768*m) := by
    rw [← nine 34346205172 69657034752 309115846547 626913312768 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 34346205172 69657034752 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 34346205172 69657034752 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (34346205172 + 69657034752*m) ↔ P (46419732740 + 94143178827*m) := form_run hp 34346205172 17 11 46419732740 12 69657034752 94143178827 m r1223.1 r1223.2 (by norm_num) (by norm_num)
  have up4 : P (309115846547 + 626913312768*m) ↔ P (46419732725 + 94143178827*m) := form_run hp 309115846547 17 9 46419732725 14 626913312768 94143178827 m r1224.1 r1224.2 (by norm_num) (by norm_num)
  have t4 : P (46419732725 + 94143178827*m) ↔ P (46419732740 + 94143178827*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (304955260939 + 618475290624*m) ↔ P (2744597348450 + 5566277615616*m) := by
    rw [← nine 304955260939 618475290624 2744597348450 5566277615616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 304955260939 618475290624 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 304955260939 618475290624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (304955260939 + 618475290624*m) ↔ P (46419732740 + 94143178827*m) := form_run hp 304955260939 36 21 46419732740 2 618475290624 94143178827 m r1225.1 r1225.2 (by norm_num) (by norm_num)
  have up5 : P (2744597348450 + 5566277615616*m) ↔ P (5157748079 + 10460353203*m) := form_run hp 2744597348450 36 17 5157748079 4 5566277615616 10460353203 m r1226.1 r1226.2 (by norm_num) (by norm_num)
  have t5 : P (46419732740 + 94143178827*m) ↔ P (5157748079 + 10460353203*m) := lo5.symm.trans (q5.trans up5)
  rw [nine 304955260948 618475290624 2744597348531 5566277615616 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (s9.symm))))))
end c147456_72707

/-! ### Class n = 146435 mod 147456  (B = 614192906260 + 618475290624 m), 3 helpers -/
namespace c147456_146435
theorem r1227 : shortcutStep^[36] 614192906260 = 1583284 ∧ oddc 36 614192906260 = 11 := by decide
theorem r1228 : shortcutStep^[36] 5527736156339 = 3462641560 ∧ oddc 36 5527736156339 = 16 := by decide
theorem r1229 : shortcutStep^[23] 18218856916 = 1583284 ∧ oddc 23 18218856916 = 6 := by decide
theorem r1230 : shortcutStep^[23] 163969712243 = 384737951 ∧ oddc 23 163969712243 = 9 := by decide
theorem r1231 : shortcutStep^[26] 48583618516 = 31163774051 ∧ oddc 26 48583618516 = 16 := by decide
theorem r1232 : shortcutStep^[26] 437252566643 = 384737951 ∧ oddc 26 437252566643 = 10 := by decide
theorem r1233 : shortcutStep^[36] 614192906251 = 31163774051 ∧ oddc 36 614192906251 = 20 := by decide
theorem r1234 : shortcutStep^[36] 5527736156258 = 3462641560 ∧ oddc 36 5527736156258 = 16 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (614192906260 + 618475290624*m)) :
    P (614192906260 + 618475290624*m) ↔ P (9*(614192906260 + 618475290624*m) - 1) := by
  have hB : Bottom (614192906260 + 618475290624*m) := Or.inl ((mod_fact 614192906260 618475290624 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (614192906260 + 618475290624*m) ↔ P (1583284 + 1594323*m) := form_run hp 614192906260 36 11 1583284 2 618475290624 1594323 m r1227.1 r1227.2 (by norm_num) (by norm_num)
  have s9 : P (5527736156339 + 5566277615616*m) ↔ P (3462641560 + 3486784401*m) := form_run hp 5527736156339 36 16 3462641560 4 5566277615616 3486784401 m r1228.1 r1228.2 (by norm_num) (by norm_num)
  have q1 : P (18218856916 + 18345885696*m) ↔ P (163969712243 + 165112971264*m) := by
    rw [← nine 18218856916 18345885696 163969712243 165112971264 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 18218856916 18345885696 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 18218856916 18345885696 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (18218856916 + 18345885696*m) ↔ P (1583284 + 1594323*m) := form_run hp 18218856916 23 6 1583284 7 18345885696 1594323 m r1229.1 r1229.2 (by norm_num) (by norm_num)
  have up1 : P (163969712243 + 165112971264*m) ↔ P (384737951 + 387420489*m) := form_run hp 163969712243 23 9 384737951 9 165112971264 387420489 m r1230.1 r1230.2 (by norm_num) (by norm_num)
  have t1 : P (1583284 + 1594323*m) ↔ P (384737951 + 387420489*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (48583618516 + 48922361856*m) ↔ P (437252566643 + 440301256704*m) := by
    rw [← nine 48583618516 48922361856 437252566643 440301256704 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 48583618516 48922361856 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 48583618516 48922361856 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (48583618516 + 48922361856*m) ↔ P (31163774051 + 31381059609*m) := form_run hp 48583618516 26 16 31163774051 6 48922361856 31381059609 m r1231.1 r1231.2 (by norm_num) (by norm_num)
  have up2 : P (437252566643 + 440301256704*m) ↔ P (384737951 + 387420489*m) := form_run hp 437252566643 26 10 384737951 8 440301256704 387420489 m r1232.1 r1232.2 (by norm_num) (by norm_num)
  have t2 : P (384737951 + 387420489*m) ↔ P (31163774051 + 31381059609*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (614192906251 + 618475290624*m) ↔ P (5527736156258 + 5566277615616*m) := by
    rw [← nine 614192906251 618475290624 5527736156258 5566277615616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 614192906251 618475290624 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 614192906251 618475290624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (614192906251 + 618475290624*m) ↔ P (31163774051 + 31381059609*m) := form_run hp 614192906251 36 20 31163774051 2 618475290624 31381059609 m r1233.1 r1233.2 (by norm_num) (by norm_num)
  have up3 : P (5527736156258 + 5566277615616*m) ↔ P (3462641560 + 3486784401*m) := form_run hp 5527736156258 36 16 3462641560 4 5566277615616 3486784401 m r1234.1 r1234.2 (by norm_num) (by norm_num)
  have t3 : P (31163774051 + 31381059609*m) ↔ P (3462641560 + 3486784401*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 614192906260 618475290624 5527736156339 5566277615616 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c147456_146435

/-! ### Class n = 125699 mod 589824  (B = 527219818516 + 2473901162496 m), 1 helpers -/
namespace c589824_125699
theorem r1235 : shortcutStep^[38] 527219818516 = 27521414 ∧ oddc 38 527219818516 = 15 := by decide
theorem r1236 : shortcutStep^[38] 4744978366643 = 743078126 ∧ oddc 38 4744978366643 = 16 := by decide
theorem r1237 : shortcutStep^[23] 105563025748 = 27521414 ∧ oddc 23 105563025748 = 7 := by decide
theorem r1238 : shortcutStep^[23] 950067231731 = 743078126 ∧ oddc 23 950067231731 = 8 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (527219818516 + 2473901162496*m)) :
    P (527219818516 + 2473901162496*m) ↔ P (9*(527219818516 + 2473901162496*m) - 1) := by
  have hB : Bottom (527219818516 + 2473901162496*m) := Or.inl ((mod_fact 527219818516 2473901162496 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (527219818516 + 2473901162496*m) ↔ P (27521414 + 129140163*m) := form_run hp 527219818516 38 15 27521414 2 2473901162496 129140163 m r1235.1 r1235.2 (by norm_num) (by norm_num)
  have s9 : P (4744978366643 + 22265110462464*m) ↔ P (743078126 + 3486784401*m) := form_run hp 4744978366643 38 16 743078126 4 22265110462464 3486784401 m r1236.1 r1236.2 (by norm_num) (by norm_num)
  have q1 : P (105563025748 + 495338913792*m) ↔ P (950067231731 + 4458050224128*m) := by
    rw [← nine 105563025748 495338913792 950067231731 4458050224128 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 105563025748 495338913792 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 105563025748 495338913792 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (105563025748 + 495338913792*m) ↔ P (27521414 + 129140163*m) := form_run hp 105563025748 23 7 27521414 10 495338913792 129140163 m r1237.1 r1237.2 (by norm_num) (by norm_num)
  have up1 : P (950067231731 + 4458050224128*m) ↔ P (743078126 + 3486784401*m) := form_run hp 950067231731 23 8 743078126 12 4458050224128 3486784401 m r1238.1 r1238.2 (by norm_num) (by norm_num)
  have t1 : P (27521414 + 129140163*m) ↔ P (743078126 + 3486784401*m) := lo1.symm.trans (q1.trans up1)
  rw [nine 527219818516 2473901162496 4744978366643 22265110462464 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (s9.symm))
end c589824_125699

/-! ### Class n = 273155 mod 589824  (B = 1145695109140 + 2473901162496 m), 5 helpers -/
namespace c589824_273155
theorem r1239 : shortcutStep^[38] 1145695109140 = 19935485 ∧ oddc 38 1145695109140 = 14 := by decide
theorem r1240 : shortcutStep^[38] 10311255982259 = 4844322679 ∧ oddc 38 10311255982259 = 17 := by decide
theorem r1241 : shortcutStep^[23] 229397754196 = 19935485 ∧ oddc 23 229397754196 = 6 := by decide
theorem r1242 : shortcutStep^[23] 2064579787763 = 1614774226 ∧ oddc 23 2064579787763 = 8 := by decide
theorem r1243 : shortcutStep^[25] 305863672276 = 538258076 ∧ oddc 25 305863672276 = 10 := by decide
theorem r1244 : shortcutStep^[25] 2752773050483 = 1614774226 ∧ oddc 25 2752773050483 = 9 := by decide
theorem r1245 : shortcutStep^[15] 653245948756 = 538258076 ∧ oddc 15 653245948756 = 3 := by decide
theorem r1246 : shortcutStep^[15] 5879213538803 = 130796712335 ∧ oddc 15 5879213538803 = 6 := by decide
theorem r1247 : shortcutStep^[19] 43012078930 = 130796712344 ∧ oddc 19 43012078930 = 13 := by decide
theorem r1248 : shortcutStep^[19] 387108710369 = 130796712335 ∧ oddc 19 387108710369 = 11 := by decide
theorem r1249 : shortcutStep^[30] 1087515279604 = 130796712344 ∧ oddc 30 1087515279604 = 17 := by decide
theorem r1250 : shortcutStep^[30] 9787637516435 = 4844322679 ∧ oddc 30 9787637516435 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (1145695109140 + 2473901162496*m)) :
    P (1145695109140 + 2473901162496*m) ↔ P (9*(1145695109140 + 2473901162496*m) - 1) := by
  have hB : Bottom (1145695109140 + 2473901162496*m) := Or.inl ((mod_fact 1145695109140 2473901162496 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (1145695109140 + 2473901162496*m) ↔ P (19935485 + 43046721*m) := form_run hp 1145695109140 38 14 19935485 2 2473901162496 43046721 m r1239.1 r1239.2 (by norm_num) (by norm_num)
  have s9 : P (10311255982259 + 22265110462464*m) ↔ P (4844322679 + 10460353203*m) := form_run hp 10311255982259 38 17 4844322679 4 22265110462464 10460353203 m r1240.1 r1240.2 (by norm_num) (by norm_num)
  have q1 : P (229397754196 + 495338913792*m) ↔ P (2064579787763 + 4458050224128*m) := by
    rw [← nine 229397754196 495338913792 2064579787763 4458050224128 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 229397754196 495338913792 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 229397754196 495338913792 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (229397754196 + 495338913792*m) ↔ P (19935485 + 43046721*m) := form_run hp 229397754196 23 6 19935485 10 495338913792 43046721 m r1241.1 r1241.2 (by norm_num) (by norm_num)
  have up1 : P (2064579787763 + 4458050224128*m) ↔ P (1614774226 + 3486784401*m) := form_run hp 2064579787763 23 8 1614774226 12 4458050224128 3486784401 m r1242.1 r1242.2 (by norm_num) (by norm_num)
  have t1 : P (19935485 + 43046721*m) ↔ P (1614774226 + 3486784401*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (305863672276 + 660451885056*m) ↔ P (2752773050483 + 5944066965504*m) := by
    rw [← nine 305863672276 660451885056 2752773050483 5944066965504 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 305863672276 660451885056 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 305863672276 660451885056 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (305863672276 + 660451885056*m) ↔ P (538258076 + 1162261467*m) := form_run hp 305863672276 25 10 538258076 9 660451885056 1162261467 m r1243.1 r1243.2 (by norm_num) (by norm_num)
  have up2 : P (2752773050483 + 5944066965504*m) ↔ P (1614774226 + 3486784401*m) := form_run hp 2752773050483 25 9 1614774226 11 5944066965504 3486784401 m r1244.1 r1244.2 (by norm_num) (by norm_num)
  have t2 : P (1614774226 + 3486784401*m) ↔ P (538258076 + 1162261467*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (653245948756 + 1410554953728*m) ↔ P (5879213538803 + 12694994583552*m) := by
    rw [← nine 653245948756 1410554953728 5879213538803 12694994583552 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 653245948756 1410554953728 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 653245948756 1410554953728 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (653245948756 + 1410554953728*m) ↔ P (538258076 + 1162261467*m) := form_run hp 653245948756 15 3 538258076 16 1410554953728 1162261467 m r1245.1 r1245.2 (by norm_num) (by norm_num)
  have up3 : P (5879213538803 + 12694994583552*m) ↔ P (130796712335 + 282429536481*m) := form_run hp 5879213538803 15 6 130796712335 18 12694994583552 282429536481 m r1246.1 r1246.2 (by norm_num) (by norm_num)
  have t3 : P (538258076 + 1162261467*m) ↔ P (130796712335 + 282429536481*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (43012078930 + 92876046336*m) ↔ P (387108710369 + 835884417024*m) := by
    rw [← nine 43012078930 92876046336 387108710369 835884417024 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 43012078930 92876046336 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 43012078930 92876046336 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (43012078930 + 92876046336*m) ↔ P (130796712344 + 282429536481*m) := form_run hp 43012078930 19 13 130796712344 11 92876046336 282429536481 m r1247.1 r1247.2 (by norm_num) (by norm_num)
  have up4 : P (387108710369 + 835884417024*m) ↔ P (130796712335 + 282429536481*m) := form_run hp 387108710369 19 11 130796712335 13 835884417024 282429536481 m r1248.1 r1248.2 (by norm_num) (by norm_num)
  have t4 : P (130796712335 + 282429536481*m) ↔ P (130796712344 + 282429536481*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (1087515279604 + 2348273369088*m) ↔ P (9787637516435 + 21134460321792*m) := by
    rw [← nine 1087515279604 2348273369088 9787637516435 21134460321792 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1087515279604 2348273369088 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1087515279604 2348273369088 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (1087515279604 + 2348273369088*m) ↔ P (130796712344 + 282429536481*m) := form_run hp 1087515279604 30 17 130796712344 7 2348273369088 282429536481 m r1249.1 r1249.2 (by norm_num) (by norm_num)
  have up5 : P (9787637516435 + 21134460321792*m) ↔ P (4844322679 + 10460353203*m) := form_run hp 9787637516435 30 12 4844322679 9 21134460321792 10460353203 m r1250.1 r1250.2 (by norm_num) (by norm_num)
  have t5 : P (130796712344 + 282429536481*m) ↔ P (4844322679 + 10460353203*m) := lo5.symm.trans (q5.trans up5)
  rw [nine 1145695109140 2473901162496 10311255982259 22265110462464 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (s9.symm))))))
end c589824_273155

/-! ### Class n = 420611 mod 589824  (B = 1764170399764 + 2473901162496 m), 1 helpers -/
namespace c589824_420611
theorem r1251 : shortcutStep^[38] 1764170399764 = 30697165 ∧ oddc 38 1764170399764 = 14 := by decide
theorem r1252 : shortcutStep^[38] 15877533597875 = 7459410980 ∧ oddc 38 15877533597875 = 17 := by decide
theorem r1253 : shortcutStep^[36] 1323127799947 = 7459410980 ∧ oddc 36 1323127799947 = 18 := by decide
theorem r1254 : shortcutStep^[36] 11908150199522 = 30697165 ∧ oddc 36 11908150199522 = 11 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (1764170399764 + 2473901162496*m)) :
    P (1764170399764 + 2473901162496*m) ↔ P (9*(1764170399764 + 2473901162496*m) - 1) := by
  have hB : Bottom (1764170399764 + 2473901162496*m) := Or.inl ((mod_fact 1764170399764 2473901162496 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (1764170399764 + 2473901162496*m) ↔ P (30697165 + 43046721*m) := form_run hp 1764170399764 38 14 30697165 2 2473901162496 43046721 m r1251.1 r1251.2 (by norm_num) (by norm_num)
  have s9 : P (15877533597875 + 22265110462464*m) ↔ P (7459410980 + 10460353203*m) := form_run hp 15877533597875 38 17 7459410980 4 22265110462464 10460353203 m r1252.1 r1252.2 (by norm_num) (by norm_num)
  have q1 : P (1323127799947 + 1855425871872*m) ↔ P (11908150199522 + 16698832846848*m) := by
    rw [← nine 1323127799947 1855425871872 11908150199522 16698832846848 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1323127799947 1855425871872 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1323127799947 1855425871872 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (1323127799947 + 1855425871872*m) ↔ P (7459410980 + 10460353203*m) := form_run hp 1323127799947 36 18 7459410980 3 1855425871872 10460353203 m r1253.1 r1253.2 (by norm_num) (by norm_num)
  have up1 : P (11908150199522 + 16698832846848*m) ↔ P (30697165 + 43046721*m) := form_run hp 11908150199522 36 11 30697165 5 16698832846848 43046721 m r1254.1 r1254.2 (by norm_num) (by norm_num)
  have t1 : P (30697165 + 43046721*m) ↔ P (7459410980 + 10460353203*m) := up1.symm.trans (q1.symm.trans lo1)
  rw [nine 1764170399764 2473901162496 15877533597875 22265110462464 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (s9.symm))
end c589824_420611

/-! ### Class n = 568067 mod 589824  (B = 2382645690388 + 2473901162496 m), 5 helpers -/
namespace c589824_568067
theorem r1255 : shortcutStep^[38] 2382645690388 = 13819615 ∧ oddc 38 2382645690388 = 13 := by decide
theorem r1256 : shortcutStep^[38] 21443811213491 = 30223497842 ∧ oddc 38 21443811213491 = 18 := by decide
theorem r1257 : shortcutStep^[23] 477067211092 = 13819615 ∧ oddc 23 477067211092 = 5 := by decide
theorem r1258 : shortcutStep^[23] 4293604899827 = 10074499280 ∧ oddc 23 4293604899827 = 9 := by decide
theorem r1259 : shortcutStep^[25] 636089614804 = 373129603 ∧ oddc 25 636089614804 = 9 := by decide
theorem r1260 : shortcutStep^[25] 5724806533235 = 10074499280 ∧ oddc 25 5724806533235 = 10 := by decide
theorem r1261 : shortcutStep^[15] 1358523425620 = 373129603 ∧ oddc 15 1358523425620 = 2 := by decide
theorem r1262 : shortcutStep^[15] 12226710830579 = 816034441727 ∧ oddc 15 12226710830579 = 7 := by decide
theorem r1263 : shortcutStep^[22] 715600816786 = 272011480580 ∧ oddc 22 715600816786 = 13 := by decide
theorem r1264 : shortcutStep^[22] 6440407351073 = 816034441727 ∧ oddc 22 6440407351073 = 12 := by decide
theorem r1265 : shortcutStep^[25] 1908268844779 = 30223497842 ∧ oddc 25 1908268844779 = 12 := by decide
theorem r1266 : shortcutStep^[25] 17174419603010 = 272011480580 ∧ oddc 25 17174419603010 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (2382645690388 + 2473901162496*m)) :
    P (2382645690388 + 2473901162496*m) ↔ P (9*(2382645690388 + 2473901162496*m) - 1) := by
  have hB : Bottom (2382645690388 + 2473901162496*m) := Or.inl ((mod_fact 2382645690388 2473901162496 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (2382645690388 + 2473901162496*m) ↔ P (13819615 + 14348907*m) := form_run hp 2382645690388 38 13 13819615 2 2473901162496 14348907 m r1255.1 r1255.2 (by norm_num) (by norm_num)
  have s9 : P (21443811213491 + 22265110462464*m) ↔ P (30223497842 + 31381059609*m) := form_run hp 21443811213491 38 18 30223497842 4 22265110462464 31381059609 m r1256.1 r1256.2 (by norm_num) (by norm_num)
  have q1 : P (477067211092 + 495338913792*m) ↔ P (4293604899827 + 4458050224128*m) := by
    rw [← nine 477067211092 495338913792 4293604899827 4458050224128 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 477067211092 495338913792 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 477067211092 495338913792 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (477067211092 + 495338913792*m) ↔ P (13819615 + 14348907*m) := form_run hp 477067211092 23 5 13819615 10 495338913792 14348907 m r1257.1 r1257.2 (by norm_num) (by norm_num)
  have up1 : P (4293604899827 + 4458050224128*m) ↔ P (10074499280 + 10460353203*m) := form_run hp 4293604899827 23 9 10074499280 12 4458050224128 10460353203 m r1258.1 r1258.2 (by norm_num) (by norm_num)
  have t1 : P (13819615 + 14348907*m) ↔ P (10074499280 + 10460353203*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (636089614804 + 660451885056*m) ↔ P (5724806533235 + 5944066965504*m) := by
    rw [← nine 636089614804 660451885056 5724806533235 5944066965504 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 636089614804 660451885056 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 636089614804 660451885056 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (636089614804 + 660451885056*m) ↔ P (373129603 + 387420489*m) := form_run hp 636089614804 25 9 373129603 9 660451885056 387420489 m r1259.1 r1259.2 (by norm_num) (by norm_num)
  have up2 : P (5724806533235 + 5944066965504*m) ↔ P (10074499280 + 10460353203*m) := form_run hp 5724806533235 25 10 10074499280 11 5944066965504 10460353203 m r1260.1 r1260.2 (by norm_num) (by norm_num)
  have t2 : P (10074499280 + 10460353203*m) ↔ P (373129603 + 387420489*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (1358523425620 + 1410554953728*m) ↔ P (12226710830579 + 12694994583552*m) := by
    rw [← nine 1358523425620 1410554953728 12226710830579 12694994583552 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1358523425620 1410554953728 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1358523425620 1410554953728 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (1358523425620 + 1410554953728*m) ↔ P (373129603 + 387420489*m) := form_run hp 1358523425620 15 2 373129603 16 1410554953728 387420489 m r1261.1 r1261.2 (by norm_num) (by norm_num)
  have up3 : P (12226710830579 + 12694994583552*m) ↔ P (816034441727 + 847288609443*m) := form_run hp 12226710830579 15 7 816034441727 18 12694994583552 847288609443 m r1262.1 r1262.2 (by norm_num) (by norm_num)
  have t3 : P (373129603 + 387420489*m) ↔ P (816034441727 + 847288609443*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (715600816786 + 743008370688*m) ↔ P (6440407351073 + 6687075336192*m) := by
    rw [← nine 715600816786 743008370688 6440407351073 6687075336192 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 715600816786 743008370688 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 715600816786 743008370688 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (715600816786 + 743008370688*m) ↔ P (272011480580 + 282429536481*m) := form_run hp 715600816786 22 13 272011480580 11 743008370688 282429536481 m r1263.1 r1263.2 (by norm_num) (by norm_num)
  have up4 : P (6440407351073 + 6687075336192*m) ↔ P (816034441727 + 847288609443*m) := form_run hp 6440407351073 22 12 816034441727 13 6687075336192 847288609443 m r1264.1 r1264.2 (by norm_num) (by norm_num)
  have t4 : P (816034441727 + 847288609443*m) ↔ P (272011480580 + 282429536481*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (1908268844779 + 1981355655168*m) ↔ P (17174419603010 + 17832200896512*m) := by
    rw [← nine 1908268844779 1981355655168 17174419603010 17832200896512 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1908268844779 1981355655168 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1908268844779 1981355655168 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (1908268844779 + 1981355655168*m) ↔ P (30223497842 + 31381059609*m) := form_run hp 1908268844779 25 12 30223497842 10 1981355655168 31381059609 m r1265.1 r1265.2 (by norm_num) (by norm_num)
  have up5 : P (17174419603010 + 17832200896512*m) ↔ P (272011480580 + 282429536481*m) := form_run hp 17174419603010 25 12 272011480580 12 17832200896512 282429536481 m r1266.1 r1266.2 (by norm_num) (by norm_num)
  have t5 : P (272011480580 + 282429536481*m) ↔ P (30223497842 + 31381059609*m) := up5.symm.trans (q5.symm.trans lo5)
  rw [nine 2382645690388 2473901162496 21443811213491 22265110462464 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (s9.symm))))))
end c589824_568067

end CollatzConjecture.ThreeRow224Height20p13
