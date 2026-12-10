import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 224 at the original Three wallet, exact height 20: class theorems, part 10 of 14

Generated chain certificates consumed by `ThreeRow224Height20.q224_height20`; see that file. -/

namespace CollatzConjecture.ThreeRow224Height20p10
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

/-! ### Class n = 5891 mod 18432  (B = 24708644884 + 77309411328 m), 6 helpers -/
namespace c18432_5891
theorem r921 : shortcutStep^[33] 24708644884 = 1528672 ∧ oddc 33 24708644884 = 12 := by decide
theorem r922 : shortcutStep^[33] 222377803955 = 1114401422 ∧ oddc 33 222377803955 = 16 := by decide
theorem r923 : shortcutStep^[18] 4947308884 = 1528672 ∧ oddc 18 4947308884 = 4 := by decide
theorem r924 : shortcutStep^[18] 44525779955 = 371467136 ∧ oddc 18 44525779955 = 7 := by decide
theorem r925 : shortcutStep^[31] 18531483499 = 41274127 ∧ oddc 31 18531483499 = 14 := by decide
theorem r926 : shortcutStep^[31] 166783351490 = 371467136 ∧ oddc 31 166783351490 = 14 := by decide
theorem r927 : shortcutStep^[28] 20847919339 = 3343204288 ∧ oddc 28 20847919339 = 16 := by decide
theorem r928 : shortcutStep^[28] 187631274050 = 41274127 ∧ oddc 28 187631274050 = 10 := by decide
theorem r929 : shortcutStep^[12] 18784313803 = 3343204289 ∧ oddc 12 18784313803 = 6 := by decide
theorem r930 : shortcutStep^[12] 169058824226 = 3343204288 ∧ oddc 12 169058824226 = 4 := by decide
theorem r931 : shortcutStep^[25] 7817969755 = 3343204289 ∧ oddc 25 7817969755 = 15 := by decide
theorem r932 : shortcutStep^[25] 70361727794 = 371467144 ∧ oddc 25 70361727794 = 11 := by decide
theorem r933 : shortcutStep^[33] 24708644875 = 371467144 ∧ oddc 33 24708644875 = 17 := by decide
theorem r934 : shortcutStep^[33] 222377803874 = 1114401422 ∧ oddc 33 222377803874 = 16 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (24708644884 + 77309411328*m)) :
    P (24708644884 + 77309411328*m) ↔ P (9*(24708644884 + 77309411328*m) - 1) := by
  have hB : Bottom (24708644884 + 77309411328*m) := Or.inl ((mod_fact 24708644884 77309411328 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (24708644884 + 77309411328*m) ↔ P (1528672 + 4782969*m) := form_run hp 24708644884 33 12 1528672 2 77309411328 4782969 m r921.1 r921.2 (by norm_num) (by norm_num)
  have s9 : P (222377803955 + 695784701952*m) ↔ P (1114401422 + 3486784401*m) := form_run hp 222377803955 33 16 1114401422 4 695784701952 3486784401 m r922.1 r922.2 (by norm_num) (by norm_num)
  have q1 : P (4947308884 + 15479341056*m) ↔ P (44525779955 + 139314069504*m) := by
    rw [← nine 4947308884 15479341056 44525779955 139314069504 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 4947308884 15479341056 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 4947308884 15479341056 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (4947308884 + 15479341056*m) ↔ P (1528672 + 4782969*m) := form_run hp 4947308884 18 4 1528672 10 15479341056 4782969 m r923.1 r923.2 (by norm_num) (by norm_num)
  have up1 : P (44525779955 + 139314069504*m) ↔ P (371467136 + 1162261467*m) := form_run hp 44525779955 18 7 371467136 12 139314069504 1162261467 m r924.1 r924.2 (by norm_num) (by norm_num)
  have t1 : P (1528672 + 4782969*m) ↔ P (371467136 + 1162261467*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (18531483499 + 57982058496*m) ↔ P (166783351490 + 521838526464*m) := by
    rw [← nine 18531483499 57982058496 166783351490 521838526464 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 18531483499 57982058496 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 18531483499 57982058496 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (18531483499 + 57982058496*m) ↔ P (41274127 + 129140163*m) := form_run hp 18531483499 31 14 41274127 3 57982058496 129140163 m r925.1 r925.2 (by norm_num) (by norm_num)
  have up2 : P (166783351490 + 521838526464*m) ↔ P (371467136 + 1162261467*m) := form_run hp 166783351490 31 14 371467136 5 521838526464 1162261467 m r926.1 r926.2 (by norm_num) (by norm_num)
  have t2 : P (371467136 + 1162261467*m) ↔ P (41274127 + 129140163*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (20847919339 + 65229815808*m) ↔ P (187631274050 + 587068342272*m) := by
    rw [← nine 20847919339 65229815808 187631274050 587068342272 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 20847919339 65229815808 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 20847919339 65229815808 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (20847919339 + 65229815808*m) ↔ P (3343204288 + 10460353203*m) := form_run hp 20847919339 28 16 3343204288 5 65229815808 10460353203 m r927.1 r927.2 (by norm_num) (by norm_num)
  have up3 : P (187631274050 + 587068342272*m) ↔ P (41274127 + 129140163*m) := form_run hp 187631274050 28 10 41274127 7 587068342272 129140163 m r928.1 r928.2 (by norm_num) (by norm_num)
  have t3 : P (41274127 + 129140163*m) ↔ P (3343204288 + 10460353203*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (18784313803 + 58773123072*m) ↔ P (169058824226 + 528958107648*m) := by
    rw [← nine 18784313803 58773123072 169058824226 528958107648 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 18784313803 58773123072 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 18784313803 58773123072 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (18784313803 + 58773123072*m) ↔ P (3343204289 + 10460353203*m) := form_run hp 18784313803 12 6 3343204289 15 58773123072 10460353203 m r929.1 r929.2 (by norm_num) (by norm_num)
  have up4 : P (169058824226 + 528958107648*m) ↔ P (3343204288 + 10460353203*m) := form_run hp 169058824226 12 4 3343204288 17 528958107648 10460353203 m r930.1 r930.2 (by norm_num) (by norm_num)
  have t4 : P (3343204288 + 10460353203*m) ↔ P (3343204289 + 10460353203*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (7817969755 + 24461180928*m) ↔ P (70361727794 + 220150628352*m) := by
    rw [← nine 7817969755 24461180928 70361727794 220150628352 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 7817969755 24461180928 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 7817969755 24461180928 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (7817969755 + 24461180928*m) ↔ P (3343204289 + 10460353203*m) := form_run hp 7817969755 25 15 3343204289 6 24461180928 10460353203 m r931.1 r931.2 (by norm_num) (by norm_num)
  have up5 : P (70361727794 + 220150628352*m) ↔ P (371467144 + 1162261467*m) := form_run hp 70361727794 25 11 371467144 8 220150628352 1162261467 m r932.1 r932.2 (by norm_num) (by norm_num)
  have t5 : P (3343204289 + 10460353203*m) ↔ P (371467144 + 1162261467*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (24708644875 + 77309411328*m) ↔ P (222377803874 + 695784701952*m) := by
    rw [← nine 24708644875 77309411328 222377803874 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 24708644875 77309411328 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 24708644875 77309411328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (24708644875 + 77309411328*m) ↔ P (371467144 + 1162261467*m) := form_run hp 24708644875 33 17 371467144 2 77309411328 1162261467 m r933.1 r933.2 (by norm_num) (by norm_num)
  have up6 : P (222377803874 + 695784701952*m) ↔ P (1114401422 + 3486784401*m) := form_run hp 222377803874 33 16 1114401422 4 695784701952 3486784401 m r934.1 r934.2 (by norm_num) (by norm_num)
  have t6 : P (371467144 + 1162261467*m) ↔ P (1114401422 + 3486784401*m) := lo6.symm.trans (q6.trans up6)
  rw [nine 24708644884 77309411328 222377803955 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (s9.symm)))))))
end c18432_5891

/-! ### Class n = 6179 mod 18432  (B = 25916604436 + 77309411328 m), 4 helpers -/
namespace c18432_6179
theorem r935 : shortcutStep^[33] 25916604436 = 14430649 ∧ oddc 33 25916604436 = 14 := by decide
theorem r936 : shortcutStep^[33] 233249439923 = 1168882427 ∧ oddc 33 233249439923 = 16 := by decide
theorem r937 : shortcutStep^[27] 404946955 = 1603406 ∧ oddc 27 404946955 = 12 := by decide
theorem r938 : shortcutStep^[27] 3644522594 = 14430649 ∧ oddc 27 3644522594 = 12 := by decide
theorem r939 : shortcutStep^[29] 1619787826 = 1603406 ∧ oddc 29 1619787826 = 12 := by decide
theorem r940 : shortcutStep^[29] 14578090433 = 43291943 ∧ oddc 29 14578090433 = 13 := by decide
theorem r941 : shortcutStep^[26] 5466783835 = 43291943 ∧ oddc 26 5466783835 = 12 := by decide
theorem r942 : shortcutStep^[26] 49201054514 = 129875827 ∧ oddc 26 49201054514 = 11 := by decide
theorem r943 : shortcutStep^[33] 25916604427 = 129875827 ∧ oddc 33 25916604427 = 16 := by decide
theorem r944 : shortcutStep^[33] 233249439842 = 1168882427 ∧ oddc 33 233249439842 = 16 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (25916604436 + 77309411328*m)) :
    P (25916604436 + 77309411328*m) ↔ P (9*(25916604436 + 77309411328*m) - 1) := by
  have hB : Bottom (25916604436 + 77309411328*m) := Or.inl ((mod_fact 25916604436 77309411328 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (25916604436 + 77309411328*m) ↔ P (14430649 + 43046721*m) := form_run hp 25916604436 33 14 14430649 2 77309411328 43046721 m r935.1 r935.2 (by norm_num) (by norm_num)
  have s9 : P (233249439923 + 695784701952*m) ↔ P (1168882427 + 3486784401*m) := form_run hp 233249439923 33 16 1168882427 4 695784701952 3486784401 m r936.1 r936.2 (by norm_num) (by norm_num)
  have q1 : P (404946955 + 1207959552*m) ↔ P (3644522594 + 10871635968*m) := by
    rw [← nine 404946955 1207959552 3644522594 10871635968 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 404946955 1207959552 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 404946955 1207959552 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (404946955 + 1207959552*m) ↔ P (1603406 + 4782969*m) := form_run hp 404946955 27 12 1603406 2 1207959552 4782969 m r937.1 r937.2 (by norm_num) (by norm_num)
  have up1 : P (3644522594 + 10871635968*m) ↔ P (14430649 + 43046721*m) := form_run hp 3644522594 27 12 14430649 4 10871635968 43046721 m r938.1 r938.2 (by norm_num) (by norm_num)
  have t1 : P (14430649 + 43046721*m) ↔ P (1603406 + 4782969*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (1619787826 + 4831838208*m) ↔ P (14578090433 + 43486543872*m) := by
    rw [← nine 1619787826 4831838208 14578090433 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 1619787826 4831838208 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1619787826 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (1619787826 + 4831838208*m) ↔ P (1603406 + 4782969*m) := form_run hp 1619787826 29 12 1603406 2 4831838208 4782969 m r939.1 r939.2 (by norm_num) (by norm_num)
  have up2 : P (14578090433 + 43486543872*m) ↔ P (43291943 + 129140163*m) := form_run hp 14578090433 29 13 43291943 4 43486543872 129140163 m r940.1 r940.2 (by norm_num) (by norm_num)
  have t2 : P (1603406 + 4782969*m) ↔ P (43291943 + 129140163*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (5466783835 + 16307453952*m) ↔ P (49201054514 + 146767085568*m) := by
    rw [← nine 5466783835 16307453952 49201054514 146767085568 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 5466783835 16307453952 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 5466783835 16307453952 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (5466783835 + 16307453952*m) ↔ P (43291943 + 129140163*m) := form_run hp 5466783835 26 12 43291943 5 16307453952 129140163 m r941.1 r941.2 (by norm_num) (by norm_num)
  have up3 : P (49201054514 + 146767085568*m) ↔ P (129875827 + 387420489*m) := form_run hp 49201054514 26 11 129875827 7 146767085568 387420489 m r942.1 r942.2 (by norm_num) (by norm_num)
  have t3 : P (43291943 + 129140163*m) ↔ P (129875827 + 387420489*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (25916604427 + 77309411328*m) ↔ P (233249439842 + 695784701952*m) := by
    rw [← nine 25916604427 77309411328 233249439842 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 25916604427 77309411328 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 25916604427 77309411328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (25916604427 + 77309411328*m) ↔ P (129875827 + 387420489*m) := form_run hp 25916604427 33 16 129875827 2 77309411328 387420489 m r943.1 r943.2 (by norm_num) (by norm_num)
  have up4 : P (233249439842 + 695784701952*m) ↔ P (1168882427 + 3486784401*m) := form_run hp 233249439842 33 16 1168882427 4 695784701952 3486784401 m r944.1 r944.2 (by norm_num) (by norm_num)
  have t4 : P (129875827 + 387420489*m) ↔ P (1168882427 + 3486784401*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 25916604436 77309411328 233249439923 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c18432_6179

/-! ### Class n = 8195 mod 18432  (B = 34372321300 + 77309411328 m), 9 helpers -/
namespace c18432_8195
theorem r945 : shortcutStep^[33] 34372321300 = 708848 ∧ oddc 33 34372321300 = 11 := by decide
theorem r946 : shortcutStep^[33] 309350891699 = 516749824 ∧ oddc 33 309350891699 = 15 := by decide
theorem r947 : shortcutStep^[20] 1019589076 = 708848 ∧ oddc 20 1019589076 = 6 := by decide
theorem r948 : shortcutStep^[20] 9176301683 = 57416645 ∧ oddc 20 9176301683 = 8 := by decide
theorem r949 : shortcutStep^[26] 268533748 = 516749827 ∧ oddc 26 268533748 = 17 := by decide
theorem r950 : shortcutStep^[26] 2416803731 = 57416645 ∧ oddc 26 2416803731 = 13 := by decide
theorem r951 : shortcutStep^[28] 29001646315 = 13952245315 ∧ oddc 28 29001646315 = 17 := by decide
theorem r952 : shortcutStep^[28] 261014816834 = 516749827 ∧ oddc 28 261014816834 = 12 := by decide
theorem r953 : shortcutStep^[12] 26130954187 = 1550249480 ∧ oddc 12 26130954187 = 5 := by decide
theorem r954 : shortcutStep^[12] 235178587682 = 13952245315 ∧ oddc 12 235178587682 = 5 := by decide
theorem r955 : shortcutStep^[17] 10323339922 = 1550249480 ∧ oddc 17 10323339922 = 9 := by decide
theorem r956 : shortcutStep^[17] 92910059297 = 1550249479 ∧ oddc 17 92910059297 = 7 := by decide
theorem r957 : shortcutStep^[32] 17186160754 = 13952245342 ∧ oddc 32 17186160754 = 20 := by decide
theorem r958 : shortcutStep^[32] 154675446785 = 1550249479 ∧ oddc 32 154675446785 = 16 := by decide
theorem r959 : shortcutStep^[25] 32626852084 = 13952245342 ∧ oddc 25 32626852084 = 15 := by decide
theorem r960 : shortcutStep^[25] 293641668755 = 13952245304 ∧ oddc 25 293641668755 = 13 := by decide
theorem r961 : shortcutStep^[25] 10875617362 = 1550249482 ∧ oddc 25 10875617362 = 14 := by decide
theorem r962 : shortcutStep^[25] 97880556257 = 13952245304 ∧ oddc 25 97880556257 = 14 := by decide
theorem r963 : shortcutStep^[33] 34372321291 = 1550249482 ∧ oddc 33 34372321291 = 18 := by decide
theorem r964 : shortcutStep^[33] 309350891618 = 516749824 ∧ oddc 33 309350891618 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (34372321300 + 77309411328*m)) :
    P (34372321300 + 77309411328*m) ↔ P (9*(34372321300 + 77309411328*m) - 1) := by
  have hB : Bottom (34372321300 + 77309411328*m) := Or.inl ((mod_fact 34372321300 77309411328 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (34372321300 + 77309411328*m) ↔ P (708848 + 1594323*m) := form_run hp 34372321300 33 11 708848 2 77309411328 1594323 m r945.1 r945.2 (by norm_num) (by norm_num)
  have s9 : P (309350891699 + 695784701952*m) ↔ P (516749824 + 1162261467*m) := form_run hp 309350891699 33 15 516749824 4 695784701952 1162261467 m r946.1 r946.2 (by norm_num) (by norm_num)
  have q1 : P (1019589076 + 2293235712*m) ↔ P (9176301683 + 20639121408*m) := by
    rw [← nine 1019589076 2293235712 9176301683 20639121408 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1019589076 2293235712 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1019589076 2293235712 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (1019589076 + 2293235712*m) ↔ P (708848 + 1594323*m) := form_run hp 1019589076 20 6 708848 7 2293235712 1594323 m r947.1 r947.2 (by norm_num) (by norm_num)
  have up1 : P (9176301683 + 20639121408*m) ↔ P (57416645 + 129140163*m) := form_run hp 9176301683 20 8 57416645 9 20639121408 129140163 m r948.1 r948.2 (by norm_num) (by norm_num)
  have t1 : P (708848 + 1594323*m) ↔ P (57416645 + 129140163*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (268533748 + 603979776*m) ↔ P (2416803731 + 5435817984*m) := by
    rw [← nine 268533748 603979776 2416803731 5435817984 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 268533748 603979776 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 268533748 603979776 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (268533748 + 603979776*m) ↔ P (516749827 + 1162261467*m) := form_run hp 268533748 26 17 516749827 2 603979776 1162261467 m r949.1 r949.2 (by norm_num) (by norm_num)
  have up2 : P (2416803731 + 5435817984*m) ↔ P (57416645 + 129140163*m) := form_run hp 2416803731 26 13 57416645 4 5435817984 129140163 m r950.1 r950.2 (by norm_num) (by norm_num)
  have t2 : P (57416645 + 129140163*m) ↔ P (516749827 + 1162261467*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (29001646315 + 65229815808*m) ↔ P (261014816834 + 587068342272*m) := by
    rw [← nine 29001646315 65229815808 261014816834 587068342272 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 29001646315 65229815808 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 29001646315 65229815808 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (29001646315 + 65229815808*m) ↔ P (13952245315 + 31381059609*m) := form_run hp 29001646315 28 17 13952245315 5 65229815808 31381059609 m r951.1 r951.2 (by norm_num) (by norm_num)
  have up3 : P (261014816834 + 587068342272*m) ↔ P (516749827 + 1162261467*m) := form_run hp 261014816834 28 12 516749827 7 587068342272 1162261467 m r952.1 r952.2 (by norm_num) (by norm_num)
  have t3 : P (516749827 + 1162261467*m) ↔ P (13952245315 + 31381059609*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (26130954187 + 58773123072*m) ↔ P (235178587682 + 528958107648*m) := by
    rw [← nine 26130954187 58773123072 235178587682 528958107648 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 26130954187 58773123072 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 26130954187 58773123072 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (26130954187 + 58773123072*m) ↔ P (1550249480 + 3486784401*m) := form_run hp 26130954187 12 5 1550249480 15 58773123072 3486784401 m r953.1 r953.2 (by norm_num) (by norm_num)
  have up4 : P (235178587682 + 528958107648*m) ↔ P (13952245315 + 31381059609*m) := form_run hp 235178587682 12 5 13952245315 17 528958107648 31381059609 m r954.1 r954.2 (by norm_num) (by norm_num)
  have t4 : P (13952245315 + 31381059609*m) ↔ P (1550249480 + 3486784401*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (10323339922 + 23219011584*m) ↔ P (92910059297 + 208971104256*m) := by
    rw [← nine 10323339922 23219011584 92910059297 208971104256 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 10323339922 23219011584 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 10323339922 23219011584 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (10323339922 + 23219011584*m) ↔ P (1550249480 + 3486784401*m) := form_run hp 10323339922 17 9 1550249480 11 23219011584 3486784401 m r955.1 r955.2 (by norm_num) (by norm_num)
  have up5 : P (92910059297 + 208971104256*m) ↔ P (1550249479 + 3486784401*m) := form_run hp 92910059297 17 7 1550249479 13 208971104256 3486784401 m r956.1 r956.2 (by norm_num) (by norm_num)
  have t5 : P (1550249480 + 3486784401*m) ↔ P (1550249479 + 3486784401*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (17186160754 + 38654705664*m) ↔ P (154675446785 + 347892350976*m) := by
    rw [← nine 17186160754 38654705664 154675446785 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 17186160754 38654705664 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 17186160754 38654705664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (17186160754 + 38654705664*m) ↔ P (13952245342 + 31381059609*m) := form_run hp 17186160754 32 20 13952245342 2 38654705664 31381059609 m r957.1 r957.2 (by norm_num) (by norm_num)
  have up6 : P (154675446785 + 347892350976*m) ↔ P (1550249479 + 3486784401*m) := form_run hp 154675446785 32 16 1550249479 4 347892350976 3486784401 m r958.1 r958.2 (by norm_num) (by norm_num)
  have t6 : P (1550249479 + 3486784401*m) ↔ P (13952245342 + 31381059609*m) := up6.symm.trans (q6.symm.trans lo6)
  have q7 : P (32626852084 + 73383542784*m) ↔ P (293641668755 + 660451885056*m) := by
    rw [← nine 32626852084 73383542784 293641668755 660451885056 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 32626852084 73383542784 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 32626852084 73383542784 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (32626852084 + 73383542784*m) ↔ P (13952245342 + 31381059609*m) := form_run hp 32626852084 25 15 13952245342 7 73383542784 31381059609 m r959.1 r959.2 (by norm_num) (by norm_num)
  have up7 : P (293641668755 + 660451885056*m) ↔ P (13952245304 + 31381059609*m) := form_run hp 293641668755 25 13 13952245304 9 660451885056 31381059609 m r960.1 r960.2 (by norm_num) (by norm_num)
  have t7 : P (13952245342 + 31381059609*m) ↔ P (13952245304 + 31381059609*m) := lo7.symm.trans (q7.trans up7)
  have q8 : P (10875617362 + 24461180928*m) ↔ P (97880556257 + 220150628352*m) := by
    rw [← nine 10875617362 24461180928 97880556257 220150628352 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 10875617362 24461180928 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 10875617362 24461180928 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo8 : P (10875617362 + 24461180928*m) ↔ P (1550249482 + 3486784401*m) := form_run hp 10875617362 25 14 1550249482 6 24461180928 3486784401 m r961.1 r961.2 (by norm_num) (by norm_num)
  have up8 : P (97880556257 + 220150628352*m) ↔ P (13952245304 + 31381059609*m) := form_run hp 97880556257 25 14 13952245304 8 220150628352 31381059609 m r962.1 r962.2 (by norm_num) (by norm_num)
  have t8 : P (13952245304 + 31381059609*m) ↔ P (1550249482 + 3486784401*m) := up8.symm.trans (q8.symm.trans lo8)
  have q9 : P (34372321291 + 77309411328*m) ↔ P (309350891618 + 695784701952*m) := by
    rw [← nine 34372321291 77309411328 309350891618 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 34372321291 77309411328 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 34372321291 77309411328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo9 : P (34372321291 + 77309411328*m) ↔ P (1550249482 + 3486784401*m) := form_run hp 34372321291 33 18 1550249482 2 77309411328 3486784401 m r963.1 r963.2 (by norm_num) (by norm_num)
  have up9 : P (309350891618 + 695784701952*m) ↔ P (516749824 + 1162261467*m) := form_run hp 309350891618 33 15 516749824 4 695784701952 1162261467 m r964.1 r964.2 (by norm_num) (by norm_num)
  have t9 : P (1550249482 + 3486784401*m) ↔ P (516749824 + 1162261467*m) := lo9.symm.trans (q9.trans up9)
  rw [nine 34372321300 77309411328 309350891699 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (t8.trans (t9.trans (s9.symm))))))))))
end c18432_8195

/-! ### Class n = 9635 mod 18432  (B = 40412119060 + 77309411328 m), 5 helpers -/
namespace c18432_9635
theorem r965 : shortcutStep^[33] 40412119060 = 833404 ∧ oddc 33 40412119060 = 11 := by decide
theorem r966 : shortcutStep^[33] 363709071539 = 5467963508 ∧ oddc 33 363709071539 = 17 := by decide
theorem r967 : shortcutStep^[21] 2397496276 = 833404 ∧ oddc 21 2397496276 = 6 := by decide
theorem r968 : shortcutStep^[21] 21577466483 = 1822654466 ∧ oddc 21 21577466483 = 11 := by decide
theorem r969 : shortcutStep^[21] 2397496267 = 202517171 ∧ oddc 21 2397496267 = 11 := by decide
theorem r970 : shortcutStep^[21] 21577466402 = 1822654466 ∧ oddc 21 21577466402 = 11 := by decide
theorem r971 : shortcutStep^[28] 34097725810 = 607551509 ∧ oddc 28 34097725810 = 14 := by decide
theorem r972 : shortcutStep^[28] 306879532289 = 202517171 ∧ oddc 28 306879532289 = 11 := by decide
theorem r973 : shortcutStep^[15] 9102993940 = 607551509 ∧ oddc 15 9102993940 = 7 := by decide
theorem r974 : shortcutStep^[15] 81926945459 = 607551506 ∧ oddc 15 81926945459 = 5 := by decide
theorem r975 : shortcutStep^[33] 40412119051 = 607551506 ∧ oddc 33 40412119051 = 17 := by decide
theorem r976 : shortcutStep^[33] 363709071458 = 5467963508 ∧ oddc 33 363709071458 = 17 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (40412119060 + 77309411328*m)) :
    P (40412119060 + 77309411328*m) ↔ P (9*(40412119060 + 77309411328*m) - 1) := by
  have hB : Bottom (40412119060 + 77309411328*m) := Or.inl ((mod_fact 40412119060 77309411328 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (40412119060 + 77309411328*m) ↔ P (833404 + 1594323*m) := form_run hp 40412119060 33 11 833404 2 77309411328 1594323 m r965.1 r965.2 (by norm_num) (by norm_num)
  have s9 : P (363709071539 + 695784701952*m) ↔ P (5467963508 + 10460353203*m) := form_run hp 363709071539 33 17 5467963508 4 695784701952 10460353203 m r966.1 r966.2 (by norm_num) (by norm_num)
  have q1 : P (2397496276 + 4586471424*m) ↔ P (21577466483 + 41278242816*m) := by
    rw [← nine 2397496276 4586471424 21577466483 41278242816 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 2397496276 4586471424 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 2397496276 4586471424 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (2397496276 + 4586471424*m) ↔ P (833404 + 1594323*m) := form_run hp 2397496276 21 6 833404 7 4586471424 1594323 m r967.1 r967.2 (by norm_num) (by norm_num)
  have up1 : P (21577466483 + 41278242816*m) ↔ P (1822654466 + 3486784401*m) := form_run hp 21577466483 21 11 1822654466 9 41278242816 3486784401 m r968.1 r968.2 (by norm_num) (by norm_num)
  have t1 : P (833404 + 1594323*m) ↔ P (1822654466 + 3486784401*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (2397496267 + 4586471424*m) ↔ P (21577466402 + 41278242816*m) := by
    rw [← nine 2397496267 4586471424 21577466402 41278242816 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2397496267 4586471424 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2397496267 4586471424 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (2397496267 + 4586471424*m) ↔ P (202517171 + 387420489*m) := form_run hp 2397496267 21 11 202517171 7 4586471424 387420489 m r969.1 r969.2 (by norm_num) (by norm_num)
  have up2 : P (21577466402 + 41278242816*m) ↔ P (1822654466 + 3486784401*m) := form_run hp 21577466402 21 11 1822654466 9 41278242816 3486784401 m r970.1 r970.2 (by norm_num) (by norm_num)
  have t2 : P (1822654466 + 3486784401*m) ↔ P (202517171 + 387420489*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (34097725810 + 65229815808*m) ↔ P (306879532289 + 587068342272*m) := by
    rw [← nine 34097725810 65229815808 306879532289 587068342272 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 34097725810 65229815808 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 34097725810 65229815808 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (34097725810 + 65229815808*m) ↔ P (607551509 + 1162261467*m) := form_run hp 34097725810 28 14 607551509 5 65229815808 1162261467 m r971.1 r971.2 (by norm_num) (by norm_num)
  have up3 : P (306879532289 + 587068342272*m) ↔ P (202517171 + 387420489*m) := form_run hp 306879532289 28 11 202517171 7 587068342272 387420489 m r972.1 r972.2 (by norm_num) (by norm_num)
  have t3 : P (202517171 + 387420489*m) ↔ P (607551509 + 1162261467*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (9102993940 + 17414258688*m) ↔ P (81926945459 + 156728328192*m) := by
    rw [← nine 9102993940 17414258688 81926945459 156728328192 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 9102993940 17414258688 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 9102993940 17414258688 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (9102993940 + 17414258688*m) ↔ P (607551509 + 1162261467*m) := form_run hp 9102993940 15 7 607551509 12 17414258688 1162261467 m r973.1 r973.2 (by norm_num) (by norm_num)
  have up4 : P (81926945459 + 156728328192*m) ↔ P (607551506 + 1162261467*m) := form_run hp 81926945459 15 5 607551506 14 156728328192 1162261467 m r974.1 r974.2 (by norm_num) (by norm_num)
  have t4 : P (607551509 + 1162261467*m) ↔ P (607551506 + 1162261467*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (40412119051 + 77309411328*m) ↔ P (363709071458 + 695784701952*m) := by
    rw [← nine 40412119051 77309411328 363709071458 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 40412119051 77309411328 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 40412119051 77309411328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (40412119051 + 77309411328*m) ↔ P (607551506 + 1162261467*m) := form_run hp 40412119051 33 17 607551506 2 77309411328 1162261467 m r975.1 r975.2 (by norm_num) (by norm_num)
  have up5 : P (363709071458 + 695784701952*m) ↔ P (5467963508 + 10460353203*m) := form_run hp 363709071458 33 17 5467963508 4 695784701952 10460353203 m r976.1 r976.2 (by norm_num) (by norm_num)
  have t5 : P (607551506 + 1162261467*m) ↔ P (5467963508 + 10460353203*m) := lo5.symm.trans (q5.trans up5)
  rw [nine 40412119060 77309411328 363709071539 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (s9.symm))))))
end c18432_9635

/-! ### Class n = 10787 mod 18432  (B = 45243957268 + 77309411328 m), 5 helpers -/
namespace c18432_10787
theorem r977 : shortcutStep^[33] 45243957268 = 8397443 ∧ oddc 33 45243957268 = 13 := by decide
theorem r978 : shortcutStep^[33] 407195615411 = 6121735582 ∧ oddc 33 407195615411 = 17 := by decide
theorem r979 : shortcutStep^[31] 33932968075 = 680192846 ∧ oddc 31 33932968075 = 16 := by decide
theorem r980 : shortcutStep^[31] 305396712674 = 8397443 ∧ oddc 31 305396712674 = 10 := by decide
theorem r981 : shortcutStep^[28] 12724863067 = 680192846 ∧ oddc 28 12724863067 = 15 := by decide
theorem r982 : shortcutStep^[28] 114523767602 = 2040578540 ∧ oddc 28 114523767602 = 14 := by decide
theorem r983 : shortcutStep^[31] 33932968210 = 6121735622 ∧ oddc 31 33932968210 = 18 := by decide
theorem r984 : shortcutStep^[31] 305396713889 = 2040578540 ∧ oddc 31 305396713889 = 15 := by decide
theorem r985 : shortcutStep^[25] 42946412914 = 75576983 ∧ oddc 25 42946412914 = 10 := by decide
theorem r986 : shortcutStep^[25] 386517716225 = 6121735622 ∧ oddc 25 386517716225 = 12 := by decide
theorem r987 : shortcutStep^[33] 45243957259 = 75576983 ∧ oddc 33 45243957259 = 15 := by decide
theorem r988 : shortcutStep^[33] 407195615330 = 6121735582 ∧ oddc 33 407195615330 = 17 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (45243957268 + 77309411328*m)) :
    P (45243957268 + 77309411328*m) ↔ P (9*(45243957268 + 77309411328*m) - 1) := by
  have hB : Bottom (45243957268 + 77309411328*m) := Or.inl ((mod_fact 45243957268 77309411328 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (45243957268 + 77309411328*m) ↔ P (8397443 + 14348907*m) := form_run hp 45243957268 33 13 8397443 2 77309411328 14348907 m r977.1 r977.2 (by norm_num) (by norm_num)
  have s9 : P (407195615411 + 695784701952*m) ↔ P (6121735582 + 10460353203*m) := form_run hp 407195615411 33 17 6121735582 4 695784701952 10460353203 m r978.1 r978.2 (by norm_num) (by norm_num)
  have q1 : P (33932968075 + 57982058496*m) ↔ P (305396712674 + 521838526464*m) := by
    rw [← nine 33932968075 57982058496 305396712674 521838526464 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 33932968075 57982058496 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 33932968075 57982058496 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (33932968075 + 57982058496*m) ↔ P (680192846 + 1162261467*m) := form_run hp 33932968075 31 16 680192846 3 57982058496 1162261467 m r979.1 r979.2 (by norm_num) (by norm_num)
  have up1 : P (305396712674 + 521838526464*m) ↔ P (8397443 + 14348907*m) := form_run hp 305396712674 31 10 8397443 5 521838526464 14348907 m r980.1 r980.2 (by norm_num) (by norm_num)
  have t1 : P (8397443 + 14348907*m) ↔ P (680192846 + 1162261467*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (12724863067 + 21743271936*m) ↔ P (114523767602 + 195689447424*m) := by
    rw [← nine 12724863067 21743271936 114523767602 195689447424 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 12724863067 21743271936 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 12724863067 21743271936 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (12724863067 + 21743271936*m) ↔ P (680192846 + 1162261467*m) := form_run hp 12724863067 28 15 680192846 4 21743271936 1162261467 m r981.1 r981.2 (by norm_num) (by norm_num)
  have up2 : P (114523767602 + 195689447424*m) ↔ P (2040578540 + 3486784401*m) := form_run hp 114523767602 28 14 2040578540 6 195689447424 3486784401 m r982.1 r982.2 (by norm_num) (by norm_num)
  have t2 : P (680192846 + 1162261467*m) ↔ P (2040578540 + 3486784401*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (33932968210 + 57982058496*m) ↔ P (305396713889 + 521838526464*m) := by
    rw [← nine 33932968210 57982058496 305396713889 521838526464 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 33932968210 57982058496 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 33932968210 57982058496 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (33932968210 + 57982058496*m) ↔ P (6121735622 + 10460353203*m) := form_run hp 33932968210 31 18 6121735622 3 57982058496 10460353203 m r983.1 r983.2 (by norm_num) (by norm_num)
  have up3 : P (305396713889 + 521838526464*m) ↔ P (2040578540 + 3486784401*m) := form_run hp 305396713889 31 15 2040578540 5 521838526464 3486784401 m r984.1 r984.2 (by norm_num) (by norm_num)
  have t3 : P (2040578540 + 3486784401*m) ↔ P (6121735622 + 10460353203*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (42946412914 + 73383542784*m) ↔ P (386517716225 + 660451885056*m) := by
    rw [← nine 42946412914 73383542784 386517716225 660451885056 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 42946412914 73383542784 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 42946412914 73383542784 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (42946412914 + 73383542784*m) ↔ P (75576983 + 129140163*m) := form_run hp 42946412914 25 10 75576983 7 73383542784 129140163 m r985.1 r985.2 (by norm_num) (by norm_num)
  have up4 : P (386517716225 + 660451885056*m) ↔ P (6121735622 + 10460353203*m) := form_run hp 386517716225 25 12 6121735622 9 660451885056 10460353203 m r986.1 r986.2 (by norm_num) (by norm_num)
  have t4 : P (6121735622 + 10460353203*m) ↔ P (75576983 + 129140163*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (45243957259 + 77309411328*m) ↔ P (407195615330 + 695784701952*m) := by
    rw [← nine 45243957259 77309411328 407195615330 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 45243957259 77309411328 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 45243957259 77309411328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (45243957259 + 77309411328*m) ↔ P (75576983 + 129140163*m) := form_run hp 45243957259 33 15 75576983 2 77309411328 129140163 m r987.1 r987.2 (by norm_num) (by norm_num)
  have up5 : P (407195615330 + 695784701952*m) ↔ P (6121735582 + 10460353203*m) := form_run hp 407195615330 33 17 6121735582 4 695784701952 10460353203 m r988.1 r988.2 (by norm_num) (by norm_num)
  have t5 : P (75576983 + 129140163*m) ↔ P (6121735582 + 10460353203*m) := lo5.symm.trans (q5.trans up5)
  rw [nine 45243957268 77309411328 407195615411 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (s9.symm))))))
end c18432_10787

/-! ### Class n = 12137 mod 18432  (B = 50906267668 + 77309411328 m), 3 helpers -/
namespace c18432_12137
theorem r989 : shortcutStep^[33] 50906267668 = 9448388 ∧ oddc 33 50906267668 = 13 := by decide
theorem r990 : shortcutStep^[33] 458156409011 = 765319418 ∧ oddc 33 458156409011 = 15 := by decide
theorem r991 : shortcutStep^[30] 6363283474 = 9448388 ∧ oddc 30 6363283474 = 13 := by decide
theorem r992 : shortcutStep^[30] 57269551265 = 20663624222 ∧ oddc 30 57269551265 = 18 := by decide
theorem r993 : shortcutStep^[21] 27180665938 = 2295958247 ∧ oddc 21 27180665938 = 11 := by decide
theorem r994 : shortcutStep^[21] 244625993441 = 20663624222 ∧ oddc 21 244625993441 = 11 := by decide
theorem r995 : shortcutStep^[30] 19089850411 = 765319418 ∧ oddc 30 19089850411 = 16 := by decide
theorem r996 : shortcutStep^[30] 171808653698 = 2295958247 ∧ oddc 30 171808653698 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (50906267668 + 77309411328*m)) :
    P (50906267668 + 77309411328*m) ↔ P (9*(50906267668 + 77309411328*m) - 1) := by
  have hB : Bottom (50906267668 + 77309411328*m) := Or.inl ((mod_fact 50906267668 77309411328 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (50906267668 + 77309411328*m) ↔ P (9448388 + 14348907*m) := form_run hp 50906267668 33 13 9448388 2 77309411328 14348907 m r989.1 r989.2 (by norm_num) (by norm_num)
  have s9 : P (458156409011 + 695784701952*m) ↔ P (765319418 + 1162261467*m) := form_run hp 458156409011 33 15 765319418 4 695784701952 1162261467 m r990.1 r990.2 (by norm_num) (by norm_num)
  have q1 : P (6363283474 + 9663676416*m) ↔ P (57269551265 + 86973087744*m) := by
    rw [← nine 6363283474 9663676416 57269551265 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 6363283474 9663676416 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 6363283474 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (6363283474 + 9663676416*m) ↔ P (9448388 + 14348907*m) := form_run hp 6363283474 30 13 9448388 2 9663676416 14348907 m r991.1 r991.2 (by norm_num) (by norm_num)
  have up1 : P (57269551265 + 86973087744*m) ↔ P (20663624222 + 31381059609*m) := form_run hp 57269551265 30 18 20663624222 4 86973087744 31381059609 m r992.1 r992.2 (by norm_num) (by norm_num)
  have t1 : P (9448388 + 14348907*m) ↔ P (20663624222 + 31381059609*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (27180665938 + 41278242816*m) ↔ P (244625993441 + 371504185344*m) := by
    rw [← nine 27180665938 41278242816 244625993441 371504185344 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 27180665938 41278242816 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 27180665938 41278242816 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (27180665938 + 41278242816*m) ↔ P (2295958247 + 3486784401*m) := form_run hp 27180665938 21 11 2295958247 9 41278242816 3486784401 m r993.1 r993.2 (by norm_num) (by norm_num)
  have up2 : P (244625993441 + 371504185344*m) ↔ P (20663624222 + 31381059609*m) := form_run hp 244625993441 21 11 20663624222 11 371504185344 31381059609 m r994.1 r994.2 (by norm_num) (by norm_num)
  have t2 : P (20663624222 + 31381059609*m) ↔ P (2295958247 + 3486784401*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (19089850411 + 28991029248*m) ↔ P (171808653698 + 260919263232*m) := by
    rw [← nine 19089850411 28991029248 171808653698 260919263232 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 19089850411 28991029248 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 19089850411 28991029248 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (19089850411 + 28991029248*m) ↔ P (765319418 + 1162261467*m) := form_run hp 19089850411 30 16 765319418 3 28991029248 1162261467 m r995.1 r995.2 (by norm_num) (by norm_num)
  have up3 : P (171808653698 + 260919263232*m) ↔ P (2295958247 + 3486784401*m) := form_run hp 171808653698 30 15 2295958247 5 260919263232 3486784401 m r996.1 r996.2 (by norm_num) (by norm_num)
  have t3 : P (2295958247 + 3486784401*m) ↔ P (765319418 + 1162261467*m) := up3.symm.trans (q3.symm.trans lo3)
  rw [nine 50906267668 77309411328 458156409011 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c18432_12137

/-! ### Class n = 12803 mod 18432  (B = 53699674132 + 77309411328 m), 3 helpers -/
namespace c18432_12803
theorem r997 : shortcutStep^[33] 53699674132 = 3322286 ∧ oddc 33 53699674132 = 12 := by decide
theorem r998 : shortcutStep^[33] 483297067187 = 807315191 ∧ oddc 33 483297067187 = 15 := by decide
theorem r999 : shortcutStep^[24] 8495456203 = 3322286 ∧ oddc 24 8495456203 = 8 := by decide
theorem r1000 : shortcutStep^[24] 76459105826 = 89701688 ∧ oddc 24 76459105826 = 9 := by decide
theorem r1001 : shortcutStep^[23] 38229553243 = 588532774148 ∧ oddc 23 38229553243 = 17 := by decide
theorem r1002 : shortcutStep^[23] 344065979186 = 89701688 ∧ oddc 23 344065979186 = 7 := by decide
theorem r1003 : shortcutStep^[26] 33981825106 = 807315191 ∧ oddc 26 33981825106 = 13 := by decide
theorem r1004 : shortcutStep^[26] 305836425953 = 588532774148 ∧ oddc 26 305836425953 = 17 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (53699674132 + 77309411328*m)) :
    P (53699674132 + 77309411328*m) ↔ P (9*(53699674132 + 77309411328*m) - 1) := by
  have hB : Bottom (53699674132 + 77309411328*m) := Or.inl ((mod_fact 53699674132 77309411328 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (53699674132 + 77309411328*m) ↔ P (3322286 + 4782969*m) := form_run hp 53699674132 33 12 3322286 2 77309411328 4782969 m r997.1 r997.2 (by norm_num) (by norm_num)
  have s9 : P (483297067187 + 695784701952*m) ↔ P (807315191 + 1162261467*m) := form_run hp 483297067187 33 15 807315191 4 695784701952 1162261467 m r998.1 r998.2 (by norm_num) (by norm_num)
  have q1 : P (8495456203 + 12230590464*m) ↔ P (76459105826 + 110075314176*m) := by
    rw [← nine 8495456203 12230590464 76459105826 110075314176 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 8495456203 12230590464 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 8495456203 12230590464 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (8495456203 + 12230590464*m) ↔ P (3322286 + 4782969*m) := form_run hp 8495456203 24 8 3322286 6 12230590464 4782969 m r999.1 r999.2 (by norm_num) (by norm_num)
  have up1 : P (76459105826 + 110075314176*m) ↔ P (89701688 + 129140163*m) := form_run hp 76459105826 24 9 89701688 8 110075314176 129140163 m r1000.1 r1000.2 (by norm_num) (by norm_num)
  have t1 : P (3322286 + 4782969*m) ↔ P (89701688 + 129140163*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (38229553243 + 55037657088*m) ↔ P (344065979186 + 495338913792*m) := by
    rw [← nine 38229553243 55037657088 344065979186 495338913792 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 38229553243 55037657088 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 38229553243 55037657088 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (38229553243 + 55037657088*m) ↔ P (588532774148 + 847288609443*m) := form_run hp 38229553243 23 17 588532774148 8 55037657088 847288609443 m r1001.1 r1001.2 (by norm_num) (by norm_num)
  have up2 : P (344065979186 + 495338913792*m) ↔ P (89701688 + 129140163*m) := form_run hp 344065979186 23 7 89701688 10 495338913792 129140163 m r1002.1 r1002.2 (by norm_num) (by norm_num)
  have t2 : P (89701688 + 129140163*m) ↔ P (588532774148 + 847288609443*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (33981825106 + 48922361856*m) ↔ P (305836425953 + 440301256704*m) := by
    rw [← nine 33981825106 48922361856 305836425953 440301256704 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 33981825106 48922361856 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 33981825106 48922361856 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (33981825106 + 48922361856*m) ↔ P (807315191 + 1162261467*m) := form_run hp 33981825106 26 13 807315191 6 48922361856 1162261467 m r1003.1 r1003.2 (by norm_num) (by norm_num)
  have up3 : P (305836425953 + 440301256704*m) ↔ P (588532774148 + 847288609443*m) := form_run hp 305836425953 26 17 588532774148 8 440301256704 847288609443 m r1004.1 r1004.2 (by norm_num) (by norm_num)
  have t3 : P (588532774148 + 847288609443*m) ↔ P (807315191 + 1162261467*m) := up3.symm.trans (q3.symm.trans lo3)
  rw [nine 53699674132 77309411328 483297067187 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c18432_12803

/-! ### Class n = 13091 mod 18432  (B = 54907633684 + 77309411328 m), 5 helpers -/
namespace c18432_13091
theorem r1005 : shortcutStep^[33] 54907633684 = 30573170 ∧ oddc 33 54907633684 = 14 := by decide
theorem r1006 : shortcutStep^[33] 494168703155 = 7429279733 ∧ oddc 33 494168703155 = 17 := by decide
theorem r1007 : shortcutStep^[24] 2895519691 = 30573170 ∧ oddc 24 2895519691 = 11 := by decide
theorem r1008 : shortcutStep^[24] 26059677218 = 91719503 ∧ oddc 24 26059677218 = 10 := by decide
theorem r1009 : shortcutStep^[27] 2573795314 = 825475526 ∧ oddc 27 2573795314 = 16 := by decide
theorem r1010 : shortcutStep^[27] 23164157825 = 91719503 ∧ oddc 27 23164157825 = 12 := by decide
theorem r1011 : shortcutStep^[28] 46328315995 = 825475526 ∧ oddc 28 46328315995 = 14 := by decide
theorem r1012 : shortcutStep^[28] 416954843954 = 2476426580 ∧ oddc 28 416954843954 = 13 := by decide
theorem r1013 : shortcutStep^[30] 20590362667 = 275158511 ∧ oddc 30 20590362667 = 15 := by decide
theorem r1014 : shortcutStep^[30] 185313264002 = 2476426580 ∧ oddc 30 185313264002 = 15 := by decide
theorem r1015 : shortcutStep^[33] 54907633675 = 275158511 ∧ oddc 33 54907633675 = 16 := by decide
theorem r1016 : shortcutStep^[33] 494168703074 = 7429279733 ∧ oddc 33 494168703074 = 17 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (54907633684 + 77309411328*m)) :
    P (54907633684 + 77309411328*m) ↔ P (9*(54907633684 + 77309411328*m) - 1) := by
  have hB : Bottom (54907633684 + 77309411328*m) := Or.inl ((mod_fact 54907633684 77309411328 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (54907633684 + 77309411328*m) ↔ P (30573170 + 43046721*m) := form_run hp 54907633684 33 14 30573170 2 77309411328 43046721 m r1005.1 r1005.2 (by norm_num) (by norm_num)
  have s9 : P (494168703155 + 695784701952*m) ↔ P (7429279733 + 10460353203*m) := form_run hp 494168703155 33 17 7429279733 4 695784701952 10460353203 m r1006.1 r1006.2 (by norm_num) (by norm_num)
  have q1 : P (2895519691 + 4076863488*m) ↔ P (26059677218 + 36691771392*m) := by
    rw [← nine 2895519691 4076863488 26059677218 36691771392 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2895519691 4076863488 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2895519691 4076863488 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (2895519691 + 4076863488*m) ↔ P (30573170 + 43046721*m) := form_run hp 2895519691 24 11 30573170 5 4076863488 43046721 m r1007.1 r1007.2 (by norm_num) (by norm_num)
  have up1 : P (26059677218 + 36691771392*m) ↔ P (91719503 + 129140163*m) := form_run hp 26059677218 24 10 91719503 7 36691771392 129140163 m r1008.1 r1008.2 (by norm_num) (by norm_num)
  have t1 : P (30573170 + 43046721*m) ↔ P (91719503 + 129140163*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (2573795314 + 3623878656*m) ↔ P (23164157825 + 32614907904*m) := by
    rw [← nine 2573795314 3623878656 23164157825 32614907904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 2573795314 3623878656 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2573795314 3623878656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (2573795314 + 3623878656*m) ↔ P (825475526 + 1162261467*m) := form_run hp 2573795314 27 16 825475526 3 3623878656 1162261467 m r1009.1 r1009.2 (by norm_num) (by norm_num)
  have up2 : P (23164157825 + 32614907904*m) ↔ P (91719503 + 129140163*m) := form_run hp 23164157825 27 12 91719503 5 32614907904 129140163 m r1010.1 r1010.2 (by norm_num) (by norm_num)
  have t2 : P (91719503 + 129140163*m) ↔ P (825475526 + 1162261467*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (46328315995 + 65229815808*m) ↔ P (416954843954 + 587068342272*m) := by
    rw [← nine 46328315995 65229815808 416954843954 587068342272 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 46328315995 65229815808 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 46328315995 65229815808 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (46328315995 + 65229815808*m) ↔ P (825475526 + 1162261467*m) := form_run hp 46328315995 28 14 825475526 5 65229815808 1162261467 m r1011.1 r1011.2 (by norm_num) (by norm_num)
  have up3 : P (416954843954 + 587068342272*m) ↔ P (2476426580 + 3486784401*m) := form_run hp 416954843954 28 13 2476426580 7 587068342272 3486784401 m r1012.1 r1012.2 (by norm_num) (by norm_num)
  have t3 : P (825475526 + 1162261467*m) ↔ P (2476426580 + 3486784401*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (20590362667 + 28991029248*m) ↔ P (185313264002 + 260919263232*m) := by
    rw [← nine 20590362667 28991029248 185313264002 260919263232 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 20590362667 28991029248 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 20590362667 28991029248 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (20590362667 + 28991029248*m) ↔ P (275158511 + 387420489*m) := form_run hp 20590362667 30 15 275158511 3 28991029248 387420489 m r1013.1 r1013.2 (by norm_num) (by norm_num)
  have up4 : P (185313264002 + 260919263232*m) ↔ P (2476426580 + 3486784401*m) := form_run hp 185313264002 30 15 2476426580 5 260919263232 3486784401 m r1014.1 r1014.2 (by norm_num) (by norm_num)
  have t4 : P (2476426580 + 3486784401*m) ↔ P (275158511 + 387420489*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (54907633675 + 77309411328*m) ↔ P (494168703074 + 695784701952*m) := by
    rw [← nine 54907633675 77309411328 494168703074 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 54907633675 77309411328 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 54907633675 77309411328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (54907633675 + 77309411328*m) ↔ P (275158511 + 387420489*m) := form_run hp 54907633675 33 16 275158511 2 77309411328 387420489 m r1015.1 r1015.2 (by norm_num) (by norm_num)
  have up5 : P (494168703074 + 695784701952*m) ↔ P (7429279733 + 10460353203*m) := form_run hp 494168703074 33 17 7429279733 4 695784701952 10460353203 m r1016.1 r1016.2 (by norm_num) (by norm_num)
  have t5 : P (275158511 + 387420489*m) ↔ P (7429279733 + 10460353203*m) := lo5.symm.trans (q5.trans up5)
  rw [nine 54907633684 77309411328 494168703155 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (s9.symm))))))
end c18432_13091

/-! ### Class n = 13955 mod 18432  (B = 58531512340 + 77309411328 m), 1 helpers -/
namespace c18432_13955
theorem r1017 : shortcutStep^[33] 58531512340 = 3621221 ∧ oddc 33 58531512340 = 12 := by decide
theorem r1018 : shortcutStep^[33] 526783611059 = 97772948 ∧ oddc 33 526783611059 = 13 := by decide
theorem r1019 : shortcutStep^[24] 9259868107 = 3621221 ∧ oddc 24 9259868107 = 8 := by decide
theorem r1020 : shortcutStep^[24] 83338812962 = 97772948 ∧ oddc 24 83338812962 = 9 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (58531512340 + 77309411328*m)) :
    P (58531512340 + 77309411328*m) ↔ P (9*(58531512340 + 77309411328*m) - 1) := by
  have hB : Bottom (58531512340 + 77309411328*m) := Or.inl ((mod_fact 58531512340 77309411328 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (58531512340 + 77309411328*m) ↔ P (3621221 + 4782969*m) := form_run hp 58531512340 33 12 3621221 2 77309411328 4782969 m r1017.1 r1017.2 (by norm_num) (by norm_num)
  have s9 : P (526783611059 + 695784701952*m) ↔ P (97772948 + 129140163*m) := form_run hp 526783611059 33 13 97772948 4 695784701952 129140163 m r1018.1 r1018.2 (by norm_num) (by norm_num)
  have q1 : P (9259868107 + 12230590464*m) ↔ P (83338812962 + 110075314176*m) := by
    rw [← nine 9259868107 12230590464 83338812962 110075314176 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 9259868107 12230590464 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 9259868107 12230590464 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (9259868107 + 12230590464*m) ↔ P (3621221 + 4782969*m) := form_run hp 9259868107 24 8 3621221 6 12230590464 4782969 m r1019.1 r1019.2 (by norm_num) (by norm_num)
  have up1 : P (83338812962 + 110075314176*m) ↔ P (97772948 + 129140163*m) := form_run hp 83338812962 24 9 97772948 8 110075314176 129140163 m r1020.1 r1020.2 (by norm_num) (by norm_num)
  have t1 : P (3621221 + 4782969*m) ↔ P (97772948 + 129140163*m) := lo1.symm.trans (q1.trans up1)
  rw [nine 58531512340 77309411328 526783611059 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (s9.symm))
end c18432_13955

end CollatzConjecture.ThreeRow224Height20p10
