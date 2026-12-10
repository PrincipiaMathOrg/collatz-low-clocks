import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 224 at the original Three wallet, exact height 20: class theorems, part 3 of 14

Generated chain certificates consumed by `ThreeRow224Height20.q224_height20`; see that file. -/

namespace CollatzConjecture.ThreeRow224Height20p3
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

/-! ### Class n = 1049 mod 1152  (B = 4399824916 + 4831838208 m), 7 helpers -/
namespace c1152_1049
theorem r195 : shortcutStep^[29] 4399824916 = 4355326 ∧ oddc 29 4399824916 = 12 := by decide
theorem r196 : shortcutStep^[29] 39598424243 = 39197927 ∧ oddc 29 39598424243 = 12 := by decide
theorem r197 : shortcutStep^[21] 464044123 = 3175032613 ∧ oddc 21 464044123 = 15 := by decide
theorem r198 : shortcutStep^[21] 4176397106 = 4355326 ∧ oddc 21 4176397106 = 7 := by decide
theorem r199 : shortcutStep^[23] 1856176498 = 1058344217 ∧ oddc 23 1856176498 = 14 := by decide
theorem r200 : shortcutStep^[23] 16705588481 = 3175032613 ∧ oddc 23 16705588481 = 13 := by decide
theorem r201 : shortcutStep^[26] 1649934667 = 4355327 ∧ oddc 26 1649934667 = 11 := by decide
theorem r202 : shortcutStep^[26] 14849412002 = 1058344217 ∧ oddc 26 14849412002 = 14 := by decide
theorem r203 : shortcutStep^[28] 2199912715 = 4355327 ∧ oddc 28 2199912715 = 12 := by decide
theorem r204 : shortcutStep^[28] 19799214434 = 117593792 ∧ oddc 28 19799214434 = 13 := by decide
theorem r205 : shortcutStep^[12] 660719026 = 13065977 ∧ oddc 12 660719026 = 4 := by decide
theorem r206 : shortcutStep^[12] 5946471233 = 117593792 ∧ oddc 12 5946471233 = 4 := by decide
theorem r207 : shortcutStep^[28] 2199912562 = 13065977 ∧ oddc 28 2199912562 = 13 := by decide
theorem r208 : shortcutStep^[28] 19799213057 = 13065976 ∧ oddc 28 19799213057 = 11 := by decide
theorem r209 : shortcutStep^[29] 4399824907 = 13065976 ∧ oddc 29 4399824907 = 13 := by decide
theorem r210 : shortcutStep^[29] 39598424162 = 39197927 ∧ oddc 29 39598424162 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (4399824916 + 4831838208*m)) :
    P (4399824916 + 4831838208*m) ↔ P (9*(4399824916 + 4831838208*m) - 1) := by
  have hB : Bottom (4399824916 + 4831838208*m) := Or.inl ((mod_fact 4399824916 4831838208 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (4399824916 + 4831838208*m) ↔ P (4355326 + 4782969*m) := form_run hp 4399824916 29 12 4355326 2 4831838208 4782969 m r195.1 r195.2 (by norm_num) (by norm_num)
  have s9 : P (39598424243 + 43486543872*m) ↔ P (39197927 + 43046721*m) := form_run hp 39598424243 29 12 39197927 4 43486543872 43046721 m r196.1 r196.2 (by norm_num) (by norm_num)
  have q1 : P (464044123 + 509607936*m) ↔ P (4176397106 + 4586471424*m) := by
    rw [← nine 464044123 509607936 4176397106 4586471424 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 464044123 509607936 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 464044123 509607936 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (464044123 + 509607936*m) ↔ P (3175032613 + 3486784401*m) := form_run hp 464044123 21 15 3175032613 5 509607936 3486784401 m r197.1 r197.2 (by norm_num) (by norm_num)
  have up1 : P (4176397106 + 4586471424*m) ↔ P (4355326 + 4782969*m) := form_run hp 4176397106 21 7 4355326 7 4586471424 4782969 m r198.1 r198.2 (by norm_num) (by norm_num)
  have t1 : P (4355326 + 4782969*m) ↔ P (3175032613 + 3486784401*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (1856176498 + 2038431744*m) ↔ P (16705588481 + 18345885696*m) := by
    rw [← nine 1856176498 2038431744 16705588481 18345885696 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 1856176498 2038431744 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1856176498 2038431744 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (1856176498 + 2038431744*m) ↔ P (1058344217 + 1162261467*m) := form_run hp 1856176498 23 14 1058344217 5 2038431744 1162261467 m r199.1 r199.2 (by norm_num) (by norm_num)
  have up2 : P (16705588481 + 18345885696*m) ↔ P (3175032613 + 3486784401*m) := form_run hp 16705588481 23 13 3175032613 7 18345885696 3486784401 m r200.1 r200.2 (by norm_num) (by norm_num)
  have t2 : P (3175032613 + 3486784401*m) ↔ P (1058344217 + 1162261467*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (1649934667 + 1811939328*m) ↔ P (14849412002 + 16307453952*m) := by
    rw [← nine 1649934667 1811939328 14849412002 16307453952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1649934667 1811939328 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1649934667 1811939328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (1649934667 + 1811939328*m) ↔ P (4355327 + 4782969*m) := form_run hp 1649934667 26 11 4355327 3 1811939328 4782969 m r201.1 r201.2 (by norm_num) (by norm_num)
  have up3 : P (14849412002 + 16307453952*m) ↔ P (1058344217 + 1162261467*m) := form_run hp 14849412002 26 14 1058344217 5 16307453952 1162261467 m r202.1 r202.2 (by norm_num) (by norm_num)
  have t3 : P (1058344217 + 1162261467*m) ↔ P (4355327 + 4782969*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (2199912715 + 2415919104*m) ↔ P (19799214434 + 21743271936*m) := by
    rw [← nine 2199912715 2415919104 19799214434 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2199912715 2415919104 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2199912715 2415919104 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (2199912715 + 2415919104*m) ↔ P (4355327 + 4782969*m) := form_run hp 2199912715 28 12 4355327 2 2415919104 4782969 m r203.1 r203.2 (by norm_num) (by norm_num)
  have up4 : P (19799214434 + 21743271936*m) ↔ P (117593792 + 129140163*m) := form_run hp 19799214434 28 13 117593792 4 21743271936 129140163 m r204.1 r204.2 (by norm_num) (by norm_num)
  have t4 : P (4355327 + 4782969*m) ↔ P (117593792 + 129140163*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (660719026 + 725594112*m) ↔ P (5946471233 + 6530347008*m) := by
    rw [← nine 660719026 725594112 5946471233 6530347008 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 660719026 725594112 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 660719026 725594112 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (660719026 + 725594112*m) ↔ P (13065977 + 14348907*m) := form_run hp 660719026 12 4 13065977 11 725594112 14348907 m r205.1 r205.2 (by norm_num) (by norm_num)
  have up5 : P (5946471233 + 6530347008*m) ↔ P (117593792 + 129140163*m) := form_run hp 5946471233 12 4 117593792 13 6530347008 129140163 m r206.1 r206.2 (by norm_num) (by norm_num)
  have t5 : P (117593792 + 129140163*m) ↔ P (13065977 + 14348907*m) := up5.symm.trans (q5.symm.trans lo5)
  have q6 : P (2199912562 + 2415919104*m) ↔ P (19799213057 + 21743271936*m) := by
    rw [← nine 2199912562 2415919104 19799213057 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 2199912562 2415919104 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2199912562 2415919104 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (2199912562 + 2415919104*m) ↔ P (13065977 + 14348907*m) := form_run hp 2199912562 28 13 13065977 2 2415919104 14348907 m r207.1 r207.2 (by norm_num) (by norm_num)
  have up6 : P (19799213057 + 21743271936*m) ↔ P (13065976 + 14348907*m) := form_run hp 19799213057 28 11 13065976 4 21743271936 14348907 m r208.1 r208.2 (by norm_num) (by norm_num)
  have t6 : P (13065977 + 14348907*m) ↔ P (13065976 + 14348907*m) := lo6.symm.trans (q6.trans up6)
  have q7 : P (4399824907 + 4831838208*m) ↔ P (39598424162 + 43486543872*m) := by
    rw [← nine 4399824907 4831838208 39598424162 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 4399824907 4831838208 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 4399824907 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (4399824907 + 4831838208*m) ↔ P (13065976 + 14348907*m) := form_run hp 4399824907 29 13 13065976 2 4831838208 14348907 m r209.1 r209.2 (by norm_num) (by norm_num)
  have up7 : P (39598424162 + 43486543872*m) ↔ P (39197927 + 43046721*m) := form_run hp 39598424162 29 12 39197927 4 43486543872 43046721 m r210.1 r210.2 (by norm_num) (by norm_num)
  have t7 : P (13065976 + 14348907*m) ↔ P (39197927 + 43046721*m) := lo7.symm.trans (q7.trans up7)
  rw [nine 4399824916 4831838208 39598424243 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (s9.symm))))))))
end c1152_1049

/-! ### Class n = 1103 mod 1152  (B = 4626317332 + 4831838208 m), 4 helpers -/
namespace c1152_1103
theorem r211 : shortcutStep^[29] 4626317332 = 13738582 ∧ oddc 29 4626317332 = 13 := by decide
theorem r212 : shortcutStep^[29] 41636855987 = 123647224 ∧ oddc 29 41636855987 = 13 := by decide
theorem r213 : shortcutStep^[26] 578289682 = 13738582 ∧ oddc 26 578289682 = 13 := by decide
theorem r214 : shortcutStep^[26] 5204607137 = 30046275917 ∧ oddc 26 5204607137 = 18 := by decide
theorem r215 : shortcutStep^[22] 2927591515 = 30046275917 ∧ oddc 22 2927591515 = 16 := by decide
theorem r216 : shortcutStep^[22] 26348323634 = 41215742 ∧ oddc 22 26348323634 = 8 := by decide
theorem r217 : shortcutStep^[26] 1734868756 = 41215742 ∧ oddc 26 1734868756 = 13 := by decide
theorem r218 : shortcutStep^[26] 15613818803 = 1526509 ∧ oddc 26 15613818803 = 8 := by decide
theorem r219 : shortcutStep^[29] 4626317323 = 1526509 ∧ oddc 29 4626317323 = 11 := by decide
theorem r220 : shortcutStep^[29] 41636855906 = 123647224 ∧ oddc 29 41636855906 = 13 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (4626317332 + 4831838208*m)) :
    P (4626317332 + 4831838208*m) ↔ P (9*(4626317332 + 4831838208*m) - 1) := by
  have hB : Bottom (4626317332 + 4831838208*m) := Or.inl ((mod_fact 4626317332 4831838208 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (4626317332 + 4831838208*m) ↔ P (13738582 + 14348907*m) := form_run hp 4626317332 29 13 13738582 2 4831838208 14348907 m r211.1 r211.2 (by norm_num) (by norm_num)
  have s9 : P (41636855987 + 43486543872*m) ↔ P (123647224 + 129140163*m) := form_run hp 41636855987 29 13 123647224 4 43486543872 129140163 m r212.1 r212.2 (by norm_num) (by norm_num)
  have q1 : P (578289682 + 603979776*m) ↔ P (5204607137 + 5435817984*m) := by
    rw [← nine 578289682 603979776 5204607137 5435817984 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 578289682 603979776 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 578289682 603979776 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (578289682 + 603979776*m) ↔ P (13738582 + 14348907*m) := form_run hp 578289682 26 13 13738582 2 603979776 14348907 m r213.1 r213.2 (by norm_num) (by norm_num)
  have up1 : P (5204607137 + 5435817984*m) ↔ P (30046275917 + 31381059609*m) := form_run hp 5204607137 26 18 30046275917 4 5435817984 31381059609 m r214.1 r214.2 (by norm_num) (by norm_num)
  have t1 : P (13738582 + 14348907*m) ↔ P (30046275917 + 31381059609*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (2927591515 + 3057647616*m) ↔ P (26348323634 + 27518828544*m) := by
    rw [← nine 2927591515 3057647616 26348323634 27518828544 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2927591515 3057647616 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2927591515 3057647616 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (2927591515 + 3057647616*m) ↔ P (30046275917 + 31381059609*m) := form_run hp 2927591515 22 16 30046275917 6 3057647616 31381059609 m r215.1 r215.2 (by norm_num) (by norm_num)
  have up2 : P (26348323634 + 27518828544*m) ↔ P (41215742 + 43046721*m) := form_run hp 26348323634 22 8 41215742 8 27518828544 43046721 m r216.1 r216.2 (by norm_num) (by norm_num)
  have t2 : P (30046275917 + 31381059609*m) ↔ P (41215742 + 43046721*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (1734868756 + 1811939328*m) ↔ P (15613818803 + 16307453952*m) := by
    rw [← nine 1734868756 1811939328 15613818803 16307453952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1734868756 1811939328 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1734868756 1811939328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (1734868756 + 1811939328*m) ↔ P (41215742 + 43046721*m) := form_run hp 1734868756 26 13 41215742 3 1811939328 43046721 m r217.1 r217.2 (by norm_num) (by norm_num)
  have up3 : P (15613818803 + 16307453952*m) ↔ P (1526509 + 1594323*m) := form_run hp 15613818803 26 8 1526509 5 16307453952 1594323 m r218.1 r218.2 (by norm_num) (by norm_num)
  have t3 : P (41215742 + 43046721*m) ↔ P (1526509 + 1594323*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (4626317323 + 4831838208*m) ↔ P (41636855906 + 43486543872*m) := by
    rw [← nine 4626317323 4831838208 41636855906 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 4626317323 4831838208 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 4626317323 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (4626317323 + 4831838208*m) ↔ P (1526509 + 1594323*m) := form_run hp 4626317323 29 11 1526509 2 4831838208 1594323 m r219.1 r219.2 (by norm_num) (by norm_num)
  have up4 : P (41636855906 + 43486543872*m) ↔ P (123647224 + 129140163*m) := form_run hp 41636855906 29 13 123647224 4 43486543872 129140163 m r220.1 r220.2 (by norm_num) (by norm_num)
  have t4 : P (1526509 + 1594323*m) ↔ P (123647224 + 129140163*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 4626317332 4831838208 41636855987 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c1152_1103

/-! ### Class n = 1121 mod 1152  (B = 4701814804 + 4831838208 m), 12 helpers -/
namespace c1152_1121
theorem r221 : shortcutStep^[29] 4701814804 = 4654262 ∧ oddc 29 4701814804 = 12 := by decide
theorem r222 : shortcutStep^[29] 42316333235 = 125665040 ∧ oddc 29 42316333235 = 13 := by decide
theorem r223 : shortcutStep^[20] 2231525908 = 4654262 ∧ oddc 20 2231525908 = 7 := by decide
theorem r224 : shortcutStep^[20] 20083733171 = 1130985605 ∧ oddc 20 20083733171 = 10 := by decide
theorem r225 : shortcutStep^[22] 991789291 = 41888357 ∧ oddc 22 991789291 = 11 := by decide
theorem r226 : shortcutStep^[22] 8926103618 = 1130985605 ∧ oddc 22 8926103618 = 12 := by decide
theorem r227 : shortcutStep^[23] 1983578644 = 41888360 ∧ oddc 23 1983578644 = 11 := by decide
theorem r228 : shortcutStep^[23] 17852207795 = 41888357 ∧ oddc 23 17852207795 = 9 := by decide
theorem r229 : shortcutStep^[23] 73465876 = 172381 ∧ oddc 23 73465876 = 9 := by decide
theorem r230 : shortcutStep^[23] 661192883 = 41888360 ∧ oddc 23 661192883 = 12 := by decide
theorem r231 : shortcutStep^[16] 15496660 = 172381 ∧ oddc 16 15496660 = 6 := by decide
theorem r232 : shortcutStep^[16] 139469939 = 125664686 ∧ oddc 16 139469939 = 10 := by decide
theorem r233 : shortcutStep^[5] 16548436 = 1551416 ∧ oddc 5 16548436 = 1 := by decide
theorem r234 : shortcutStep^[5] 148935923 = 125664686 ∧ oddc 5 148935923 = 3 := by decide
theorem r235 : shortcutStep^[15] 69734971 = 1551416 ∧ oddc 15 69734971 = 6 := by decide
theorem r236 : shortcutStep^[15] 627614738 = 13962743 ∧ oddc 15 627614738 = 6 := by decide
theorem r237 : shortcutStep^[6] 1225810 = 1551419 ∧ oddc 6 1225810 = 4 := by decide
theorem r238 : shortcutStep^[6] 11032289 = 13962743 ∧ oddc 6 11032289 = 4 := by decide
theorem r239 : shortcutStep^[16] 46490059 = 13962770 ∧ oddc 16 46490059 = 9 := by decide
theorem r240 : shortcutStep^[16] 418410530 = 1551419 ∧ oddc 16 418410530 = 5 := by decide
theorem r241 : shortcutStep^[24] 440794738 = 4654259 ∧ oddc 24 440794738 = 11 := by decide
theorem r242 : shortcutStep^[24] 3967152641 = 13962770 ∧ oddc 24 3967152641 = 10 := by decide
theorem r243 : shortcutStep^[19] 123973588 = 4654261 ∧ oddc 19 123973588 = 9 := by decide
theorem r244 : shortcutStep^[19] 1115762291 = 4654259 ∧ oddc 19 1115762291 = 7 := by decide
theorem r245 : shortcutStep^[29] 4701814795 = 4654261 ∧ oddc 29 4701814795 = 12 := by decide
theorem r246 : shortcutStep^[29] 42316333154 = 125665040 ∧ oddc 29 42316333154 = 13 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (4701814804 + 4831838208*m)) :
    P (4701814804 + 4831838208*m) ↔ P (9*(4701814804 + 4831838208*m) - 1) := by
  have hB : Bottom (4701814804 + 4831838208*m) := Or.inl ((mod_fact 4701814804 4831838208 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (4701814804 + 4831838208*m) ↔ P (4654262 + 4782969*m) := form_run hp 4701814804 29 12 4654262 2 4831838208 4782969 m r221.1 r221.2 (by norm_num) (by norm_num)
  have s9 : P (42316333235 + 43486543872*m) ↔ P (125665040 + 129140163*m) := form_run hp 42316333235 29 13 125665040 4 43486543872 129140163 m r222.1 r222.2 (by norm_num) (by norm_num)
  have q1 : P (2231525908 + 2293235712*m) ↔ P (20083733171 + 20639121408*m) := by
    rw [← nine 2231525908 2293235712 20083733171 20639121408 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 2231525908 2293235712 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 2231525908 2293235712 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (2231525908 + 2293235712*m) ↔ P (4654262 + 4782969*m) := form_run hp 2231525908 20 7 4654262 7 2293235712 4782969 m r223.1 r223.2 (by norm_num) (by norm_num)
  have up1 : P (20083733171 + 20639121408*m) ↔ P (1130985605 + 1162261467*m) := form_run hp 20083733171 20 10 1130985605 9 20639121408 1162261467 m r224.1 r224.2 (by norm_num) (by norm_num)
  have t1 : P (4654262 + 4782969*m) ↔ P (1130985605 + 1162261467*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (991789291 + 1019215872*m) ↔ P (8926103618 + 9172942848*m) := by
    rw [← nine 991789291 1019215872 8926103618 9172942848 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 991789291 1019215872 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 991789291 1019215872 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (991789291 + 1019215872*m) ↔ P (41888357 + 43046721*m) := form_run hp 991789291 22 11 41888357 5 1019215872 43046721 m r225.1 r225.2 (by norm_num) (by norm_num)
  have up2 : P (8926103618 + 9172942848*m) ↔ P (1130985605 + 1162261467*m) := form_run hp 8926103618 22 12 1130985605 7 9172942848 1162261467 m r226.1 r226.2 (by norm_num) (by norm_num)
  have t2 : P (1130985605 + 1162261467*m) ↔ P (41888357 + 43046721*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (1983578644 + 2038431744*m) ↔ P (17852207795 + 18345885696*m) := by
    rw [← nine 1983578644 2038431744 17852207795 18345885696 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1983578644 2038431744 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1983578644 2038431744 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (1983578644 + 2038431744*m) ↔ P (41888360 + 43046721*m) := form_run hp 1983578644 23 11 41888360 5 2038431744 43046721 m r227.1 r227.2 (by norm_num) (by norm_num)
  have up3 : P (17852207795 + 18345885696*m) ↔ P (41888357 + 43046721*m) := form_run hp 17852207795 23 9 41888357 7 18345885696 43046721 m r228.1 r228.2 (by norm_num) (by norm_num)
  have t3 : P (41888357 + 43046721*m) ↔ P (41888360 + 43046721*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (73465876 + 75497472*m) ↔ P (661192883 + 679477248*m) := by
    rw [← nine 73465876 75497472 661192883 679477248 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 73465876 75497472 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 73465876 75497472 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (73465876 + 75497472*m) ↔ P (172381 + 177147*m) := form_run hp 73465876 23 9 172381 2 75497472 177147 m r229.1 r229.2 (by norm_num) (by norm_num)
  have up4 : P (661192883 + 679477248*m) ↔ P (41888360 + 43046721*m) := form_run hp 661192883 23 12 41888360 4 679477248 43046721 m r230.1 r230.2 (by norm_num) (by norm_num)
  have t4 : P (41888360 + 43046721*m) ↔ P (172381 + 177147*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (15496660 + 15925248*m) ↔ P (139469939 + 143327232*m) := by
    rw [← nine 15496660 15925248 139469939 143327232 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 15496660 15925248 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 15496660 15925248 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (15496660 + 15925248*m) ↔ P (172381 + 177147*m) := form_run hp 15496660 16 6 172381 5 15925248 177147 m r231.1 r231.2 (by norm_num) (by norm_num)
  have up5 : P (139469939 + 143327232*m) ↔ P (125664686 + 129140163*m) := form_run hp 139469939 16 10 125664686 7 143327232 129140163 m r232.1 r232.2 (by norm_num) (by norm_num)
  have t5 : P (172381 + 177147*m) ↔ P (125664686 + 129140163*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (16548436 + 17006112*m) ↔ P (148935923 + 153055008*m) := by
    rw [← nine 16548436 17006112 148935923 153055008 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 16548436 17006112 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 16548436 17006112 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (16548436 + 17006112*m) ↔ P (1551416 + 1594323*m) := form_run hp 16548436 5 1 1551416 12 17006112 1594323 m r233.1 r233.2 (by norm_num) (by norm_num)
  have up6 : P (148935923 + 153055008*m) ↔ P (125664686 + 129140163*m) := form_run hp 148935923 5 3 125664686 14 153055008 129140163 m r234.1 r234.2 (by norm_num) (by norm_num)
  have t6 : P (125664686 + 129140163*m) ↔ P (1551416 + 1594323*m) := up6.symm.trans (q6.symm.trans lo6)
  have q7 : P (69734971 + 71663616*m) ↔ P (627614738 + 644972544*m) := by
    rw [← nine 69734971 71663616 627614738 644972544 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 69734971 71663616 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 69734971 71663616 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (69734971 + 71663616*m) ↔ P (1551416 + 1594323*m) := form_run hp 69734971 15 6 1551416 7 71663616 1594323 m r235.1 r235.2 (by norm_num) (by norm_num)
  have up7 : P (627614738 + 644972544*m) ↔ P (13962743 + 14348907*m) := form_run hp 627614738 15 6 13962743 9 644972544 14348907 m r236.1 r236.2 (by norm_num) (by norm_num)
  have t7 : P (1551416 + 1594323*m) ↔ P (13962743 + 14348907*m) := lo7.symm.trans (q7.trans up7)
  have q8 : P (1225810 + 1259712*m) ↔ P (11032289 + 11337408*m) := by
    rw [← nine 1225810 1259712 11032289 11337408 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 1225810 1259712 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1225810 1259712 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo8 : P (1225810 + 1259712*m) ↔ P (1551419 + 1594323*m) := form_run hp 1225810 6 4 1551419 9 1259712 1594323 m r237.1 r237.2 (by norm_num) (by norm_num)
  have up8 : P (11032289 + 11337408*m) ↔ P (13962743 + 14348907*m) := form_run hp 11032289 6 4 13962743 11 11337408 14348907 m r238.1 r238.2 (by norm_num) (by norm_num)
  have t8 : P (13962743 + 14348907*m) ↔ P (1551419 + 1594323*m) := up8.symm.trans (q8.symm.trans lo8)
  have q9 : P (46490059 + 47775744*m) ↔ P (418410530 + 429981696*m) := by
    rw [← nine 46490059 47775744 418410530 429981696 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 46490059 47775744 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 46490059 47775744 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo9 : P (46490059 + 47775744*m) ↔ P (13962770 + 14348907*m) := form_run hp 46490059 16 9 13962770 6 47775744 14348907 m r239.1 r239.2 (by norm_num) (by norm_num)
  have up9 : P (418410530 + 429981696*m) ↔ P (1551419 + 1594323*m) := form_run hp 418410530 16 5 1551419 8 429981696 1594323 m r240.1 r240.2 (by norm_num) (by norm_num)
  have t9 : P (1551419 + 1594323*m) ↔ P (13962770 + 14348907*m) := up9.symm.trans (q9.symm.trans lo9)
  have q10 : P (440794738 + 452984832*m) ↔ P (3967152641 + 4076863488*m) := by
    rw [← nine 440794738 452984832 3967152641 4076863488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 440794738 452984832 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 440794738 452984832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo10 : P (440794738 + 452984832*m) ↔ P (4654259 + 4782969*m) := form_run hp 440794738 24 11 4654259 3 452984832 4782969 m r241.1 r241.2 (by norm_num) (by norm_num)
  have up10 : P (3967152641 + 4076863488*m) ↔ P (13962770 + 14348907*m) := form_run hp 3967152641 24 10 13962770 5 4076863488 14348907 m r242.1 r242.2 (by norm_num) (by norm_num)
  have t10 : P (13962770 + 14348907*m) ↔ P (4654259 + 4782969*m) := up10.symm.trans (q10.symm.trans lo10)
  have q11 : P (123973588 + 127401984*m) ↔ P (1115762291 + 1146617856*m) := by
    rw [← nine 123973588 127401984 1115762291 1146617856 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 123973588 127401984 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 123973588 127401984 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo11 : P (123973588 + 127401984*m) ↔ P (4654261 + 4782969*m) := form_run hp 123973588 19 9 4654261 5 127401984 4782969 m r243.1 r243.2 (by norm_num) (by norm_num)
  have up11 : P (1115762291 + 1146617856*m) ↔ P (4654259 + 4782969*m) := form_run hp 1115762291 19 7 4654259 7 1146617856 4782969 m r244.1 r244.2 (by norm_num) (by norm_num)
  have t11 : P (4654259 + 4782969*m) ↔ P (4654261 + 4782969*m) := up11.symm.trans (q11.symm.trans lo11)
  have q12 : P (4701814795 + 4831838208*m) ↔ P (42316333154 + 43486543872*m) := by
    rw [← nine 4701814795 4831838208 42316333154 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 4701814795 4831838208 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 4701814795 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo12 : P (4701814795 + 4831838208*m) ↔ P (4654261 + 4782969*m) := form_run hp 4701814795 29 12 4654261 2 4831838208 4782969 m r245.1 r245.2 (by norm_num) (by norm_num)
  have up12 : P (42316333154 + 43486543872*m) ↔ P (125665040 + 129140163*m) := form_run hp 42316333154 29 13 125665040 4 43486543872 129140163 m r246.1 r246.2 (by norm_num) (by norm_num)
  have t12 : P (4654261 + 4782969*m) ↔ P (125665040 + 129140163*m) := lo12.symm.trans (q12.trans up12)
  rw [nine 4701814804 4831838208 42316333235 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (t8.trans (t9.trans (t10.trans (t11.trans (t12.trans (s9.symm)))))))))))))
end c1152_1121

/-! ### Class n = 41 mod 2304  (B = 171966484 + 9663676416 m), 2 helpers -/
namespace c2304_41
theorem r247 : shortcutStep^[30] 171966484 = 85114 ∧ oddc 30 171966484 = 12 := by decide
theorem r248 : shortcutStep^[30] 1547698355 = 255341 ∧ oddc 30 1547698355 = 11 := by decide
theorem r249 : shortcutStep^[20] 13602772 = 85114 ∧ oddc 20 13602772 = 8 := by decide
theorem r250 : shortcutStep^[20] 122424947 = 62047619 ∧ oddc 20 122424947 = 12 := by decide
theorem r251 : shortcutStep^[30] 171965908 = 255341 ∧ oddc 30 171965908 = 13 := by decide
theorem r252 : shortcutStep^[30] 1547693171 = 62047619 ∧ oddc 30 1547693171 = 16 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (171966484 + 9663676416*m)) :
    P (171966484 + 9663676416*m) ↔ P (9*(171966484 + 9663676416*m) - 1) := by
  have hB : Bottom (171966484 + 9663676416*m) := Or.inl ((mod_fact 171966484 9663676416 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (171966484 + 9663676416*m) ↔ P (85114 + 4782969*m) := form_run hp 171966484 30 12 85114 2 9663676416 4782969 m r247.1 r247.2 (by norm_num) (by norm_num)
  have s9 : P (1547698355 + 86973087744*m) ↔ P (255341 + 14348907*m) := form_run hp 1547698355 30 11 255341 4 86973087744 14348907 m r248.1 r248.2 (by norm_num) (by norm_num)
  have q1 : P (13602772 + 764411904*m) ↔ P (122424947 + 6879707136*m) := by
    rw [← nine 13602772 764411904 122424947 6879707136 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 13602772 764411904 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 13602772 764411904 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (13602772 + 764411904*m) ↔ P (85114 + 4782969*m) := form_run hp 13602772 20 8 85114 6 764411904 4782969 m r249.1 r249.2 (by norm_num) (by norm_num)
  have up1 : P (122424947 + 6879707136*m) ↔ P (62047619 + 3486784401*m) := form_run hp 122424947 20 12 62047619 8 6879707136 3486784401 m r250.1 r250.2 (by norm_num) (by norm_num)
  have t1 : P (85114 + 4782969*m) ↔ P (62047619 + 3486784401*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (171965908 + 9663676416*m) ↔ P (1547693171 + 86973087744*m) := by
    rw [← nine 171965908 9663676416 1547693171 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 171965908 9663676416 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 171965908 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (171965908 + 9663676416*m) ↔ P (255341 + 14348907*m) := form_run hp 171965908 30 13 255341 2 9663676416 14348907 m r251.1 r251.2 (by norm_num) (by norm_num)
  have up2 : P (1547693171 + 86973087744*m) ↔ P (62047619 + 3486784401*m) := form_run hp 1547693171 30 16 62047619 4 86973087744 3486784401 m r252.1 r252.2 (by norm_num) (by norm_num)
  have t2 : P (62047619 + 3486784401*m) ↔ P (255341 + 14348907*m) := up2.symm.trans (q2.symm.trans lo2)
  rw [nine 171966484 9663676416 1547698355 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c2304_41

/-! ### Class n = 167 mod 2304  (B = 700448788 + 9663676416 m), 4 helpers -/
namespace c2304_167
theorem r253 : shortcutStep^[30] 700448788 = 1040048 ∧ oddc 30 700448788 = 13 := by decide
theorem r254 : shortcutStep^[30] 6304039091 = 28081262 ∧ oddc 30 6304039091 = 14 := by decide
theorem r255 : shortcutStep^[27] 262668619 = 1040050 ∧ oddc 27 262668619 = 12 := by decide
theorem r256 : shortcutStep^[27] 2364017570 = 1040048 ∧ oddc 27 2364017570 = 10 := by decide
theorem r257 : shortcutStep^[21] 110813428 = 1040050 ∧ oddc 21 110813428 = 9 := by decide
theorem r258 : shortcutStep^[21] 997320851 = 84243968 ∧ oddc 21 997320851 = 11 := by decide
theorem r259 : shortcutStep^[11] 8765515 = 115561 ∧ oddc 11 8765515 = 3 := by decide
theorem r260 : shortcutStep^[11] 78889634 = 84243968 ∧ oddc 11 78889634 = 7 := by decide
theorem r261 : shortcutStep^[30] 700448779 = 115561 ∧ oddc 30 700448779 = 11 := by decide
theorem r262 : shortcutStep^[30] 6304039010 = 28081262 ∧ oddc 30 6304039010 = 14 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (700448788 + 9663676416*m)) :
    P (700448788 + 9663676416*m) ↔ P (9*(700448788 + 9663676416*m) - 1) := by
  have hB : Bottom (700448788 + 9663676416*m) := Or.inl ((mod_fact 700448788 9663676416 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (700448788 + 9663676416*m) ↔ P (1040048 + 14348907*m) := form_run hp 700448788 30 13 1040048 2 9663676416 14348907 m r253.1 r253.2 (by norm_num) (by norm_num)
  have s9 : P (6304039091 + 86973087744*m) ↔ P (28081262 + 387420489*m) := form_run hp 6304039091 30 14 28081262 4 86973087744 387420489 m r254.1 r254.2 (by norm_num) (by norm_num)
  have q1 : P (262668619 + 3623878656*m) ↔ P (2364017570 + 32614907904*m) := by
    rw [← nine 262668619 3623878656 2364017570 32614907904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 262668619 3623878656 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 262668619 3623878656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (262668619 + 3623878656*m) ↔ P (1040050 + 14348907*m) := form_run hp 262668619 27 12 1040050 3 3623878656 14348907 m r255.1 r255.2 (by norm_num) (by norm_num)
  have up1 : P (2364017570 + 32614907904*m) ↔ P (1040048 + 14348907*m) := form_run hp 2364017570 27 10 1040048 5 32614907904 14348907 m r256.1 r256.2 (by norm_num) (by norm_num)
  have t1 : P (1040048 + 14348907*m) ↔ P (1040050 + 14348907*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (110813428 + 1528823808*m) ↔ P (997320851 + 13759414272*m) := by
    rw [← nine 110813428 1528823808 997320851 13759414272 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 110813428 1528823808 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 110813428 1528823808 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (110813428 + 1528823808*m) ↔ P (1040050 + 14348907*m) := form_run hp 110813428 21 9 1040050 6 1528823808 14348907 m r257.1 r257.2 (by norm_num) (by norm_num)
  have up2 : P (997320851 + 13759414272*m) ↔ P (84243968 + 1162261467*m) := form_run hp 997320851 21 11 84243968 8 13759414272 1162261467 m r258.1 r258.2 (by norm_num) (by norm_num)
  have t2 : P (1040050 + 14348907*m) ↔ P (84243968 + 1162261467*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (8765515 + 120932352*m) ↔ P (78889634 + 1088391168*m) := by
    rw [← nine 8765515 120932352 78889634 1088391168 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 8765515 120932352 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 8765515 120932352 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (8765515 + 120932352*m) ↔ P (115561 + 1594323*m) := form_run hp 8765515 11 3 115561 10 120932352 1594323 m r259.1 r259.2 (by norm_num) (by norm_num)
  have up3 : P (78889634 + 1088391168*m) ↔ P (84243968 + 1162261467*m) := form_run hp 78889634 11 7 84243968 12 1088391168 1162261467 m r260.1 r260.2 (by norm_num) (by norm_num)
  have t3 : P (84243968 + 1162261467*m) ↔ P (115561 + 1594323*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (700448779 + 9663676416*m) ↔ P (6304039010 + 86973087744*m) := by
    rw [← nine 700448779 9663676416 6304039010 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 700448779 9663676416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 700448779 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (700448779 + 9663676416*m) ↔ P (115561 + 1594323*m) := form_run hp 700448779 30 11 115561 2 9663676416 1594323 m r261.1 r261.2 (by norm_num) (by norm_num)
  have up4 : P (6304039010 + 86973087744*m) ↔ P (28081262 + 387420489*m) := form_run hp 6304039010 30 14 28081262 4 86973087744 387420489 m r262.1 r262.2 (by norm_num) (by norm_num)
  have t4 : P (115561 + 1594323*m) ↔ P (28081262 + 387420489*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 700448788 9663676416 6304039091 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c2304_167

/-! ### Class n = 185 mod 2304  (B = 775946260 + 9663676416 m), 2 helpers -/
namespace c2304_185
theorem r263 : shortcutStep^[30] 775946260 = 384050 ∧ oddc 30 775946260 = 12 := by decide
theorem r264 : shortcutStep^[30] 6983516339 = 3456443 ∧ oddc 30 6983516339 = 12 := by decide
theorem r265 : shortcutStep^[21] 40918996 = 384050 ∧ oddc 21 40918996 = 9 := by decide
theorem r266 : shortcutStep^[21] 368270963 = 384049 ∧ oddc 21 368270963 = 7 := by decide
theorem r267 : shortcutStep^[27] 290979604 = 3456443 ∧ oddc 27 290979604 = 13 := by decide
theorem r268 : shortcutStep^[27] 2618816435 = 384049 ∧ oddc 27 2618816435 = 9 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (775946260 + 9663676416*m)) :
    P (775946260 + 9663676416*m) ↔ P (9*(775946260 + 9663676416*m) - 1) := by
  have hB : Bottom (775946260 + 9663676416*m) := Or.inl ((mod_fact 775946260 9663676416 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (775946260 + 9663676416*m) ↔ P (384050 + 4782969*m) := form_run hp 775946260 30 12 384050 2 9663676416 4782969 m r263.1 r263.2 (by norm_num) (by norm_num)
  have s9 : P (6983516339 + 86973087744*m) ↔ P (3456443 + 43046721*m) := form_run hp 6983516339 30 12 3456443 4 86973087744 43046721 m r264.1 r264.2 (by norm_num) (by norm_num)
  have q1 : P (40918996 + 509607936*m) ↔ P (368270963 + 4586471424*m) := by
    rw [← nine 40918996 509607936 368270963 4586471424 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 40918996 509607936 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 40918996 509607936 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (40918996 + 509607936*m) ↔ P (384050 + 4782969*m) := form_run hp 40918996 21 9 384050 5 509607936 4782969 m r265.1 r265.2 (by norm_num) (by norm_num)
  have up1 : P (368270963 + 4586471424*m) ↔ P (384049 + 4782969*m) := form_run hp 368270963 21 7 384049 7 4586471424 4782969 m r266.1 r266.2 (by norm_num) (by norm_num)
  have t1 : P (384050 + 4782969*m) ↔ P (384049 + 4782969*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (290979604 + 3623878656*m) ↔ P (2618816435 + 32614907904*m) := by
    rw [← nine 290979604 3623878656 2618816435 32614907904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 290979604 3623878656 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 290979604 3623878656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (290979604 + 3623878656*m) ↔ P (3456443 + 43046721*m) := form_run hp 290979604 27 13 3456443 3 3623878656 43046721 m r267.1 r267.2 (by norm_num) (by norm_num)
  have up2 : P (2618816435 + 32614907904*m) ↔ P (384049 + 4782969*m) := form_run hp 2618816435 27 9 384049 5 32614907904 4782969 m r268.1 r268.2 (by norm_num) (by norm_num)
  have t2 : P (384049 + 4782969*m) ↔ P (3456443 + 43046721*m) := up2.symm.trans (q2.symm.trans lo2)
  rw [nine 775946260 9663676416 6983516339 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c2304_185

/-! ### Class n = 329 mod 2304  (B = 1379926036 + 9663676416 m), 11 helpers -/
namespace c2304_329
theorem r269 : shortcutStep^[30] 1379926036 = 6146867 ∧ oddc 30 1379926036 = 14 := by decide
theorem r270 : shortcutStep^[30] 12419334323 = 6146864 ∧ oddc 30 12419334323 = 12 := by decide
theorem r271 : shortcutStep^[26] 86245426 = 6146873 ∧ oddc 26 86245426 = 14 := by decide
theorem r272 : shortcutStep^[26] 776208833 = 6146867 ∧ oddc 26 776208833 = 12 := by decide
theorem r273 : shortcutStep^[29] 689963275 = 6146873 ∧ oddc 29 689963275 = 14 := by decide
theorem r274 : shortcutStep^[29] 6209669474 = 497896064 ∧ oddc 29 6209669474 = 16 := by decide
theorem r275 : shortcutStep^[13] 207222706 = 682985 ∧ oddc 13 207222706 = 3 := by decide
theorem r276 : shortcutStep^[13] 1865004353 = 497896064 ∧ oddc 13 1865004353 = 7 := by decide
theorem r277 : shortcutStep^[29] 689963122 = 682985 ∧ oddc 29 689963122 = 12 := by decide
theorem r278 : shortcutStep^[29] 6209668097 = 55321775 ∧ oddc 29 6209668097 = 14 := by decide
theorem r279 : shortcutStep^[29] 689963131 = 55321775 ∧ oddc 29 689963131 = 16 := by decide
theorem r280 : shortcutStep^[29] 6209668178 = 1493687861 ∧ oddc 29 6209668178 = 17 := by decide
theorem r281 : shortcutStep^[5] 196699636 = 18440591 ∧ oddc 5 196699636 = 1 := by decide
theorem r282 : shortcutStep^[5] 1770296723 = 1493687861 ∧ oddc 5 1770296723 = 3 := by decide
theorem r283 : shortcutStep^[9] 349688242 = 18440591 ∧ oddc 9 349688242 = 3 := by decide
theorem r284 : shortcutStep^[9] 3147194177 = 165965318 ∧ oddc 9 3147194177 = 3 := by decide
theorem r285 : shortcutStep^[7] 87422059 = 165965318 ∧ oddc 7 87422059 = 5 := by decide
theorem r286 : shortcutStep^[7] 786798530 = 497895947 ∧ oddc 7 786798530 = 4 := by decide
theorem r287 : shortcutStep^[16] 552593755 = 55321772 ∧ oddc 16 552593755 = 8 := by decide
theorem r288 : shortcutStep^[16] 4973343794 = 497895947 ∧ oddc 16 4973343794 = 8 := by decide
theorem r289 : shortcutStep^[27] 172490779 = 55321772 ∧ oddc 27 172490779 = 16 := by decide
theorem r290 : shortcutStep^[27] 1552417010 = 1493687830 ∧ oddc 27 1552417010 = 17 := by decide
theorem r291 : shortcutStep^[24] 582156379 = 1493687830 ∧ oddc 24 582156379 = 16 := by decide
theorem r292 : shortcutStep^[24] 5239407410 = 6146864 ∧ oddc 24 5239407410 = 9 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (1379926036 + 9663676416*m)) :
    P (1379926036 + 9663676416*m) ↔ P (9*(1379926036 + 9663676416*m) - 1) := by
  have hB : Bottom (1379926036 + 9663676416*m) := Or.inl ((mod_fact 1379926036 9663676416 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (1379926036 + 9663676416*m) ↔ P (6146867 + 43046721*m) := form_run hp 1379926036 30 14 6146867 2 9663676416 43046721 m r269.1 r269.2 (by norm_num) (by norm_num)
  have s9 : P (12419334323 + 86973087744*m) ↔ P (6146864 + 43046721*m) := form_run hp 12419334323 30 12 6146864 4 86973087744 43046721 m r270.1 r270.2 (by norm_num) (by norm_num)
  have q1 : P (86245426 + 603979776*m) ↔ P (776208833 + 5435817984*m) := by
    rw [← nine 86245426 603979776 776208833 5435817984 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 86245426 603979776 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 86245426 603979776 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (86245426 + 603979776*m) ↔ P (6146873 + 43046721*m) := form_run hp 86245426 26 14 6146873 2 603979776 43046721 m r271.1 r271.2 (by norm_num) (by norm_num)
  have up1 : P (776208833 + 5435817984*m) ↔ P (6146867 + 43046721*m) := form_run hp 776208833 26 12 6146867 4 5435817984 43046721 m r272.1 r272.2 (by norm_num) (by norm_num)
  have t1 : P (6146867 + 43046721*m) ↔ P (6146873 + 43046721*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (689963275 + 4831838208*m) ↔ P (6209669474 + 43486543872*m) := by
    rw [← nine 689963275 4831838208 6209669474 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 689963275 4831838208 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 689963275 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (689963275 + 4831838208*m) ↔ P (6146873 + 43046721*m) := form_run hp 689963275 29 14 6146873 2 4831838208 43046721 m r273.1 r273.2 (by norm_num) (by norm_num)
  have up2 : P (6209669474 + 43486543872*m) ↔ P (497896064 + 3486784401*m) := form_run hp 6209669474 29 16 497896064 4 43486543872 3486784401 m r274.1 r274.2 (by norm_num) (by norm_num)
  have t2 : P (6146873 + 43046721*m) ↔ P (497896064 + 3486784401*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (207222706 + 1451188224*m) ↔ P (1865004353 + 13060694016*m) := by
    rw [← nine 207222706 1451188224 1865004353 13060694016 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 207222706 1451188224 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 207222706 1451188224 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (207222706 + 1451188224*m) ↔ P (682985 + 4782969*m) := form_run hp 207222706 13 3 682985 11 1451188224 4782969 m r275.1 r275.2 (by norm_num) (by norm_num)
  have up3 : P (1865004353 + 13060694016*m) ↔ P (497896064 + 3486784401*m) := form_run hp 1865004353 13 7 497896064 13 13060694016 3486784401 m r276.1 r276.2 (by norm_num) (by norm_num)
  have t3 : P (497896064 + 3486784401*m) ↔ P (682985 + 4782969*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (689963122 + 4831838208*m) ↔ P (6209668097 + 43486543872*m) := by
    rw [← nine 689963122 4831838208 6209668097 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 689963122 4831838208 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 689963122 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (689963122 + 4831838208*m) ↔ P (682985 + 4782969*m) := form_run hp 689963122 29 12 682985 2 4831838208 4782969 m r277.1 r277.2 (by norm_num) (by norm_num)
  have up4 : P (6209668097 + 43486543872*m) ↔ P (55321775 + 387420489*m) := form_run hp 6209668097 29 14 55321775 4 43486543872 387420489 m r278.1 r278.2 (by norm_num) (by norm_num)
  have t4 : P (682985 + 4782969*m) ↔ P (55321775 + 387420489*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (689963131 + 4831838208*m) ↔ P (6209668178 + 43486543872*m) := by
    rw [← nine 689963131 4831838208 6209668178 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 689963131 4831838208 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 689963131 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (689963131 + 4831838208*m) ↔ P (55321775 + 387420489*m) := form_run hp 689963131 29 16 55321775 2 4831838208 387420489 m r279.1 r279.2 (by norm_num) (by norm_num)
  have up5 : P (6209668178 + 43486543872*m) ↔ P (1493687861 + 10460353203*m) := form_run hp 6209668178 29 17 1493687861 4 43486543872 10460353203 m r280.1 r280.2 (by norm_num) (by norm_num)
  have t5 : P (55321775 + 387420489*m) ↔ P (1493687861 + 10460353203*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (196699636 + 1377495072*m) ↔ P (1770296723 + 12397455648*m) := by
    rw [← nine 196699636 1377495072 1770296723 12397455648 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 196699636 1377495072 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 196699636 1377495072 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (196699636 + 1377495072*m) ↔ P (18440591 + 129140163*m) := form_run hp 196699636 5 1 18440591 16 1377495072 129140163 m r281.1 r281.2 (by norm_num) (by norm_num)
  have up6 : P (1770296723 + 12397455648*m) ↔ P (1493687861 + 10460353203*m) := form_run hp 1770296723 5 3 1493687861 18 12397455648 10460353203 m r282.1 r282.2 (by norm_num) (by norm_num)
  have t6 : P (1493687861 + 10460353203*m) ↔ P (18440591 + 129140163*m) := up6.symm.trans (q6.symm.trans lo6)
  have q7 : P (349688242 + 2448880128*m) ↔ P (3147194177 + 22039921152*m) := by
    rw [← nine 349688242 2448880128 3147194177 22039921152 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 349688242 2448880128 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 349688242 2448880128 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (349688242 + 2448880128*m) ↔ P (18440591 + 129140163*m) := form_run hp 349688242 9 3 18440591 14 2448880128 129140163 m r283.1 r283.2 (by norm_num) (by norm_num)
  have up7 : P (3147194177 + 22039921152*m) ↔ P (165965318 + 1162261467*m) := form_run hp 3147194177 9 3 165965318 16 22039921152 1162261467 m r284.1 r284.2 (by norm_num) (by norm_num)
  have t7 : P (18440591 + 129140163*m) ↔ P (165965318 + 1162261467*m) := lo7.symm.trans (q7.trans up7)
  have q8 : P (87422059 + 612220032*m) ↔ P (786798530 + 5509980288*m) := by
    rw [← nine 87422059 612220032 786798530 5509980288 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 87422059 612220032 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 87422059 612220032 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo8 : P (87422059 + 612220032*m) ↔ P (165965318 + 1162261467*m) := form_run hp 87422059 7 5 165965318 14 612220032 1162261467 m r285.1 r285.2 (by norm_num) (by norm_num)
  have up8 : P (786798530 + 5509980288*m) ↔ P (497895947 + 3486784401*m) := form_run hp 786798530 7 4 497895947 16 5509980288 3486784401 m r286.1 r286.2 (by norm_num) (by norm_num)
  have t8 : P (165965318 + 1162261467*m) ↔ P (497895947 + 3486784401*m) := lo8.symm.trans (q8.trans up8)
  have q9 : P (552593755 + 3869835264*m) ↔ P (4973343794 + 34828517376*m) := by
    rw [← nine 552593755 3869835264 4973343794 34828517376 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 552593755 3869835264 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 552593755 3869835264 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo9 : P (552593755 + 3869835264*m) ↔ P (55321772 + 387420489*m) := form_run hp 552593755 16 8 55321772 10 3869835264 387420489 m r287.1 r287.2 (by norm_num) (by norm_num)
  have up9 : P (4973343794 + 34828517376*m) ↔ P (497895947 + 3486784401*m) := form_run hp 4973343794 16 8 497895947 12 34828517376 3486784401 m r288.1 r288.2 (by norm_num) (by norm_num)
  have t9 : P (497895947 + 3486784401*m) ↔ P (55321772 + 387420489*m) := up9.symm.trans (q9.symm.trans lo9)
  have q10 : P (172490779 + 1207959552*m) ↔ P (1552417010 + 10871635968*m) := by
    rw [← nine 172490779 1207959552 1552417010 10871635968 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 172490779 1207959552 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 172490779 1207959552 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo10 : P (172490779 + 1207959552*m) ↔ P (55321772 + 387420489*m) := form_run hp 172490779 27 16 55321772 2 1207959552 387420489 m r289.1 r289.2 (by norm_num) (by norm_num)
  have up10 : P (1552417010 + 10871635968*m) ↔ P (1493687830 + 10460353203*m) := form_run hp 1552417010 27 17 1493687830 4 10871635968 10460353203 m r290.1 r290.2 (by norm_num) (by norm_num)
  have t10 : P (55321772 + 387420489*m) ↔ P (1493687830 + 10460353203*m) := lo10.symm.trans (q10.trans up10)
  have q11 : P (582156379 + 4076863488*m) ↔ P (5239407410 + 36691771392*m) := by
    rw [← nine 582156379 4076863488 5239407410 36691771392 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 582156379 4076863488 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 582156379 4076863488 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo11 : P (582156379 + 4076863488*m) ↔ P (1493687830 + 10460353203*m) := form_run hp 582156379 24 16 1493687830 5 4076863488 10460353203 m r291.1 r291.2 (by norm_num) (by norm_num)
  have up11 : P (5239407410 + 36691771392*m) ↔ P (6146864 + 43046721*m) := form_run hp 5239407410 24 9 6146864 7 36691771392 43046721 m r292.1 r292.2 (by norm_num) (by norm_num)
  have t11 : P (1493687830 + 10460353203*m) ↔ P (6146864 + 43046721*m) := lo11.symm.trans (q11.trans up11)
  rw [nine 1379926036 9663676416 12419334323 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (t8.trans (t9.trans (t10.trans (t11.trans (s9.symm))))))))))))
end c2304_329

/-! ### Class n = 401 mod 2304  (B = 1681915924 + 9663676416 m), 9 helpers -/
namespace c2304_401
theorem r293 : shortcutStep^[30] 1681915924 = 832454 ∧ oddc 30 1681915924 = 12 := by decide
theorem r294 : shortcutStep^[30] 15137243315 = 7492073 ∧ oddc 30 15137243315 = 12 := by decide
theorem r295 : shortcutStep^[29] 840958507 = 832454 ∧ oddc 29 840958507 = 12 := by decide
theorem r296 : shortcutStep^[29] 7568626562 = 67428698 ∧ oddc 29 7568626562 = 14 := by decide
theorem r297 : shortcutStep^[21] 798253588 = 2497360 ∧ oddc 21 798253588 = 8 := by decide
theorem r298 : shortcutStep^[21] 7184282291 = 67428698 ∧ oddc 21 7184282291 = 9 := by decide
theorem r299 : shortcutStep^[24] 26279956 = 30833 ∧ oddc 24 26279956 = 9 := by decide
theorem r300 : shortcutStep^[24] 236519603 = 2497360 ∧ oddc 24 236519603 = 11 := by decide
theorem r301 : shortcutStep^[25] 52559947 = 30833 ∧ oddc 25 52559947 = 9 := by decide
theorem r302 : shortcutStep^[25] 473039522 = 22476251 ∧ oddc 25 473039522 = 13 := by decide
theorem r303 : shortcutStep^[14] 56127250 = 7492084 ∧ oddc 14 56127250 = 7 := by decide
theorem r304 : shortcutStep^[14] 505145249 = 22476251 ∧ oddc 14 505145249 = 6 := by decide
theorem r305 : shortcutStep^[27] 210239794 = 92495 ∧ oddc 27 210239794 = 10 := by decide
theorem r306 : shortcutStep^[27] 1892158145 = 7492084 ∧ oddc 27 1892158145 = 12 := by decide
theorem r307 : shortcutStep^[22] 59129803 = 92495 ∧ oddc 22 59129803 = 8 := by decide
theorem r308 : shortcutStep^[22] 532168226 = 22476199 ∧ oddc 22 532168226 = 11 := by decide
theorem r309 : shortcutStep^[23] 13139956 = 2497358 ∧ oddc 23 13139956 = 13 := by decide
theorem r310 : shortcutStep^[23] 118259603 = 22476199 ∧ oddc 23 118259603 = 13 := by decide
theorem r311 : shortcutStep^[30] 1681915915 = 2497358 ∧ oddc 30 1681915915 = 13 := by decide
theorem r312 : shortcutStep^[30] 15137243234 = 7492073 ∧ oddc 30 15137243234 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (1681915924 + 9663676416*m)) :
    P (1681915924 + 9663676416*m) ↔ P (9*(1681915924 + 9663676416*m) - 1) := by
  have hB : Bottom (1681915924 + 9663676416*m) := Or.inl ((mod_fact 1681915924 9663676416 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (1681915924 + 9663676416*m) ↔ P (832454 + 4782969*m) := form_run hp 1681915924 30 12 832454 2 9663676416 4782969 m r293.1 r293.2 (by norm_num) (by norm_num)
  have s9 : P (15137243315 + 86973087744*m) ↔ P (7492073 + 43046721*m) := form_run hp 15137243315 30 12 7492073 4 86973087744 43046721 m r294.1 r294.2 (by norm_num) (by norm_num)
  have q1 : P (840958507 + 4831838208*m) ↔ P (7568626562 + 43486543872*m) := by
    rw [← nine 840958507 4831838208 7568626562 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 840958507 4831838208 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 840958507 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (840958507 + 4831838208*m) ↔ P (832454 + 4782969*m) := form_run hp 840958507 29 12 832454 2 4831838208 4782969 m r295.1 r295.2 (by norm_num) (by norm_num)
  have up1 : P (7568626562 + 43486543872*m) ↔ P (67428698 + 387420489*m) := form_run hp 7568626562 29 14 67428698 4 43486543872 387420489 m r296.1 r296.2 (by norm_num) (by norm_num)
  have t1 : P (832454 + 4782969*m) ↔ P (67428698 + 387420489*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (798253588 + 4586471424*m) ↔ P (7184282291 + 41278242816*m) := by
    rw [← nine 798253588 4586471424 7184282291 41278242816 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 798253588 4586471424 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 798253588 4586471424 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (798253588 + 4586471424*m) ↔ P (2497360 + 14348907*m) := form_run hp 798253588 21 8 2497360 7 4586471424 14348907 m r297.1 r297.2 (by norm_num) (by norm_num)
  have up2 : P (7184282291 + 41278242816*m) ↔ P (67428698 + 387420489*m) := form_run hp 7184282291 21 9 67428698 9 41278242816 387420489 m r298.1 r298.2 (by norm_num) (by norm_num)
  have t2 : P (67428698 + 387420489*m) ↔ P (2497360 + 14348907*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (26279956 + 150994944*m) ↔ P (236519603 + 1358954496*m) := by
    rw [← nine 26279956 150994944 236519603 1358954496 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 26279956 150994944 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 26279956 150994944 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (26279956 + 150994944*m) ↔ P (30833 + 177147*m) := form_run hp 26279956 24 9 30833 2 150994944 177147 m r299.1 r299.2 (by norm_num) (by norm_num)
  have up3 : P (236519603 + 1358954496*m) ↔ P (2497360 + 14348907*m) := form_run hp 236519603 24 11 2497360 4 1358954496 14348907 m r300.1 r300.2 (by norm_num) (by norm_num)
  have t3 : P (2497360 + 14348907*m) ↔ P (30833 + 177147*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (52559947 + 301989888*m) ↔ P (473039522 + 2717908992*m) := by
    rw [← nine 52559947 301989888 473039522 2717908992 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 52559947 301989888 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 52559947 301989888 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (52559947 + 301989888*m) ↔ P (30833 + 177147*m) := form_run hp 52559947 25 9 30833 2 301989888 177147 m r301.1 r301.2 (by norm_num) (by norm_num)
  have up4 : P (473039522 + 2717908992*m) ↔ P (22476251 + 129140163*m) := form_run hp 473039522 25 13 22476251 4 2717908992 129140163 m r302.1 r302.2 (by norm_num) (by norm_num)
  have t4 : P (30833 + 177147*m) ↔ P (22476251 + 129140163*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (56127250 + 322486272*m) ↔ P (505145249 + 2902376448*m) := by
    rw [← nine 56127250 322486272 505145249 2902376448 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 56127250 322486272 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 56127250 322486272 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (56127250 + 322486272*m) ↔ P (7492084 + 43046721*m) := form_run hp 56127250 14 7 7492084 9 322486272 43046721 m r303.1 r303.2 (by norm_num) (by norm_num)
  have up5 : P (505145249 + 2902376448*m) ↔ P (22476251 + 129140163*m) := form_run hp 505145249 14 6 22476251 11 2902376448 129140163 m r304.1 r304.2 (by norm_num) (by norm_num)
  have t5 : P (22476251 + 129140163*m) ↔ P (7492084 + 43046721*m) := up5.symm.trans (q5.symm.trans lo5)
  have q6 : P (210239794 + 1207959552*m) ↔ P (1892158145 + 10871635968*m) := by
    rw [← nine 210239794 1207959552 1892158145 10871635968 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 210239794 1207959552 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 210239794 1207959552 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (210239794 + 1207959552*m) ↔ P (92495 + 531441*m) := form_run hp 210239794 27 10 92495 2 1207959552 531441 m r305.1 r305.2 (by norm_num) (by norm_num)
  have up6 : P (1892158145 + 10871635968*m) ↔ P (7492084 + 43046721*m) := form_run hp 1892158145 27 12 7492084 4 10871635968 43046721 m r306.1 r306.2 (by norm_num) (by norm_num)
  have t6 : P (7492084 + 43046721*m) ↔ P (92495 + 531441*m) := up6.symm.trans (q6.symm.trans lo6)
  have q7 : P (59129803 + 339738624*m) ↔ P (532168226 + 3057647616*m) := by
    rw [← nine 59129803 339738624 532168226 3057647616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 59129803 339738624 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 59129803 339738624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (59129803 + 339738624*m) ↔ P (92495 + 531441*m) := form_run hp 59129803 22 8 92495 4 339738624 531441 m r307.1 r307.2 (by norm_num) (by norm_num)
  have up7 : P (532168226 + 3057647616*m) ↔ P (22476199 + 129140163*m) := form_run hp 532168226 22 11 22476199 6 3057647616 129140163 m r308.1 r308.2 (by norm_num) (by norm_num)
  have t7 : P (92495 + 531441*m) ↔ P (22476199 + 129140163*m) := lo7.symm.trans (q7.trans up7)
  have q8 : P (13139956 + 75497472*m) ↔ P (118259603 + 679477248*m) := by
    rw [← nine 13139956 75497472 118259603 679477248 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 13139956 75497472 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 13139956 75497472 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo8 : P (13139956 + 75497472*m) ↔ P (2497358 + 14348907*m) := form_run hp 13139956 23 13 2497358 2 75497472 14348907 m r309.1 r309.2 (by norm_num) (by norm_num)
  have up8 : P (118259603 + 679477248*m) ↔ P (22476199 + 129140163*m) := form_run hp 118259603 23 13 22476199 4 679477248 129140163 m r310.1 r310.2 (by norm_num) (by norm_num)
  have t8 : P (22476199 + 129140163*m) ↔ P (2497358 + 14348907*m) := up8.symm.trans (q8.symm.trans lo8)
  have q9 : P (1681915915 + 9663676416*m) ↔ P (15137243234 + 86973087744*m) := by
    rw [← nine 1681915915 9663676416 15137243234 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1681915915 9663676416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1681915915 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo9 : P (1681915915 + 9663676416*m) ↔ P (2497358 + 14348907*m) := form_run hp 1681915915 30 13 2497358 2 9663676416 14348907 m r311.1 r311.2 (by norm_num) (by norm_num)
  have up9 : P (15137243234 + 86973087744*m) ↔ P (7492073 + 43046721*m) := form_run hp 15137243234 30 12 7492073 4 86973087744 43046721 m r312.1 r312.2 (by norm_num) (by norm_num)
  have t9 : P (2497358 + 14348907*m) ↔ P (7492073 + 43046721*m) := lo9.symm.trans (q9.trans up9)
  rw [nine 1681915924 9663676416 15137243315 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (t8.trans (t9.trans (s9.symm))))))))))
end c2304_401

/-! ### Class n = 473 mod 2304  (B = 1983905812 + 9663676416 m), 7 helpers -/
namespace c2304_473
theorem r313 : shortcutStep^[30] 1983905812 = 8837288 ∧ oddc 30 1983905812 = 14 := by decide
theorem r314 : shortcutStep^[30] 17855152307 = 2945761 ∧ oddc 30 17855152307 = 11 := by decide
theorem r315 : shortcutStep^[21] 941580811 = 79535591 ∧ oddc 21 941580811 = 11 := by decide
theorem r316 : shortcutStep^[21] 8474227298 = 8837288 ∧ oddc 21 8474227298 = 7 := by decide
theorem r317 : shortcutStep^[29] 991953460 = 36368 ∧ oddc 29 991953460 = 9 := by decide
theorem r318 : shortcutStep^[29] 8927581139 = 79535591 ∧ oddc 29 8927581139 = 14 := by decide
theorem r319 : shortcutStep^[29] 991953172 = 36368 ∧ oddc 29 991953172 = 9 := by decide
theorem r320 : shortcutStep^[29] 8927578547 = 26511857 ∧ oddc 29 8927578547 = 13 := by decide
theorem r321 : shortcutStep^[18] 1059278194 = 79535573 ∧ oddc 18 1059278194 = 9 := by decide
theorem r322 : shortcutStep^[18] 9533503745 = 26511857 ∧ oddc 18 9533503745 = 6 := by decide
theorem r323 : shortcutStep^[8] 27930187 = 2945762 ∧ oddc 8 27930187 = 3 := by decide
theorem r324 : shortcutStep^[8] 251371682 = 79535573 ∧ oddc 8 251371682 = 4 := by decide
theorem r325 : shortcutStep^[29] 991953010 = 2945762 ∧ oddc 29 991953010 = 13 := by decide
theorem r326 : shortcutStep^[29] 8927577089 = 8837284 ∧ oddc 29 8927577089 = 12 := by decide
theorem r327 : shortcutStep^[30] 1983905803 = 8837284 ∧ oddc 30 1983905803 = 14 := by decide
theorem r328 : shortcutStep^[30] 17855152226 = 2945761 ∧ oddc 30 17855152226 = 11 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (1983905812 + 9663676416*m)) :
    P (1983905812 + 9663676416*m) ↔ P (9*(1983905812 + 9663676416*m) - 1) := by
  have hB : Bottom (1983905812 + 9663676416*m) := Or.inl ((mod_fact 1983905812 9663676416 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (1983905812 + 9663676416*m) ↔ P (8837288 + 43046721*m) := form_run hp 1983905812 30 14 8837288 2 9663676416 43046721 m r313.1 r313.2 (by norm_num) (by norm_num)
  have s9 : P (17855152307 + 86973087744*m) ↔ P (2945761 + 14348907*m) := form_run hp 17855152307 30 11 2945761 4 86973087744 14348907 m r314.1 r314.2 (by norm_num) (by norm_num)
  have q1 : P (941580811 + 4586471424*m) ↔ P (8474227298 + 41278242816*m) := by
    rw [← nine 941580811 4586471424 8474227298 41278242816 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 941580811 4586471424 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 941580811 4586471424 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (941580811 + 4586471424*m) ↔ P (79535591 + 387420489*m) := form_run hp 941580811 21 11 79535591 7 4586471424 387420489 m r315.1 r315.2 (by norm_num) (by norm_num)
  have up1 : P (8474227298 + 41278242816*m) ↔ P (8837288 + 43046721*m) := form_run hp 8474227298 21 7 8837288 9 41278242816 43046721 m r316.1 r316.2 (by norm_num) (by norm_num)
  have t1 : P (8837288 + 43046721*m) ↔ P (79535591 + 387420489*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (991953460 + 4831838208*m) ↔ P (8927581139 + 43486543872*m) := by
    rw [← nine 991953460 4831838208 8927581139 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 991953460 4831838208 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 991953460 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (991953460 + 4831838208*m) ↔ P (36368 + 177147*m) := form_run hp 991953460 29 9 36368 2 4831838208 177147 m r317.1 r317.2 (by norm_num) (by norm_num)
  have up2 : P (8927581139 + 43486543872*m) ↔ P (79535591 + 387420489*m) := form_run hp 8927581139 29 14 79535591 4 43486543872 387420489 m r318.1 r318.2 (by norm_num) (by norm_num)
  have t2 : P (79535591 + 387420489*m) ↔ P (36368 + 177147*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (991953172 + 4831838208*m) ↔ P (8927578547 + 43486543872*m) := by
    rw [← nine 991953172 4831838208 8927578547 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 991953172 4831838208 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 991953172 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (991953172 + 4831838208*m) ↔ P (36368 + 177147*m) := form_run hp 991953172 29 9 36368 2 4831838208 177147 m r319.1 r319.2 (by norm_num) (by norm_num)
  have up3 : P (8927578547 + 43486543872*m) ↔ P (26511857 + 129140163*m) := form_run hp 8927578547 29 13 26511857 4 43486543872 129140163 m r320.1 r320.2 (by norm_num) (by norm_num)
  have t3 : P (36368 + 177147*m) ↔ P (26511857 + 129140163*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (1059278194 + 5159780352*m) ↔ P (9533503745 + 46438023168*m) := by
    rw [← nine 1059278194 5159780352 9533503745 46438023168 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 1059278194 5159780352 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1059278194 5159780352 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (1059278194 + 5159780352*m) ↔ P (79535573 + 387420489*m) := form_run hp 1059278194 18 9 79535573 9 5159780352 387420489 m r321.1 r321.2 (by norm_num) (by norm_num)
  have up4 : P (9533503745 + 46438023168*m) ↔ P (26511857 + 129140163*m) := form_run hp 9533503745 18 6 26511857 11 46438023168 129140163 m r322.1 r322.2 (by norm_num) (by norm_num)
  have t4 : P (26511857 + 129140163*m) ↔ P (79535573 + 387420489*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (27930187 + 136048896*m) ↔ P (251371682 + 1224440064*m) := by
    rw [← nine 27930187 136048896 251371682 1224440064 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 27930187 136048896 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 27930187 136048896 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (27930187 + 136048896*m) ↔ P (2945762 + 14348907*m) := form_run hp 27930187 8 3 2945762 12 136048896 14348907 m r323.1 r323.2 (by norm_num) (by norm_num)
  have up5 : P (251371682 + 1224440064*m) ↔ P (79535573 + 387420489*m) := form_run hp 251371682 8 4 79535573 14 1224440064 387420489 m r324.1 r324.2 (by norm_num) (by norm_num)
  have t5 : P (79535573 + 387420489*m) ↔ P (2945762 + 14348907*m) := up5.symm.trans (q5.symm.trans lo5)
  have q6 : P (991953010 + 4831838208*m) ↔ P (8927577089 + 43486543872*m) := by
    rw [← nine 991953010 4831838208 8927577089 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 991953010 4831838208 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 991953010 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (991953010 + 4831838208*m) ↔ P (2945762 + 14348907*m) := form_run hp 991953010 29 13 2945762 2 4831838208 14348907 m r325.1 r325.2 (by norm_num) (by norm_num)
  have up6 : P (8927577089 + 43486543872*m) ↔ P (8837284 + 43046721*m) := form_run hp 8927577089 29 12 8837284 4 43486543872 43046721 m r326.1 r326.2 (by norm_num) (by norm_num)
  have t6 : P (2945762 + 14348907*m) ↔ P (8837284 + 43046721*m) := lo6.symm.trans (q6.trans up6)
  have q7 : P (1983905803 + 9663676416*m) ↔ P (17855152226 + 86973087744*m) := by
    rw [← nine 1983905803 9663676416 17855152226 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1983905803 9663676416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1983905803 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (1983905803 + 9663676416*m) ↔ P (8837284 + 43046721*m) := form_run hp 1983905803 30 14 8837284 2 9663676416 43046721 m r327.1 r327.2 (by norm_num) (by norm_num)
  have up7 : P (17855152226 + 86973087744*m) ↔ P (2945761 + 14348907*m) := form_run hp 17855152226 30 11 2945761 4 86973087744 14348907 m r328.1 r328.2 (by norm_num) (by norm_num)
  have t7 : P (8837284 + 43046721*m) ↔ P (2945761 + 14348907*m) := lo7.symm.trans (q7.trans up7)
  rw [nine 1983905812 9663676416 17855152307 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (s9.symm))))))))
end c2304_473

end CollatzConjecture.ThreeRow224Height20p3
