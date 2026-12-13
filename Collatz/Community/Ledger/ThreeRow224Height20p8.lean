import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 224 at the original Three wallet, exact height 20: class theorems, part 8 of 14

Generated chain certificates consumed by `ThreeRow224Height20.q224_height20`; see that file. -/

namespace CollatzConjecture.ThreeRow224Height20p8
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

/-! ### Class n = 3641 mod 9216  (B = 15271460884 + 38654705664 m), 6 helpers -/
namespace c9216_3641
theorem r755 : shortcutStep^[32] 15271460884 = 1889626 ∧ oddc 32 15271460884 = 12 := by decide
theorem r756 : shortcutStep^[32] 137443147955 = 153059681 ∧ oddc 32 137443147955 = 14 := by decide
theorem r757 : shortcutStep^[30] 11453595787 = 1377537131 ∧ oddc 30 11453595787 = 17 := by decide
theorem r758 : shortcutStep^[30] 103082362082 = 1889626 ∧ oddc 30 103082362082 = 9 := by decide
theorem r759 : shortcutStep^[18] 6115481947 = 12397834181 ∧ oddc 18 6115481947 = 12 := by decide
theorem r760 : shortcutStep^[18] 55039337522 = 1377537131 ∧ oddc 18 55039337522 = 8 := by decide
theorem r761 : shortcutStep^[29] 1908932635 = 12397834181 ∧ oddc 29 1908932635 = 20 := by decide
theorem r762 : shortcutStep^[29] 17180393714 = 1377537130 ∧ oddc 29 17180393714 = 16 := by decide
theorem r763 : shortcutStep^[8] 1451232532 = 51019894 ∧ oddc 8 1451232532 = 2 := by decide
theorem r764 : shortcutStep^[8] 13061092787 = 1377537130 ∧ oddc 8 13061092787 = 3 := by decide
theorem r765 : shortcutStep^[31] 7635730546 = 51019895 ∧ oddc 31 7635730546 = 15 := by decide
theorem r766 : shortcutStep^[31] 68721574913 = 51019894 ∧ oddc 31 68721574913 = 13 := by decide
theorem r767 : shortcutStep^[32] 15271460875 = 51019895 ∧ oddc 32 15271460875 = 15 := by decide
theorem r768 : shortcutStep^[32] 137443147874 = 153059681 ∧ oddc 32 137443147874 = 14 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (15271460884 + 38654705664*m)) :
    P (15271460884 + 38654705664*m) ↔ P (9*(15271460884 + 38654705664*m) - 1) := by
  have hB : Bottom (15271460884 + 38654705664*m) := Or.inl ((mod_fact 15271460884 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (15271460884 + 38654705664*m) ↔ P (1889626 + 4782969*m) := form_run hp 15271460884 32 12 1889626 2 38654705664 4782969 m r755.1 r755.2 (by norm_num) (by norm_num)
  have s9 : P (137443147955 + 347892350976*m) ↔ P (153059681 + 387420489*m) := form_run hp 137443147955 32 14 153059681 4 347892350976 387420489 m r756.1 r756.2 (by norm_num) (by norm_num)
  have q1 : P (11453595787 + 28991029248*m) ↔ P (103082362082 + 260919263232*m) := by
    rw [← nine 11453595787 28991029248 103082362082 260919263232 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 11453595787 28991029248 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 11453595787 28991029248 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (11453595787 + 28991029248*m) ↔ P (1377537131 + 3486784401*m) := form_run hp 11453595787 30 17 1377537131 3 28991029248 3486784401 m r757.1 r757.2 (by norm_num) (by norm_num)
  have up1 : P (103082362082 + 260919263232*m) ↔ P (1889626 + 4782969*m) := form_run hp 103082362082 30 9 1889626 5 260919263232 4782969 m r758.1 r758.2 (by norm_num) (by norm_num)
  have t1 : P (1889626 + 4782969*m) ↔ P (1377537131 + 3486784401*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (6115481947 + 15479341056*m) ↔ P (55039337522 + 139314069504*m) := by
    rw [← nine 6115481947 15479341056 55039337522 139314069504 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 6115481947 15479341056 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 6115481947 15479341056 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (6115481947 + 15479341056*m) ↔ P (12397834181 + 31381059609*m) := form_run hp 6115481947 18 12 12397834181 10 15479341056 31381059609 m r759.1 r759.2 (by norm_num) (by norm_num)
  have up2 : P (55039337522 + 139314069504*m) ↔ P (1377537131 + 3486784401*m) := form_run hp 55039337522 18 8 1377537131 12 139314069504 3486784401 m r760.1 r760.2 (by norm_num) (by norm_num)
  have t2 : P (1377537131 + 3486784401*m) ↔ P (12397834181 + 31381059609*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (1908932635 + 4831838208*m) ↔ P (17180393714 + 43486543872*m) := by
    rw [← nine 1908932635 4831838208 17180393714 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1908932635 4831838208 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1908932635 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (1908932635 + 4831838208*m) ↔ P (12397834181 + 31381059609*m) := form_run hp 1908932635 29 20 12397834181 2 4831838208 31381059609 m r761.1 r761.2 (by norm_num) (by norm_num)
  have up3 : P (17180393714 + 43486543872*m) ↔ P (1377537130 + 3486784401*m) := form_run hp 17180393714 29 16 1377537130 4 43486543872 3486784401 m r762.1 r762.2 (by norm_num) (by norm_num)
  have t3 : P (12397834181 + 31381059609*m) ↔ P (1377537130 + 3486784401*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (1451232532 + 3673320192*m) ↔ P (13061092787 + 33059881728*m) := by
    rw [← nine 1451232532 3673320192 13061092787 33059881728 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1451232532 3673320192 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1451232532 3673320192 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (1451232532 + 3673320192*m) ↔ P (51019894 + 129140163*m) := form_run hp 1451232532 8 2 51019894 15 3673320192 129140163 m r763.1 r763.2 (by norm_num) (by norm_num)
  have up4 : P (13061092787 + 33059881728*m) ↔ P (1377537130 + 3486784401*m) := form_run hp 13061092787 8 3 1377537130 17 33059881728 3486784401 m r764.1 r764.2 (by norm_num) (by norm_num)
  have t4 : P (1377537130 + 3486784401*m) ↔ P (51019894 + 129140163*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (7635730546 + 19327352832*m) ↔ P (68721574913 + 173946175488*m) := by
    rw [← nine 7635730546 19327352832 68721574913 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 7635730546 19327352832 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 7635730546 19327352832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (7635730546 + 19327352832*m) ↔ P (51019895 + 129140163*m) := form_run hp 7635730546 31 15 51019895 2 19327352832 129140163 m r765.1 r765.2 (by norm_num) (by norm_num)
  have up5 : P (68721574913 + 173946175488*m) ↔ P (51019894 + 129140163*m) := form_run hp 68721574913 31 13 51019894 4 173946175488 129140163 m r766.1 r766.2 (by norm_num) (by norm_num)
  have t5 : P (51019894 + 129140163*m) ↔ P (51019895 + 129140163*m) := up5.symm.trans (q5.symm.trans lo5)
  have q6 : P (15271460875 + 38654705664*m) ↔ P (137443147874 + 347892350976*m) := by
    rw [← nine 15271460875 38654705664 137443147874 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 15271460875 38654705664 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 15271460875 38654705664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (15271460875 + 38654705664*m) ↔ P (51019895 + 129140163*m) := form_run hp 15271460875 32 15 51019895 2 38654705664 129140163 m r767.1 r767.2 (by norm_num) (by norm_num)
  have up6 : P (137443147874 + 347892350976*m) ↔ P (153059681 + 387420489*m) := form_run hp 137443147874 32 14 153059681 4 347892350976 387420489 m r768.1 r768.2 (by norm_num) (by norm_num)
  have t6 : P (51019895 + 129140163*m) ↔ P (153059681 + 387420489*m) := lo6.symm.trans (q6.trans up6)
  rw [nine 15271460884 38654705664 137443147955 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (s9.symm)))))))
end c9216_3641

/-! ### Class n = 5027 mod 9216  (B = 21084766228 + 38654705664 m), 2 helpers -/
namespace c9216_5027
theorem r769 : shortcutStep^[32] 21084766228 = 2608940 ∧ oddc 32 21084766228 = 12 := by decide
theorem r770 : shortcutStep^[32] 189762896051 = 633972268 ∧ oddc 32 189762896051 = 15 := by decide
theorem r771 : shortcutStep^[30] 15813574795 = 70441364 ∧ oddc 30 15813574795 = 14 := by decide
theorem r772 : shortcutStep^[30] 142322173154 = 2608940 ∧ oddc 30 142322173154 = 9 := by decide
theorem r773 : shortcutStep^[32] 21084766219 = 70441364 ∧ oddc 32 21084766219 = 15 := by decide
theorem r774 : shortcutStep^[32] 189762895970 = 633972268 ∧ oddc 32 189762895970 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (21084766228 + 38654705664*m)) :
    P (21084766228 + 38654705664*m) ↔ P (9*(21084766228 + 38654705664*m) - 1) := by
  have hB : Bottom (21084766228 + 38654705664*m) := Or.inl ((mod_fact 21084766228 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (21084766228 + 38654705664*m) ↔ P (2608940 + 4782969*m) := form_run hp 21084766228 32 12 2608940 2 38654705664 4782969 m r769.1 r769.2 (by norm_num) (by norm_num)
  have s9 : P (189762896051 + 347892350976*m) ↔ P (633972268 + 1162261467*m) := form_run hp 189762896051 32 15 633972268 4 347892350976 1162261467 m r770.1 r770.2 (by norm_num) (by norm_num)
  have q1 : P (15813574795 + 28991029248*m) ↔ P (142322173154 + 260919263232*m) := by
    rw [← nine 15813574795 28991029248 142322173154 260919263232 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 15813574795 28991029248 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 15813574795 28991029248 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (15813574795 + 28991029248*m) ↔ P (70441364 + 129140163*m) := form_run hp 15813574795 30 14 70441364 3 28991029248 129140163 m r771.1 r771.2 (by norm_num) (by norm_num)
  have up1 : P (142322173154 + 260919263232*m) ↔ P (2608940 + 4782969*m) := form_run hp 142322173154 30 9 2608940 5 260919263232 4782969 m r772.1 r772.2 (by norm_num) (by norm_num)
  have t1 : P (2608940 + 4782969*m) ↔ P (70441364 + 129140163*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (21084766219 + 38654705664*m) ↔ P (189762895970 + 347892350976*m) := by
    rw [← nine 21084766219 38654705664 189762895970 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 21084766219 38654705664 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 21084766219 38654705664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (21084766219 + 38654705664*m) ↔ P (70441364 + 129140163*m) := form_run hp 21084766219 32 15 70441364 2 38654705664 129140163 m r773.1 r773.2 (by norm_num) (by norm_num)
  have up2 : P (189762895970 + 347892350976*m) ↔ P (633972268 + 1162261467*m) := form_run hp 189762895970 32 15 633972268 4 347892350976 1162261467 m r774.1 r774.2 (by norm_num) (by norm_num)
  have t2 : P (70441364 + 129140163*m) ↔ P (633972268 + 1162261467*m) := lo2.symm.trans (q2.trans up2)
  rw [nine 21084766228 38654705664 189762896051 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c9216_5027

/-! ### Class n = 6323 mod 9216  (B = 26520584212 + 38654705664 m), 3 helpers -/
namespace c9216_6323
theorem r775 : shortcutStep^[32] 26520584212 = 9844634 ∧ oddc 32 26520584212 = 13 := by decide
theorem r776 : shortcutStep^[32] 238685257907 = 88601699 ∧ oddc 32 238685257907 = 13 := by decide
theorem r777 : shortcutStep^[10] 13828402 = 3281546 ∧ oddc 10 13828402 = 5 := by decide
theorem r778 : shortcutStep^[10] 124455617 = 9844634 ∧ oddc 10 124455617 = 4 := by decide
theorem r779 : shortcutStep^[10] 41485204 = 3281546 ∧ oddc 10 41485204 = 4 := by decide
theorem r780 : shortcutStep^[10] 373366835 = 88601701 ∧ oddc 10 373366835 = 5 := by decide
theorem r781 : shortcutStep^[30] 19890438292 = 88601701 ∧ oddc 30 19890438292 = 14 := by decide
theorem r782 : shortcutStep^[30] 179013944627 = 88601699 ∧ oddc 30 179013944627 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (26520584212 + 38654705664*m)) :
    P (26520584212 + 38654705664*m) ↔ P (9*(26520584212 + 38654705664*m) - 1) := by
  have hB : Bottom (26520584212 + 38654705664*m) := Or.inl ((mod_fact 26520584212 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (26520584212 + 38654705664*m) ↔ P (9844634 + 14348907*m) := form_run hp 26520584212 32 13 9844634 2 38654705664 14348907 m r775.1 r775.2 (by norm_num) (by norm_num)
  have s9 : P (238685257907 + 347892350976*m) ↔ P (88601699 + 129140163*m) := form_run hp 238685257907 32 13 88601699 4 347892350976 129140163 m r776.1 r776.2 (by norm_num) (by norm_num)
  have q1 : P (13828402 + 20155392*m) ↔ P (124455617 + 181398528*m) := by
    rw [← nine 13828402 20155392 124455617 181398528 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 13828402 20155392 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 13828402 20155392 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (13828402 + 20155392*m) ↔ P (3281546 + 4782969*m) := form_run hp 13828402 10 5 3281546 9 20155392 4782969 m r777.1 r777.2 (by norm_num) (by norm_num)
  have up1 : P (124455617 + 181398528*m) ↔ P (9844634 + 14348907*m) := form_run hp 124455617 10 4 9844634 11 181398528 14348907 m r778.1 r778.2 (by norm_num) (by norm_num)
  have t1 : P (9844634 + 14348907*m) ↔ P (3281546 + 4782969*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (41485204 + 60466176*m) ↔ P (373366835 + 544195584*m) := by
    rw [← nine 41485204 60466176 373366835 544195584 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 41485204 60466176 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 41485204 60466176 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (41485204 + 60466176*m) ↔ P (3281546 + 4782969*m) := form_run hp 41485204 10 4 3281546 10 60466176 4782969 m r779.1 r779.2 (by norm_num) (by norm_num)
  have up2 : P (373366835 + 544195584*m) ↔ P (88601701 + 129140163*m) := form_run hp 373366835 10 5 88601701 12 544195584 129140163 m r780.1 r780.2 (by norm_num) (by norm_num)
  have t2 : P (3281546 + 4782969*m) ↔ P (88601701 + 129140163*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (19890438292 + 28991029248*m) ↔ P (179013944627 + 260919263232*m) := by
    rw [← nine 19890438292 28991029248 179013944627 260919263232 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 19890438292 28991029248 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 19890438292 28991029248 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (19890438292 + 28991029248*m) ↔ P (88601701 + 129140163*m) := form_run hp 19890438292 30 14 88601701 3 28991029248 129140163 m r781.1 r781.2 (by norm_num) (by norm_num)
  have up3 : P (179013944627 + 260919263232*m) ↔ P (88601699 + 129140163*m) := form_run hp 179013944627 30 12 88601699 5 260919263232 129140163 m r782.1 r782.2 (by norm_num) (by norm_num)
  have t3 : P (88601701 + 129140163*m) ↔ P (88601699 + 129140163*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 26520584212 38654705664 238685257907 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c9216_6323

/-! ### Class n = 7331 mod 9216  (B = 30748442644 + 38654705664 m), 6 helpers -/
namespace c9216_7331
theorem r783 : shortcutStep^[32] 30748442644 = 3804682 ∧ oddc 32 30748442644 = 12 := by decide
theorem r784 : shortcutStep^[32] 276735983795 = 924537635 ∧ oddc 32 276735983795 = 15 := by decide
theorem r785 : shortcutStep^[23] 1621499851 = 3804682 ∧ oddc 23 1621499851 = 9 := by decide
theorem r786 : shortcutStep^[23] 14593498658 = 11414045 ∧ oddc 23 14593498658 = 8 := by decide
theorem r787 : shortcutStep^[23] 4864499668 = 11414045 ∧ oddc 23 4864499668 = 9 := by decide
theorem r788 : shortcutStep^[23] 43780497011 = 102726404 ∧ oddc 23 43780497011 = 9 := by decide
theorem r789 : shortcutStep^[26] 4323999700 = 2773612898 ∧ oddc 26 4323999700 = 16 := by decide
theorem r790 : shortcutStep^[26] 38915997299 = 102726404 ∧ oddc 26 38915997299 = 11 := by decide
theorem r791 : shortcutStep^[9] 5843990962 = 308179211 ∧ oddc 9 5843990962 = 3 := by decide
theorem r792 : shortcutStep^[9] 52595918657 = 2773612898 ∧ oddc 9 52595918657 = 3 := by decide
theorem r793 : shortcutStep^[5] 3287244916 = 308179211 ∧ oddc 5 3287244916 = 1 := by decide
theorem r794 : shortcutStep^[5] 29585204243 = 24962516081 ∧ oddc 5 29585204243 = 3 := by decide
theorem r795 : shortcutStep^[10] 1298664658 = 924537635 ∧ oddc 10 1298664658 = 6 := by decide
theorem r796 : shortcutStep^[10] 11687981921 = 24962516081 ∧ oddc 10 11687981921 = 7 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (30748442644 + 38654705664*m)) :
    P (30748442644 + 38654705664*m) ↔ P (9*(30748442644 + 38654705664*m) - 1) := by
  have hB : Bottom (30748442644 + 38654705664*m) := Or.inl ((mod_fact 30748442644 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (30748442644 + 38654705664*m) ↔ P (3804682 + 4782969*m) := form_run hp 30748442644 32 12 3804682 2 38654705664 4782969 m r783.1 r783.2 (by norm_num) (by norm_num)
  have s9 : P (276735983795 + 347892350976*m) ↔ P (924537635 + 1162261467*m) := form_run hp 276735983795 32 15 924537635 4 347892350976 1162261467 m r784.1 r784.2 (by norm_num) (by norm_num)
  have q1 : P (1621499851 + 2038431744*m) ↔ P (14593498658 + 18345885696*m) := by
    rw [← nine 1621499851 2038431744 14593498658 18345885696 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1621499851 2038431744 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1621499851 2038431744 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (1621499851 + 2038431744*m) ↔ P (3804682 + 4782969*m) := form_run hp 1621499851 23 9 3804682 5 2038431744 4782969 m r785.1 r785.2 (by norm_num) (by norm_num)
  have up1 : P (14593498658 + 18345885696*m) ↔ P (11414045 + 14348907*m) := form_run hp 14593498658 23 8 11414045 7 18345885696 14348907 m r786.1 r786.2 (by norm_num) (by norm_num)
  have t1 : P (3804682 + 4782969*m) ↔ P (11414045 + 14348907*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (4864499668 + 6115295232*m) ↔ P (43780497011 + 55037657088*m) := by
    rw [← nine 4864499668 6115295232 43780497011 55037657088 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 4864499668 6115295232 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 4864499668 6115295232 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (4864499668 + 6115295232*m) ↔ P (11414045 + 14348907*m) := form_run hp 4864499668 23 9 11414045 6 6115295232 14348907 m r787.1 r787.2 (by norm_num) (by norm_num)
  have up2 : P (43780497011 + 55037657088*m) ↔ P (102726404 + 129140163*m) := form_run hp 43780497011 23 9 102726404 8 55037657088 129140163 m r788.1 r788.2 (by norm_num) (by norm_num)
  have t2 : P (11414045 + 14348907*m) ↔ P (102726404 + 129140163*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (4323999700 + 5435817984*m) ↔ P (38915997299 + 48922361856*m) := by
    rw [← nine 4323999700 5435817984 38915997299 48922361856 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 4323999700 5435817984 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 4323999700 5435817984 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (4323999700 + 5435817984*m) ↔ P (2773612898 + 3486784401*m) := form_run hp 4323999700 26 16 2773612898 4 5435817984 3486784401 m r789.1 r789.2 (by norm_num) (by norm_num)
  have up3 : P (38915997299 + 48922361856*m) ↔ P (102726404 + 129140163*m) := form_run hp 38915997299 26 11 102726404 6 48922361856 129140163 m r790.1 r790.2 (by norm_num) (by norm_num)
  have t3 : P (102726404 + 129140163*m) ↔ P (2773612898 + 3486784401*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (5843990962 + 7346640384*m) ↔ P (52595918657 + 66119763456*m) := by
    rw [← nine 5843990962 7346640384 52595918657 66119763456 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 5843990962 7346640384 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 5843990962 7346640384 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (5843990962 + 7346640384*m) ↔ P (308179211 + 387420489*m) := form_run hp 5843990962 9 3 308179211 15 7346640384 387420489 m r791.1 r791.2 (by norm_num) (by norm_num)
  have up4 : P (52595918657 + 66119763456*m) ↔ P (2773612898 + 3486784401*m) := form_run hp 52595918657 9 3 2773612898 17 66119763456 3486784401 m r792.1 r792.2 (by norm_num) (by norm_num)
  have t4 : P (2773612898 + 3486784401*m) ↔ P (308179211 + 387420489*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (3287244916 + 4132485216*m) ↔ P (29585204243 + 37192366944*m) := by
    rw [← nine 3287244916 4132485216 29585204243 37192366944 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 3287244916 4132485216 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 3287244916 4132485216 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (3287244916 + 4132485216*m) ↔ P (308179211 + 387420489*m) := form_run hp 3287244916 5 1 308179211 17 4132485216 387420489 m r793.1 r793.2 (by norm_num) (by norm_num)
  have up5 : P (29585204243 + 37192366944*m) ↔ P (24962516081 + 31381059609*m) := form_run hp 29585204243 5 3 24962516081 19 37192366944 31381059609 m r794.1 r794.2 (by norm_num) (by norm_num)
  have t5 : P (308179211 + 387420489*m) ↔ P (24962516081 + 31381059609*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (1298664658 + 1632586752*m) ↔ P (11687981921 + 14693280768*m) := by
    rw [← nine 1298664658 1632586752 11687981921 14693280768 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 1298664658 1632586752 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1298664658 1632586752 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (1298664658 + 1632586752*m) ↔ P (924537635 + 1162261467*m) := form_run hp 1298664658 10 6 924537635 13 1632586752 1162261467 m r795.1 r795.2 (by norm_num) (by norm_num)
  have up6 : P (11687981921 + 14693280768*m) ↔ P (24962516081 + 31381059609*m) := form_run hp 11687981921 10 7 24962516081 15 14693280768 31381059609 m r796.1 r796.2 (by norm_num) (by norm_num)
  have t6 : P (24962516081 + 31381059609*m) ↔ P (924537635 + 1162261467*m) := up6.symm.trans (q6.symm.trans lo6)
  rw [nine 30748442644 38654705664 276735983795 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (s9.symm)))))))
end c9216_7331

/-! ### Class n = 7439 mod 9216  (B = 31201427476 + 38654705664 m), 4 helpers -/
namespace c9216_7439
theorem r797 : shortcutStep^[32] 31201427476 = 34746589 ∧ oddc 32 31201427476 = 14 := by decide
theorem r798 : shortcutStep^[32] 280812847283 = 938157886 ∧ oddc 32 280812847283 = 15 := by decide
theorem r799 : shortcutStep^[14] 21084744916 = 34746589 ∧ oddc 14 21084744916 = 3 := by decide
theorem r800 : shortcutStep^[14] 189762704243 = 2814473702 ∧ oddc 14 189762704243 = 5 := by decide
theorem r801 : shortcutStep^[27] 2925133876 = 1286911 ∧ oddc 27 2925133876 = 10 := by decide
theorem r802 : shortcutStep^[27] 26326204883 = 2814473702 ∧ oddc 27 26326204883 = 15 := by decide
theorem r803 : shortcutStep^[11] 32538187 = 1286911 ∧ oddc 11 32538187 = 4 := by decide
theorem r804 : shortcutStep^[11] 292843682 = 34746590 ∧ oddc 11 292843682 = 5 := by decide
theorem r805 : shortcutStep^[32] 31201427467 = 34746590 ∧ oddc 32 31201427467 = 14 := by decide
theorem r806 : shortcutStep^[32] 280812847202 = 938157886 ∧ oddc 32 280812847202 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (31201427476 + 38654705664*m)) :
    P (31201427476 + 38654705664*m) ↔ P (9*(31201427476 + 38654705664*m) - 1) := by
  have hB : Bottom (31201427476 + 38654705664*m) := Or.inl ((mod_fact 31201427476 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (31201427476 + 38654705664*m) ↔ P (34746589 + 43046721*m) := form_run hp 31201427476 32 14 34746589 2 38654705664 43046721 m r797.1 r797.2 (by norm_num) (by norm_num)
  have s9 : P (280812847283 + 347892350976*m) ↔ P (938157886 + 1162261467*m) := form_run hp 280812847283 32 15 938157886 4 347892350976 1162261467 m r798.1 r798.2 (by norm_num) (by norm_num)
  have q1 : P (21084744916 + 26121388032*m) ↔ P (189762704243 + 235092492288*m) := by
    rw [← nine 21084744916 26121388032 189762704243 235092492288 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 21084744916 26121388032 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 21084744916 26121388032 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (21084744916 + 26121388032*m) ↔ P (34746589 + 43046721*m) := form_run hp 21084744916 14 3 34746589 13 26121388032 43046721 m r799.1 r799.2 (by norm_num) (by norm_num)
  have up1 : P (189762704243 + 235092492288*m) ↔ P (2814473702 + 3486784401*m) := form_run hp 189762704243 14 5 2814473702 15 235092492288 3486784401 m r800.1 r800.2 (by norm_num) (by norm_num)
  have t1 : P (34746589 + 43046721*m) ↔ P (2814473702 + 3486784401*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (2925133876 + 3623878656*m) ↔ P (26326204883 + 32614907904*m) := by
    rw [← nine 2925133876 3623878656 26326204883 32614907904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 2925133876 3623878656 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 2925133876 3623878656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (2925133876 + 3623878656*m) ↔ P (1286911 + 1594323*m) := form_run hp 2925133876 27 10 1286911 3 3623878656 1594323 m r801.1 r801.2 (by norm_num) (by norm_num)
  have up2 : P (26326204883 + 32614907904*m) ↔ P (2814473702 + 3486784401*m) := form_run hp 26326204883 27 15 2814473702 5 32614907904 3486784401 m r802.1 r802.2 (by norm_num) (by norm_num)
  have t2 : P (2814473702 + 3486784401*m) ↔ P (1286911 + 1594323*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (32538187 + 40310784*m) ↔ P (292843682 + 362797056*m) := by
    rw [← nine 32538187 40310784 292843682 362797056 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 32538187 40310784 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 32538187 40310784 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (32538187 + 40310784*m) ↔ P (1286911 + 1594323*m) := form_run hp 32538187 11 4 1286911 9 40310784 1594323 m r803.1 r803.2 (by norm_num) (by norm_num)
  have up3 : P (292843682 + 362797056*m) ↔ P (34746590 + 43046721*m) := form_run hp 292843682 11 5 34746590 11 362797056 43046721 m r804.1 r804.2 (by norm_num) (by norm_num)
  have t3 : P (1286911 + 1594323*m) ↔ P (34746590 + 43046721*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (31201427467 + 38654705664*m) ↔ P (280812847202 + 347892350976*m) := by
    rw [← nine 31201427467 38654705664 280812847202 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 31201427467 38654705664 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 31201427467 38654705664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (31201427467 + 38654705664*m) ↔ P (34746590 + 43046721*m) := form_run hp 31201427467 32 14 34746590 2 38654705664 43046721 m r805.1 r805.2 (by norm_num) (by norm_num)
  have up4 : P (280812847202 + 347892350976*m) ↔ P (938157886 + 1162261467*m) := form_run hp 280812847202 32 15 938157886 4 347892350976 1162261467 m r806.1 r806.2 (by norm_num) (by norm_num)
  have t4 : P (34746590 + 43046721*m) ↔ P (938157886 + 1162261467*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 31201427476 38654705664 280812847283 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c9216_7439

/-! ### Class n = 7475 mod 9216  (B = 31352422420 + 38654705664 m), 6 helpers -/
namespace c9216_7475
theorem r807 : shortcutStep^[32] 31352422420 = 11638247 ∧ oddc 32 31352422420 = 13 := by decide
theorem r808 : shortcutStep^[32] 282171801779 = 104744219 ∧ oddc 32 282171801779 = 13 := by decide
theorem r809 : shortcutStep^[26] 489881611 = 1293139 ∧ oddc 26 489881611 = 11 := by decide
theorem r810 : shortcutStep^[26] 4408934498 = 11638247 ∧ oddc 26 4408934498 = 11 := by decide
theorem r811 : shortcutStep^[10] 49043476 = 1293139 ∧ oddc 10 49043476 = 3 := by decide
theorem r812 : shortcutStep^[10] 441391283 = 104744222 ∧ oddc 10 441391283 = 5 := by decide
theorem r813 : shortcutStep^[30] 23514316948 = 104744222 ∧ oddc 30 23514316948 = 14 := by decide
theorem r814 : shortcutStep^[30] 211628852531 = 314232659 ∧ oddc 30 211628852531 = 13 := by decide
theorem r815 : shortcutStep^[24] 29760307435 = 314232659 ∧ oddc 24 29760307435 = 11 := by decide
theorem r816 : shortcutStep^[24] 267842766914 = 25452845318 ∧ oddc 24 267842766914 = 13 := by decide
theorem r817 : shortcutStep^[13] 3531130228 = 34914740 ∧ oddc 13 3531130228 = 4 := by decide
theorem r818 : shortcutStep^[13] 31780172051 = 25452845318 ∧ oddc 13 31780172051 = 8 := by decide
theorem r819 : shortcutStep^[32] 31352422411 = 34914740 ∧ oddc 32 31352422411 = 14 := by decide
theorem r820 : shortcutStep^[32] 282171801698 = 104744219 ∧ oddc 32 282171801698 = 13 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (31352422420 + 38654705664*m)) :
    P (31352422420 + 38654705664*m) ↔ P (9*(31352422420 + 38654705664*m) - 1) := by
  have hB : Bottom (31352422420 + 38654705664*m) := Or.inl ((mod_fact 31352422420 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (31352422420 + 38654705664*m) ↔ P (11638247 + 14348907*m) := form_run hp 31352422420 32 13 11638247 2 38654705664 14348907 m r807.1 r807.2 (by norm_num) (by norm_num)
  have s9 : P (282171801779 + 347892350976*m) ↔ P (104744219 + 129140163*m) := form_run hp 282171801779 32 13 104744219 4 347892350976 129140163 m r808.1 r808.2 (by norm_num) (by norm_num)
  have q1 : P (489881611 + 603979776*m) ↔ P (4408934498 + 5435817984*m) := by
    rw [← nine 489881611 603979776 4408934498 5435817984 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 489881611 603979776 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 489881611 603979776 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (489881611 + 603979776*m) ↔ P (1293139 + 1594323*m) := form_run hp 489881611 26 11 1293139 2 603979776 1594323 m r809.1 r809.2 (by norm_num) (by norm_num)
  have up1 : P (4408934498 + 5435817984*m) ↔ P (11638247 + 14348907*m) := form_run hp 4408934498 26 11 11638247 4 5435817984 14348907 m r810.1 r810.2 (by norm_num) (by norm_num)
  have t1 : P (11638247 + 14348907*m) ↔ P (1293139 + 1594323*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (49043476 + 60466176*m) ↔ P (441391283 + 544195584*m) := by
    rw [← nine 49043476 60466176 441391283 544195584 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 49043476 60466176 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 49043476 60466176 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (49043476 + 60466176*m) ↔ P (1293139 + 1594323*m) := form_run hp 49043476 10 3 1293139 10 60466176 1594323 m r811.1 r811.2 (by norm_num) (by norm_num)
  have up2 : P (441391283 + 544195584*m) ↔ P (104744222 + 129140163*m) := form_run hp 441391283 10 5 104744222 12 544195584 129140163 m r812.1 r812.2 (by norm_num) (by norm_num)
  have t2 : P (1293139 + 1594323*m) ↔ P (104744222 + 129140163*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (23514316948 + 28991029248*m) ↔ P (211628852531 + 260919263232*m) := by
    rw [← nine 23514316948 28991029248 211628852531 260919263232 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 23514316948 28991029248 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 23514316948 28991029248 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (23514316948 + 28991029248*m) ↔ P (104744222 + 129140163*m) := form_run hp 23514316948 30 14 104744222 3 28991029248 129140163 m r813.1 r813.2 (by norm_num) (by norm_num)
  have up3 : P (211628852531 + 260919263232*m) ↔ P (314232659 + 387420489*m) := form_run hp 211628852531 30 13 314232659 5 260919263232 387420489 m r814.1 r814.2 (by norm_num) (by norm_num)
  have t3 : P (104744222 + 129140163*m) ↔ P (314232659 + 387420489*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (29760307435 + 36691771392*m) ↔ P (267842766914 + 330225942528*m) := by
    rw [← nine 29760307435 36691771392 267842766914 330225942528 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 29760307435 36691771392 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 29760307435 36691771392 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (29760307435 + 36691771392*m) ↔ P (314232659 + 387420489*m) := form_run hp 29760307435 24 11 314232659 7 36691771392 387420489 m r815.1 r815.2 (by norm_num) (by norm_num)
  have up4 : P (267842766914 + 330225942528*m) ↔ P (25452845318 + 31381059609*m) := form_run hp 267842766914 24 13 25452845318 9 330225942528 31381059609 m r816.1 r816.2 (by norm_num) (by norm_num)
  have t4 : P (314232659 + 387420489*m) ↔ P (25452845318 + 31381059609*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (3531130228 + 4353564672*m) ↔ P (31780172051 + 39182082048*m) := by
    rw [← nine 3531130228 4353564672 31780172051 39182082048 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 3531130228 4353564672 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 3531130228 4353564672 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (3531130228 + 4353564672*m) ↔ P (34914740 + 43046721*m) := form_run hp 3531130228 13 4 34914740 12 4353564672 43046721 m r817.1 r817.2 (by norm_num) (by norm_num)
  have up5 : P (31780172051 + 39182082048*m) ↔ P (25452845318 + 31381059609*m) := form_run hp 31780172051 13 8 25452845318 14 39182082048 31381059609 m r818.1 r818.2 (by norm_num) (by norm_num)
  have t5 : P (25452845318 + 31381059609*m) ↔ P (34914740 + 43046721*m) := up5.symm.trans (q5.symm.trans lo5)
  have q6 : P (31352422411 + 38654705664*m) ↔ P (282171801698 + 347892350976*m) := by
    rw [← nine 31352422411 38654705664 282171801698 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 31352422411 38654705664 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 31352422411 38654705664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (31352422411 + 38654705664*m) ↔ P (34914740 + 43046721*m) := form_run hp 31352422411 32 14 34914740 2 38654705664 43046721 m r819.1 r819.2 (by norm_num) (by norm_num)
  have up6 : P (282171801698 + 347892350976*m) ↔ P (104744219 + 129140163*m) := form_run hp 282171801698 32 13 104744219 4 347892350976 129140163 m r820.1 r820.2 (by norm_num) (by norm_num)
  have t6 : P (34914740 + 43046721*m) ↔ P (104744219 + 129140163*m) := lo6.symm.trans (q6.trans up6)
  rw [nine 31352422420 38654705664 282171801779 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (s9.symm)))))))
end c9216_7475

/-! ### Class n = 7529 mod 9216  (B = 31578914836 + 38654705664 m), 2 helpers -/
namespace c9216_7529
theorem r821 : shortcutStep^[32] 31578914836 = 35166968 ∧ oddc 32 31578914836 = 14 := by decide
theorem r822 : shortcutStep^[32] 284210233523 = 105500900 ∧ oddc 32 284210233523 = 13 := by decide
theorem r823 : shortcutStep^[28] 1973682226 = 3907441 ∧ oddc 28 1973682226 = 12 := by decide
theorem r824 : shortcutStep^[28] 17763140033 = 35166968 ∧ oddc 28 17763140033 = 12 := by decide
theorem r825 : shortcutStep^[28] 5921046514 = 105500900 ∧ oddc 28 5921046514 = 14 := by decide
theorem r826 : shortcutStep^[28] 53289418625 = 3907441 ∧ oddc 28 53289418625 = 9 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (31578914836 + 38654705664*m)) :
    P (31578914836 + 38654705664*m) ↔ P (9*(31578914836 + 38654705664*m) - 1) := by
  have hB : Bottom (31578914836 + 38654705664*m) := Or.inl ((mod_fact 31578914836 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (31578914836 + 38654705664*m) ↔ P (35166968 + 43046721*m) := form_run hp 31578914836 32 14 35166968 2 38654705664 43046721 m r821.1 r821.2 (by norm_num) (by norm_num)
  have s9 : P (284210233523 + 347892350976*m) ↔ P (105500900 + 129140163*m) := form_run hp 284210233523 32 13 105500900 4 347892350976 129140163 m r822.1 r822.2 (by norm_num) (by norm_num)
  have q1 : P (1973682226 + 2415919104*m) ↔ P (17763140033 + 21743271936*m) := by
    rw [← nine 1973682226 2415919104 17763140033 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 1973682226 2415919104 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1973682226 2415919104 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (1973682226 + 2415919104*m) ↔ P (3907441 + 4782969*m) := form_run hp 1973682226 28 12 3907441 2 2415919104 4782969 m r823.1 r823.2 (by norm_num) (by norm_num)
  have up1 : P (17763140033 + 21743271936*m) ↔ P (35166968 + 43046721*m) := form_run hp 17763140033 28 12 35166968 4 21743271936 43046721 m r824.1 r824.2 (by norm_num) (by norm_num)
  have t1 : P (35166968 + 43046721*m) ↔ P (3907441 + 4782969*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (5921046514 + 7247757312*m) ↔ P (53289418625 + 65229815808*m) := by
    rw [← nine 5921046514 7247757312 53289418625 65229815808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 5921046514 7247757312 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 5921046514 7247757312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (5921046514 + 7247757312*m) ↔ P (105500900 + 129140163*m) := form_run hp 5921046514 28 14 105500900 3 7247757312 129140163 m r825.1 r825.2 (by norm_num) (by norm_num)
  have up2 : P (53289418625 + 65229815808*m) ↔ P (3907441 + 4782969*m) := form_run hp 53289418625 28 9 3907441 5 65229815808 4782969 m r826.1 r826.2 (by norm_num) (by norm_num)
  have t2 : P (3907441 + 4782969*m) ↔ P (105500900 + 129140163*m) := up2.symm.trans (q2.symm.trans lo2)
  rw [nine 31578914836 38654705664 284210233523 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c9216_7529

/-! ### Class n = 7619 mod 9216  (B = 31956402196 + 38654705664 m), 3 helpers -/
namespace c9216_7619
theorem r827 : shortcutStep^[32] 31956402196 = 35587349 ∧ oddc 32 31956402196 = 14 := by decide
theorem r828 : shortcutStep^[32] 287607619763 = 106762034 ∧ oddc 32 287607619763 = 13 := by decide
theorem r829 : shortcutStep^[22] 2527801291 = 35587349 ∧ oddc 22 2527801291 = 10 := by decide
theorem r830 : shortcutStep^[22] 22750211618 = 320286095 ∧ oddc 22 22750211618 = 10 := by decide
theorem r831 : shortcutStep^[6] 28118395 = 35587345 ∧ oddc 6 28118395 = 4 := by decide
theorem r832 : shortcutStep^[6] 253065554 = 320286095 ∧ oddc 6 253065554 = 4 := by decide
theorem r833 : shortcutStep^[30] 23967301492 = 106762034 ∧ oddc 30 23967301492 = 14 := by decide
theorem r834 : shortcutStep^[30] 215705713427 = 35587345 ∧ oddc 30 215705713427 = 11 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (31956402196 + 38654705664*m)) :
    P (31956402196 + 38654705664*m) ↔ P (9*(31956402196 + 38654705664*m) - 1) := by
  have hB : Bottom (31956402196 + 38654705664*m) := Or.inl ((mod_fact 31956402196 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (31956402196 + 38654705664*m) ↔ P (35587349 + 43046721*m) := form_run hp 31956402196 32 14 35587349 2 38654705664 43046721 m r827.1 r827.2 (by norm_num) (by norm_num)
  have s9 : P (287607619763 + 347892350976*m) ↔ P (106762034 + 129140163*m) := form_run hp 287607619763 32 13 106762034 4 347892350976 129140163 m r828.1 r828.2 (by norm_num) (by norm_num)
  have q1 : P (2527801291 + 3057647616*m) ↔ P (22750211618 + 27518828544*m) := by
    rw [← nine 2527801291 3057647616 22750211618 27518828544 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2527801291 3057647616 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2527801291 3057647616 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (2527801291 + 3057647616*m) ↔ P (35587349 + 43046721*m) := form_run hp 2527801291 22 10 35587349 6 3057647616 43046721 m r829.1 r829.2 (by norm_num) (by norm_num)
  have up1 : P (22750211618 + 27518828544*m) ↔ P (320286095 + 387420489*m) := form_run hp 22750211618 22 10 320286095 8 27518828544 387420489 m r830.1 r830.2 (by norm_num) (by norm_num)
  have t1 : P (35587349 + 43046721*m) ↔ P (320286095 + 387420489*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (28118395 + 34012224*m) ↔ P (253065554 + 306110016*m) := by
    rw [← nine 28118395 34012224 253065554 306110016 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 28118395 34012224 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 28118395 34012224 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (28118395 + 34012224*m) ↔ P (35587345 + 43046721*m) := form_run hp 28118395 6 4 35587345 12 34012224 43046721 m r831.1 r831.2 (by norm_num) (by norm_num)
  have up2 : P (253065554 + 306110016*m) ↔ P (320286095 + 387420489*m) := form_run hp 253065554 6 4 320286095 14 306110016 387420489 m r832.1 r832.2 (by norm_num) (by norm_num)
  have t2 : P (320286095 + 387420489*m) ↔ P (35587345 + 43046721*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (23967301492 + 28991029248*m) ↔ P (215705713427 + 260919263232*m) := by
    rw [← nine 23967301492 28991029248 215705713427 260919263232 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 23967301492 28991029248 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 23967301492 28991029248 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (23967301492 + 28991029248*m) ↔ P (106762034 + 129140163*m) := form_run hp 23967301492 30 14 106762034 3 28991029248 129140163 m r833.1 r833.2 (by norm_num) (by norm_num)
  have up3 : P (215705713427 + 260919263232*m) ↔ P (35587345 + 43046721*m) := form_run hp 215705713427 30 11 35587345 5 260919263232 43046721 m r834.1 r834.2 (by norm_num) (by norm_num)
  have t3 : P (35587345 + 43046721*m) ↔ P (106762034 + 129140163*m) := up3.symm.trans (q3.symm.trans lo3)
  rw [nine 31956402196 38654705664 287607619763 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c9216_7619

/-! ### Class n = 8051 mod 9216  (B = 33768341524 + 38654705664 m), 6 helpers -/
namespace c9216_8051
theorem r835 : shortcutStep^[32] 33768341524 = 37605161 ∧ oddc 32 33768341524 = 14 := by decide
theorem r836 : shortcutStep^[32] 303915073715 = 1015339313 ∧ oddc 32 303915073715 = 15 := by decide
theorem r837 : shortcutStep^[30] 25326256267 = 338446439 ∧ oddc 30 25326256267 = 15 := by decide
theorem r838 : shortcutStep^[30] 227936306402 = 37605161 ∧ oddc 30 227936306402 = 11 := by decide
theorem r839 : shortcutStep^[13] 1267742674 = 9138053879 ∧ oddc 13 1267742674 = 10 := by decide
theorem r840 : shortcutStep^[13] 11409684065 = 338446439 ∧ oddc 13 11409684065 = 5 := by decide
theorem r841 : shortcutStep^[31] 16884170866 = 9138053879 ∧ oddc 31 16884170866 = 19 := by decide
theorem r842 : shortcutStep^[31] 151957537793 = 1015339319 ∧ oddc 31 151957537793 = 15 := by decide
theorem r843 : shortcutStep^[24] 32053543147 = 1015339319 ∧ oddc 24 32053543147 = 12 := by decide
theorem r844 : shortcutStep^[24] 288481888322 = 9138053848 ∧ oddc 24 288481888322 = 12 := by decide
theorem r845 : shortcutStep^[13] 3803228020 = 37605160 ∧ oddc 13 3803228020 = 4 := by decide
theorem r846 : shortcutStep^[13] 34229052179 = 9138053848 ∧ oddc 13 34229052179 = 7 := by decide
theorem r847 : shortcutStep^[32] 33768341515 = 37605160 ∧ oddc 32 33768341515 = 14 := by decide
theorem r848 : shortcutStep^[32] 303915073634 = 1015339313 ∧ oddc 32 303915073634 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (33768341524 + 38654705664*m)) :
    P (33768341524 + 38654705664*m) ↔ P (9*(33768341524 + 38654705664*m) - 1) := by
  have hB : Bottom (33768341524 + 38654705664*m) := Or.inl ((mod_fact 33768341524 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (33768341524 + 38654705664*m) ↔ P (37605161 + 43046721*m) := form_run hp 33768341524 32 14 37605161 2 38654705664 43046721 m r835.1 r835.2 (by norm_num) (by norm_num)
  have s9 : P (303915073715 + 347892350976*m) ↔ P (1015339313 + 1162261467*m) := form_run hp 303915073715 32 15 1015339313 4 347892350976 1162261467 m r836.1 r836.2 (by norm_num) (by norm_num)
  have q1 : P (25326256267 + 28991029248*m) ↔ P (227936306402 + 260919263232*m) := by
    rw [← nine 25326256267 28991029248 227936306402 260919263232 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 25326256267 28991029248 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 25326256267 28991029248 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (25326256267 + 28991029248*m) ↔ P (338446439 + 387420489*m) := form_run hp 25326256267 30 15 338446439 3 28991029248 387420489 m r837.1 r837.2 (by norm_num) (by norm_num)
  have up1 : P (227936306402 + 260919263232*m) ↔ P (37605161 + 43046721*m) := form_run hp 227936306402 30 11 37605161 5 260919263232 43046721 m r838.1 r838.2 (by norm_num) (by norm_num)
  have t1 : P (37605161 + 43046721*m) ↔ P (338446439 + 387420489*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (1267742674 + 1451188224*m) ↔ P (11409684065 + 13060694016*m) := by
    rw [← nine 1267742674 1451188224 11409684065 13060694016 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 1267742674 1451188224 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1267742674 1451188224 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (1267742674 + 1451188224*m) ↔ P (9138053879 + 10460353203*m) := form_run hp 1267742674 13 10 9138053879 11 1451188224 10460353203 m r839.1 r839.2 (by norm_num) (by norm_num)
  have up2 : P (11409684065 + 13060694016*m) ↔ P (338446439 + 387420489*m) := form_run hp 11409684065 13 5 338446439 13 13060694016 387420489 m r840.1 r840.2 (by norm_num) (by norm_num)
  have t2 : P (338446439 + 387420489*m) ↔ P (9138053879 + 10460353203*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (16884170866 + 19327352832*m) ↔ P (151957537793 + 173946175488*m) := by
    rw [← nine 16884170866 19327352832 151957537793 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 16884170866 19327352832 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 16884170866 19327352832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (16884170866 + 19327352832*m) ↔ P (9138053879 + 10460353203*m) := form_run hp 16884170866 31 19 9138053879 2 19327352832 10460353203 m r841.1 r841.2 (by norm_num) (by norm_num)
  have up3 : P (151957537793 + 173946175488*m) ↔ P (1015339319 + 1162261467*m) := form_run hp 151957537793 31 15 1015339319 4 173946175488 1162261467 m r842.1 r842.2 (by norm_num) (by norm_num)
  have t3 : P (9138053879 + 10460353203*m) ↔ P (1015339319 + 1162261467*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (32053543147 + 36691771392*m) ↔ P (288481888322 + 330225942528*m) := by
    rw [← nine 32053543147 36691771392 288481888322 330225942528 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 32053543147 36691771392 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 32053543147 36691771392 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (32053543147 + 36691771392*m) ↔ P (1015339319 + 1162261467*m) := form_run hp 32053543147 24 12 1015339319 7 36691771392 1162261467 m r843.1 r843.2 (by norm_num) (by norm_num)
  have up4 : P (288481888322 + 330225942528*m) ↔ P (9138053848 + 10460353203*m) := form_run hp 288481888322 24 12 9138053848 9 330225942528 10460353203 m r844.1 r844.2 (by norm_num) (by norm_num)
  have t4 : P (1015339319 + 1162261467*m) ↔ P (9138053848 + 10460353203*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (3803228020 + 4353564672*m) ↔ P (34229052179 + 39182082048*m) := by
    rw [← nine 3803228020 4353564672 34229052179 39182082048 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 3803228020 4353564672 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 3803228020 4353564672 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (3803228020 + 4353564672*m) ↔ P (37605160 + 43046721*m) := form_run hp 3803228020 13 4 37605160 12 4353564672 43046721 m r845.1 r845.2 (by norm_num) (by norm_num)
  have up5 : P (34229052179 + 39182082048*m) ↔ P (9138053848 + 10460353203*m) := form_run hp 34229052179 13 7 9138053848 14 39182082048 10460353203 m r846.1 r846.2 (by norm_num) (by norm_num)
  have t5 : P (9138053848 + 10460353203*m) ↔ P (37605160 + 43046721*m) := up5.symm.trans (q5.symm.trans lo5)
  have q6 : P (33768341515 + 38654705664*m) ↔ P (303915073634 + 347892350976*m) := by
    rw [← nine 33768341515 38654705664 303915073634 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 33768341515 38654705664 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 33768341515 38654705664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (33768341515 + 38654705664*m) ↔ P (37605160 + 43046721*m) := form_run hp 33768341515 32 14 37605160 2 38654705664 43046721 m r847.1 r847.2 (by norm_num) (by norm_num)
  have up6 : P (303915073634 + 347892350976*m) ↔ P (1015339313 + 1162261467*m) := form_run hp 303915073634 32 15 1015339313 4 347892350976 1162261467 m r848.1 r848.2 (by norm_num) (by norm_num)
  have t6 : P (37605160 + 43046721*m) ↔ P (1015339313 + 1162261467*m) := lo6.symm.trans (q6.trans up6)
  rw [nine 33768341524 38654705664 303915073715 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (s9.symm)))))))
end c9216_8051

end CollatzConjecture.ThreeRow224Height20p8
