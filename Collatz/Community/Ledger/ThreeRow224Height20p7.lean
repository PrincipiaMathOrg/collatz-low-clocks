import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 224 at the original Three wallet, exact height 20: class theorems, part 7 of 14

Generated chain certificates consumed by `ThreeRow224Height20.q224_height20`; see that file. -/

namespace CollatzConjecture.ThreeRow224Height20p7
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

/-! ### Class n = 707 mod 9216  (B = 2965372948 + 38654705664 m), 3 helpers -/
namespace c9216_707
theorem r669 : shortcutStep^[32] 2965372948 = 366923 ∧ oddc 32 2965372948 = 12 := by decide
theorem r670 : shortcutStep^[32] 26688356531 = 89162207 ∧ oddc 32 26688356531 = 15 := by decide
theorem r671 : shortcutStep^[30] 2224029835 = 89162210 ∧ oddc 30 2224029835 = 16 := by decide
theorem r672 : shortcutStep^[30] 20016268514 = 366923 ∧ oddc 30 20016268514 = 9 := by decide
theorem r673 : shortcutStep^[13] 333981172 = 29720738 ∧ oddc 13 333981172 = 6 := by decide
theorem r674 : shortcutStep^[13] 3005830547 = 89162210 ∧ oddc 13 3005830547 = 5 := by decide
theorem r675 : shortcutStep^[32] 2965372939 = 29720738 ∧ oddc 32 2965372939 = 16 := by decide
theorem r676 : shortcutStep^[32] 26688356450 = 89162207 ∧ oddc 32 26688356450 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (2965372948 + 38654705664*m)) :
    P (2965372948 + 38654705664*m) ↔ P (9*(2965372948 + 38654705664*m) - 1) := by
  have hB : Bottom (2965372948 + 38654705664*m) := Or.inl ((mod_fact 2965372948 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (2965372948 + 38654705664*m) ↔ P (366923 + 4782969*m) := form_run hp 2965372948 32 12 366923 2 38654705664 4782969 m r669.1 r669.2 (by norm_num) (by norm_num)
  have s9 : P (26688356531 + 347892350976*m) ↔ P (89162207 + 1162261467*m) := form_run hp 26688356531 32 15 89162207 4 347892350976 1162261467 m r670.1 r670.2 (by norm_num) (by norm_num)
  have q1 : P (2224029835 + 28991029248*m) ↔ P (20016268514 + 260919263232*m) := by
    rw [← nine 2224029835 28991029248 20016268514 260919263232 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2224029835 28991029248 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2224029835 28991029248 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (2224029835 + 28991029248*m) ↔ P (89162210 + 1162261467*m) := form_run hp 2224029835 30 16 89162210 3 28991029248 1162261467 m r671.1 r671.2 (by norm_num) (by norm_num)
  have up1 : P (20016268514 + 260919263232*m) ↔ P (366923 + 4782969*m) := form_run hp 20016268514 30 9 366923 5 260919263232 4782969 m r672.1 r672.2 (by norm_num) (by norm_num)
  have t1 : P (366923 + 4782969*m) ↔ P (89162210 + 1162261467*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (333981172 + 4353564672*m) ↔ P (3005830547 + 39182082048*m) := by
    rw [← nine 333981172 4353564672 3005830547 39182082048 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 333981172 4353564672 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 333981172 4353564672 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (333981172 + 4353564672*m) ↔ P (29720738 + 387420489*m) := form_run hp 333981172 13 6 29720738 12 4353564672 387420489 m r673.1 r673.2 (by norm_num) (by norm_num)
  have up2 : P (3005830547 + 39182082048*m) ↔ P (89162210 + 1162261467*m) := form_run hp 3005830547 13 5 89162210 14 39182082048 1162261467 m r674.1 r674.2 (by norm_num) (by norm_num)
  have t2 : P (89162210 + 1162261467*m) ↔ P (29720738 + 387420489*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (2965372939 + 38654705664*m) ↔ P (26688356450 + 347892350976*m) := by
    rw [← nine 2965372939 38654705664 26688356450 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2965372939 38654705664 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2965372939 38654705664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (2965372939 + 38654705664*m) ↔ P (29720738 + 387420489*m) := form_run hp 2965372939 32 16 29720738 2 38654705664 387420489 m r675.1 r675.2 (by norm_num) (by norm_num)
  have up3 : P (26688356450 + 347892350976*m) ↔ P (89162207 + 1162261467*m) := form_run hp 26688356450 32 15 89162207 4 347892350976 1162261467 m r676.1 r676.2 (by norm_num) (by norm_num)
  have t3 : P (29720738 + 387420489*m) ↔ P (89162207 + 1162261467*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 2965372948 38654705664 26688356531 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c9216_707

/-! ### Class n = 1193 mod 9216  (B = 5003804692 + 38654705664 m), 4 helpers -/
namespace c9216_1193
theorem r677 : shortcutStep^[32] 5003804692 = 1857449 ∧ oddc 32 5003804692 = 13 := by decide
theorem r678 : shortcutStep^[32] 45034242227 = 5572346 ∧ oddc 32 45034242227 = 12 := by decide
theorem r679 : shortcutStep^[27] 469106452 = 1857449 ∧ oddc 27 469106452 = 12 := by decide
theorem r680 : shortcutStep^[27] 4221958067 = 1857448 ∧ oddc 27 4221958067 = 10 := by decide
theorem r681 : shortcutStep^[23] 87957451 = 1857451 ∧ oddc 23 87957451 = 11 := by decide
theorem r682 : shortcutStep^[23] 791617058 = 1857448 ∧ oddc 23 791617058 = 9 := by decide
theorem r683 : shortcutStep^[29] 1876426804 = 1857451 ∧ oddc 29 1876426804 = 12 := by decide
theorem r684 : shortcutStep^[29] 16887841235 = 451360016 ∧ oddc 29 16887841235 = 15 := by decide
theorem r685 : shortcutStep^[29] 1876426795 = 5572346 ∧ oddc 29 1876426795 = 13 := by decide
theorem r686 : shortcutStep^[29] 16887841154 = 451360016 ∧ oddc 29 16887841154 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (5003804692 + 38654705664*m)) :
    P (5003804692 + 38654705664*m) ↔ P (9*(5003804692 + 38654705664*m) - 1) := by
  have hB : Bottom (5003804692 + 38654705664*m) := Or.inl ((mod_fact 5003804692 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (5003804692 + 38654705664*m) ↔ P (1857449 + 14348907*m) := form_run hp 5003804692 32 13 1857449 2 38654705664 14348907 m r677.1 r677.2 (by norm_num) (by norm_num)
  have s9 : P (45034242227 + 347892350976*m) ↔ P (5572346 + 43046721*m) := form_run hp 45034242227 32 12 5572346 4 347892350976 43046721 m r678.1 r678.2 (by norm_num) (by norm_num)
  have q1 : P (469106452 + 3623878656*m) ↔ P (4221958067 + 32614907904*m) := by
    rw [← nine 469106452 3623878656 4221958067 32614907904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 469106452 3623878656 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 469106452 3623878656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (469106452 + 3623878656*m) ↔ P (1857449 + 14348907*m) := form_run hp 469106452 27 12 1857449 3 3623878656 14348907 m r679.1 r679.2 (by norm_num) (by norm_num)
  have up1 : P (4221958067 + 32614907904*m) ↔ P (1857448 + 14348907*m) := form_run hp 4221958067 27 10 1857448 5 32614907904 14348907 m r680.1 r680.2 (by norm_num) (by norm_num)
  have t1 : P (1857449 + 14348907*m) ↔ P (1857448 + 14348907*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (87957451 + 679477248*m) ↔ P (791617058 + 6115295232*m) := by
    rw [← nine 87957451 679477248 791617058 6115295232 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 87957451 679477248 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 87957451 679477248 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (87957451 + 679477248*m) ↔ P (1857451 + 14348907*m) := form_run hp 87957451 23 11 1857451 4 679477248 14348907 m r681.1 r681.2 (by norm_num) (by norm_num)
  have up2 : P (791617058 + 6115295232*m) ↔ P (1857448 + 14348907*m) := form_run hp 791617058 23 9 1857448 6 6115295232 14348907 m r682.1 r682.2 (by norm_num) (by norm_num)
  have t2 : P (1857448 + 14348907*m) ↔ P (1857451 + 14348907*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (1876426804 + 14495514624*m) ↔ P (16887841235 + 130459631616*m) := by
    rw [← nine 1876426804 14495514624 16887841235 130459631616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1876426804 14495514624 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1876426804 14495514624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (1876426804 + 14495514624*m) ↔ P (1857451 + 14348907*m) := form_run hp 1876426804 29 12 1857451 3 14495514624 14348907 m r683.1 r683.2 (by norm_num) (by norm_num)
  have up3 : P (16887841235 + 130459631616*m) ↔ P (451360016 + 3486784401*m) := form_run hp 16887841235 29 15 451360016 5 130459631616 3486784401 m r684.1 r684.2 (by norm_num) (by norm_num)
  have t3 : P (1857451 + 14348907*m) ↔ P (451360016 + 3486784401*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (1876426795 + 14495514624*m) ↔ P (16887841154 + 130459631616*m) := by
    rw [← nine 1876426795 14495514624 16887841154 130459631616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1876426795 14495514624 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1876426795 14495514624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (1876426795 + 14495514624*m) ↔ P (5572346 + 43046721*m) := form_run hp 1876426795 29 13 5572346 3 14495514624 43046721 m r685.1 r685.2 (by norm_num) (by norm_num)
  have up4 : P (16887841154 + 130459631616*m) ↔ P (451360016 + 3486784401*m) := form_run hp 16887841154 29 15 451360016 5 130459631616 3486784401 m r686.1 r686.2 (by norm_num) (by norm_num)
  have t4 : P (451360016 + 3486784401*m) ↔ P (5572346 + 43046721*m) := up4.symm.trans (q4.symm.trans lo4)
  rw [nine 5003804692 38654705664 45034242227 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c9216_1193

/-! ### Class n = 1283 mod 9216  (B = 5381292052 + 38654705664 m), 3 helpers -/
namespace c9216_1283
theorem r687 : shortcutStep^[32] 5381292052 = 221953 ∧ oddc 32 5381292052 = 11 := by decide
theorem r688 : shortcutStep^[32] 48431628467 = 485410643 ∧ oddc 32 48431628467 = 16 := by decide
theorem r689 : shortcutStep^[23] 851337163 = 221953 ∧ oddc 23 851337163 = 7 := by decide
theorem r690 : shortcutStep^[23] 7662034466 = 5992724 ∧ oddc 23 7662034466 = 8 := by decide
theorem r691 : shortcutStep^[29] 2017984276 = 53934518 ∧ oddc 29 2017984276 = 15 := by decide
theorem r692 : shortcutStep^[29] 18161858483 = 5992724 ∧ oddc 29 18161858483 = 11 := by decide
theorem r693 : shortcutStep^[32] 5381292043 = 53934518 ∧ oddc 32 5381292043 = 16 := by decide
theorem r694 : shortcutStep^[32] 48431628386 = 485410643 ∧ oddc 32 48431628386 = 16 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (5381292052 + 38654705664*m)) :
    P (5381292052 + 38654705664*m) ↔ P (9*(5381292052 + 38654705664*m) - 1) := by
  have hB : Bottom (5381292052 + 38654705664*m) := Or.inl ((mod_fact 5381292052 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (5381292052 + 38654705664*m) ↔ P (221953 + 1594323*m) := form_run hp 5381292052 32 11 221953 2 38654705664 1594323 m r687.1 r687.2 (by norm_num) (by norm_num)
  have s9 : P (48431628467 + 347892350976*m) ↔ P (485410643 + 3486784401*m) := form_run hp 48431628467 32 16 485410643 4 347892350976 3486784401 m r688.1 r688.2 (by norm_num) (by norm_num)
  have q1 : P (851337163 + 6115295232*m) ↔ P (7662034466 + 55037657088*m) := by
    rw [← nine 851337163 6115295232 7662034466 55037657088 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 851337163 6115295232 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 851337163 6115295232 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (851337163 + 6115295232*m) ↔ P (221953 + 1594323*m) := form_run hp 851337163 23 7 221953 6 6115295232 1594323 m r689.1 r689.2 (by norm_num) (by norm_num)
  have up1 : P (7662034466 + 55037657088*m) ↔ P (5992724 + 43046721*m) := form_run hp 7662034466 23 8 5992724 8 55037657088 43046721 m r690.1 r690.2 (by norm_num) (by norm_num)
  have t1 : P (221953 + 1594323*m) ↔ P (5992724 + 43046721*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (2017984276 + 14495514624*m) ↔ P (18161858483 + 130459631616*m) := by
    rw [← nine 2017984276 14495514624 18161858483 130459631616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 2017984276 14495514624 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 2017984276 14495514624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (2017984276 + 14495514624*m) ↔ P (53934518 + 387420489*m) := form_run hp 2017984276 29 15 53934518 3 14495514624 387420489 m r691.1 r691.2 (by norm_num) (by norm_num)
  have up2 : P (18161858483 + 130459631616*m) ↔ P (5992724 + 43046721*m) := form_run hp 18161858483 29 11 5992724 5 130459631616 43046721 m r692.1 r692.2 (by norm_num) (by norm_num)
  have t2 : P (5992724 + 43046721*m) ↔ P (53934518 + 387420489*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (5381292043 + 38654705664*m) ↔ P (48431628386 + 347892350976*m) := by
    rw [← nine 5381292043 38654705664 48431628386 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 5381292043 38654705664 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 5381292043 38654705664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (5381292043 + 38654705664*m) ↔ P (53934518 + 387420489*m) := form_run hp 5381292043 32 16 53934518 2 38654705664 387420489 m r693.1 r693.2 (by norm_num) (by norm_num)
  have up3 : P (48431628386 + 347892350976*m) ↔ P (485410643 + 3486784401*m) := form_run hp 48431628386 32 16 485410643 4 347892350976 3486784401 m r694.1 r694.2 (by norm_num) (by norm_num)
  have t3 : P (53934518 + 387420489*m) ↔ P (485410643 + 3486784401*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 5381292052 38654705664 48431628467 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c9216_1283

/-! ### Class n = 1715 mod 9216  (B = 7193231380 + 38654705664 m), 1 helpers -/
namespace c9216_1715
theorem r695 : shortcutStep^[32] 7193231380 = 890060 ∧ oddc 32 7193231380 = 12 := by decide
theorem r696 : shortcutStep^[32] 64739082419 = 8010539 ∧ oddc 32 64739082419 = 12 := by decide
theorem r697 : shortcutStep^[28] 449576875 = 890060 ∧ oddc 28 449576875 = 12 := by decide
theorem r698 : shortcutStep^[28] 4046191874 = 8010539 ∧ oddc 28 4046191874 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (7193231380 + 38654705664*m)) :
    P (7193231380 + 38654705664*m) ↔ P (9*(7193231380 + 38654705664*m) - 1) := by
  have hB : Bottom (7193231380 + 38654705664*m) := Or.inl ((mod_fact 7193231380 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (7193231380 + 38654705664*m) ↔ P (890060 + 4782969*m) := form_run hp 7193231380 32 12 890060 2 38654705664 4782969 m r695.1 r695.2 (by norm_num) (by norm_num)
  have s9 : P (64739082419 + 347892350976*m) ↔ P (8010539 + 43046721*m) := form_run hp 64739082419 32 12 8010539 4 347892350976 43046721 m r696.1 r696.2 (by norm_num) (by norm_num)
  have q1 : P (449576875 + 2415919104*m) ↔ P (4046191874 + 21743271936*m) := by
    rw [← nine 449576875 2415919104 4046191874 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 449576875 2415919104 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 449576875 2415919104 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (449576875 + 2415919104*m) ↔ P (890060 + 4782969*m) := form_run hp 449576875 28 12 890060 2 2415919104 4782969 m r697.1 r697.2 (by norm_num) (by norm_num)
  have up1 : P (4046191874 + 21743271936*m) ↔ P (8010539 + 43046721*m) := form_run hp 4046191874 28 12 8010539 4 21743271936 43046721 m r698.1 r698.2 (by norm_num) (by norm_num)
  have t1 : P (890060 + 4782969*m) ↔ P (8010539 + 43046721*m) := lo1.symm.trans (q1.trans up1)
  rw [nine 7193231380 38654705664 64739082419 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (s9.symm))
end c9216_1715

/-! ### Class n = 2831 mod 9216  (B = 11874074644 + 38654705664 m), 7 helpers -/
namespace c9216_2831
theorem r699 : shortcutStep^[32] 11874074644 = 39669686 ∧ oddc 32 11874074644 = 15 := by decide
theorem r700 : shortcutStep^[32] 106866671795 = 1071081458 ∧ oddc 32 106866671795 = 16 := by decide
theorem r701 : shortcutStep^[16] 3566244907 = 39669686 ∧ oddc 16 3566244907 = 6 := by decide
theorem r702 : shortcutStep^[16] 32096204162 = 3213244565 ∧ oddc 16 32096204162 = 8 := by decide
theorem r703 : shortcutStep^[30] 8905556539 = 39669689 ∧ oddc 30 8905556539 = 14 := by decide
theorem r704 : shortcutStep^[30] 80150008850 = 3213244565 ∧ oddc 30 80150008850 = 16 := by decide
theorem r705 : shortcutStep^[11] 12382795 = 1469249 ∧ oddc 11 12382795 = 5 := by decide
theorem r706 : shortcutStep^[11] 111445154 = 39669689 ∧ oddc 11 111445154 = 6 := by decide
theorem r707 : shortcutStep^[5] 1741330 = 1469249 ∧ oddc 5 1741330 = 3 := by decide
theorem r708 : shortcutStep^[5] 15671969 = 13223225 ∧ oddc 5 15671969 = 3 := by decide
theorem r709 : shortcutStep^[15] 1783121842 = 13223225 ∧ oddc 15 1783121842 = 5 := by decide
theorem r710 : shortcutStep^[15] 16048096577 = 1071081154 ∧ oddc 15 16048096577 = 7 := by decide
theorem r711 : shortcutStep^[21] 156542932 = 4407743 ∧ oddc 21 156542932 = 10 := by decide
theorem r712 : shortcutStep^[21] 1408886387 = 1071081154 ∧ oddc 21 1408886387 = 13 := by decide
theorem r713 : shortcutStep^[32] 11874074635 = 4407743 ∧ oddc 32 11874074635 = 13 := by decide
theorem r714 : shortcutStep^[32] 106866671714 = 1071081458 ∧ oddc 32 106866671714 = 16 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (11874074644 + 38654705664*m)) :
    P (11874074644 + 38654705664*m) ↔ P (9*(11874074644 + 38654705664*m) - 1) := by
  have hB : Bottom (11874074644 + 38654705664*m) := Or.inl ((mod_fact 11874074644 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (11874074644 + 38654705664*m) ↔ P (39669686 + 129140163*m) := form_run hp 11874074644 32 15 39669686 2 38654705664 129140163 m r699.1 r699.2 (by norm_num) (by norm_num)
  have s9 : P (106866671795 + 347892350976*m) ↔ P (1071081458 + 3486784401*m) := form_run hp 106866671795 32 16 1071081458 4 347892350976 3486784401 m r700.1 r700.2 (by norm_num) (by norm_num)
  have q1 : P (3566244907 + 11609505792*m) ↔ P (32096204162 + 104485552128*m) := by
    rw [← nine 3566244907 11609505792 32096204162 104485552128 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 3566244907 11609505792 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 3566244907 11609505792 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (3566244907 + 11609505792*m) ↔ P (39669686 + 129140163*m) := form_run hp 3566244907 16 6 39669686 11 11609505792 129140163 m r701.1 r701.2 (by norm_num) (by norm_num)
  have up1 : P (32096204162 + 104485552128*m) ↔ P (3213244565 + 10460353203*m) := form_run hp 32096204162 16 8 3213244565 13 104485552128 10460353203 m r702.1 r702.2 (by norm_num) (by norm_num)
  have t1 : P (39669686 + 129140163*m) ↔ P (3213244565 + 10460353203*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (8905556539 + 28991029248*m) ↔ P (80150008850 + 260919263232*m) := by
    rw [← nine 8905556539 28991029248 80150008850 260919263232 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 8905556539 28991029248 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 8905556539 28991029248 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (8905556539 + 28991029248*m) ↔ P (39669689 + 129140163*m) := form_run hp 8905556539 30 14 39669689 3 28991029248 129140163 m r703.1 r703.2 (by norm_num) (by norm_num)
  have up2 : P (80150008850 + 260919263232*m) ↔ P (3213244565 + 10460353203*m) := form_run hp 80150008850 30 16 3213244565 5 260919263232 10460353203 m r704.1 r704.2 (by norm_num) (by norm_num)
  have t2 : P (3213244565 + 10460353203*m) ↔ P (39669689 + 129140163*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (12382795 + 40310784*m) ↔ P (111445154 + 362797056*m) := by
    rw [← nine 12382795 40310784 111445154 362797056 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 12382795 40310784 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 12382795 40310784 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (12382795 + 40310784*m) ↔ P (1469249 + 4782969*m) := form_run hp 12382795 11 5 1469249 9 40310784 4782969 m r705.1 r705.2 (by norm_num) (by norm_num)
  have up3 : P (111445154 + 362797056*m) ↔ P (39669689 + 129140163*m) := form_run hp 111445154 11 6 39669689 11 362797056 129140163 m r706.1 r706.2 (by norm_num) (by norm_num)
  have t3 : P (39669689 + 129140163*m) ↔ P (1469249 + 4782969*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (1741330 + 5668704*m) ↔ P (15671969 + 51018336*m) := by
    rw [← nine 1741330 5668704 15671969 51018336 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 1741330 5668704 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1741330 5668704 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (1741330 + 5668704*m) ↔ P (1469249 + 4782969*m) := form_run hp 1741330 5 3 1469249 11 5668704 4782969 m r707.1 r707.2 (by norm_num) (by norm_num)
  have up4 : P (15671969 + 51018336*m) ↔ P (13223225 + 43046721*m) := form_run hp 15671969 5 3 13223225 13 51018336 43046721 m r708.1 r708.2 (by norm_num) (by norm_num)
  have t4 : P (1469249 + 4782969*m) ↔ P (13223225 + 43046721*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (1783121842 + 5804752896*m) ↔ P (16048096577 + 52242776064*m) := by
    rw [← nine 1783121842 5804752896 16048096577 52242776064 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 1783121842 5804752896 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1783121842 5804752896 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (1783121842 + 5804752896*m) ↔ P (13223225 + 43046721*m) := form_run hp 1783121842 15 5 13223225 11 5804752896 43046721 m r709.1 r709.2 (by norm_num) (by norm_num)
  have up5 : P (16048096577 + 52242776064*m) ↔ P (1071081154 + 3486784401*m) := form_run hp 16048096577 15 7 1071081154 13 52242776064 3486784401 m r710.1 r710.2 (by norm_num) (by norm_num)
  have t5 : P (13223225 + 43046721*m) ↔ P (1071081154 + 3486784401*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (156542932 + 509607936*m) ↔ P (1408886387 + 4586471424*m) := by
    rw [← nine 156542932 509607936 1408886387 4586471424 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 156542932 509607936 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 156542932 509607936 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (156542932 + 509607936*m) ↔ P (4407743 + 14348907*m) := form_run hp 156542932 21 10 4407743 5 509607936 14348907 m r711.1 r711.2 (by norm_num) (by norm_num)
  have up6 : P (1408886387 + 4586471424*m) ↔ P (1071081154 + 3486784401*m) := form_run hp 1408886387 21 13 1071081154 7 4586471424 3486784401 m r712.1 r712.2 (by norm_num) (by norm_num)
  have t6 : P (1071081154 + 3486784401*m) ↔ P (4407743 + 14348907*m) := up6.symm.trans (q6.symm.trans lo6)
  have q7 : P (11874074635 + 38654705664*m) ↔ P (106866671714 + 347892350976*m) := by
    rw [← nine 11874074635 38654705664 106866671714 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 11874074635 38654705664 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 11874074635 38654705664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (11874074635 + 38654705664*m) ↔ P (4407743 + 14348907*m) := form_run hp 11874074635 32 13 4407743 2 38654705664 14348907 m r713.1 r713.2 (by norm_num) (by norm_num)
  have up7 : P (106866671714 + 347892350976*m) ↔ P (1071081458 + 3486784401*m) := form_run hp 106866671714 32 16 1071081458 4 347892350976 3486784401 m r714.1 r714.2 (by norm_num) (by norm_num)
  have t7 : P (4407743 + 14348907*m) ↔ P (1071081458 + 3486784401*m) := lo7.symm.trans (q7.trans up7)
  rw [nine 11874074644 38654705664 106866671795 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (s9.symm))))))))
end c9216_2831

/-! ### Class n = 2867 mod 9216  (B = 12025069588 + 38654705664 m), 4 helpers -/
namespace c9216_2867
theorem r715 : shortcutStep^[32] 12025069588 = 13391381 ∧ oddc 32 12025069588 = 14 := by decide
theorem r716 : shortcutStep^[32] 108225626291 = 120522413 ∧ oddc 32 108225626291 = 14 := by decide
theorem r717 : shortcutStep^[26] 187891723 = 1487933 ∧ oddc 26 187891723 = 12 := by decide
theorem r718 : shortcutStep^[26] 1691025506 = 13391381 ∧ oddc 26 1691025506 = 12 := by decide
theorem r719 : shortcutStep^[10] 18810388 = 1487933 ∧ oddc 10 18810388 = 4 := by decide
theorem r720 : shortcutStep^[10] 169293491 = 13391380 ∧ oddc 10 169293491 = 4 := by decide
theorem r721 : shortcutStep^[29] 1503133714 = 13391380 ∧ oddc 29 1503133714 = 14 := by decide
theorem r722 : shortcutStep^[29] 13528203425 = 3254105144 ∧ oddc 29 13528203425 = 17 := by decide
theorem r723 : shortcutStep^[14] 8126087284 = 120522413 ∧ oddc 14 8126087284 = 5 := by decide
theorem r724 : shortcutStep^[14] 73134785555 = 3254105144 ∧ oddc 14 73134785555 = 6 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (12025069588 + 38654705664*m)) :
    P (12025069588 + 38654705664*m) ↔ P (9*(12025069588 + 38654705664*m) - 1) := by
  have hB : Bottom (12025069588 + 38654705664*m) := Or.inl ((mod_fact 12025069588 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (12025069588 + 38654705664*m) ↔ P (13391381 + 43046721*m) := form_run hp 12025069588 32 14 13391381 2 38654705664 43046721 m r715.1 r715.2 (by norm_num) (by norm_num)
  have s9 : P (108225626291 + 347892350976*m) ↔ P (120522413 + 387420489*m) := form_run hp 108225626291 32 14 120522413 4 347892350976 387420489 m r716.1 r716.2 (by norm_num) (by norm_num)
  have q1 : P (187891723 + 603979776*m) ↔ P (1691025506 + 5435817984*m) := by
    rw [← nine 187891723 603979776 1691025506 5435817984 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 187891723 603979776 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 187891723 603979776 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (187891723 + 603979776*m) ↔ P (1487933 + 4782969*m) := form_run hp 187891723 26 12 1487933 2 603979776 4782969 m r717.1 r717.2 (by norm_num) (by norm_num)
  have up1 : P (1691025506 + 5435817984*m) ↔ P (13391381 + 43046721*m) := form_run hp 1691025506 26 12 13391381 4 5435817984 43046721 m r718.1 r718.2 (by norm_num) (by norm_num)
  have t1 : P (13391381 + 43046721*m) ↔ P (1487933 + 4782969*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (18810388 + 60466176*m) ↔ P (169293491 + 544195584*m) := by
    rw [← nine 18810388 60466176 169293491 544195584 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 18810388 60466176 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 18810388 60466176 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (18810388 + 60466176*m) ↔ P (1487933 + 4782969*m) := form_run hp 18810388 10 4 1487933 10 60466176 4782969 m r719.1 r719.2 (by norm_num) (by norm_num)
  have up2 : P (169293491 + 544195584*m) ↔ P (13391380 + 43046721*m) := form_run hp 169293491 10 4 13391380 12 544195584 43046721 m r720.1 r720.2 (by norm_num) (by norm_num)
  have t2 : P (1487933 + 4782969*m) ↔ P (13391380 + 43046721*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (1503133714 + 4831838208*m) ↔ P (13528203425 + 43486543872*m) := by
    rw [← nine 1503133714 4831838208 13528203425 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 1503133714 4831838208 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1503133714 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (1503133714 + 4831838208*m) ↔ P (13391380 + 43046721*m) := form_run hp 1503133714 29 14 13391380 2 4831838208 43046721 m r721.1 r721.2 (by norm_num) (by norm_num)
  have up3 : P (13528203425 + 43486543872*m) ↔ P (3254105144 + 10460353203*m) := form_run hp 13528203425 29 17 3254105144 4 43486543872 10460353203 m r722.1 r722.2 (by norm_num) (by norm_num)
  have t3 : P (13391380 + 43046721*m) ↔ P (3254105144 + 10460353203*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (8126087284 + 26121388032*m) ↔ P (73134785555 + 235092492288*m) := by
    rw [← nine 8126087284 26121388032 73134785555 235092492288 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 8126087284 26121388032 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 8126087284 26121388032 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (8126087284 + 26121388032*m) ↔ P (120522413 + 387420489*m) := form_run hp 8126087284 14 5 120522413 13 26121388032 387420489 m r723.1 r723.2 (by norm_num) (by norm_num)
  have up4 : P (73134785555 + 235092492288*m) ↔ P (3254105144 + 10460353203*m) := form_run hp 73134785555 14 6 3254105144 15 235092492288 10460353203 m r724.1 r724.2 (by norm_num) (by norm_num)
  have t4 : P (3254105144 + 10460353203*m) ↔ P (120522413 + 387420489*m) := up4.symm.trans (q4.symm.trans lo4)
  rw [nine 12025069588 38654705664 108225626291 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c9216_2867

/-! ### Class n = 3011 mod 9216  (B = 12629049364 + 38654705664 m), 3 helpers -/
namespace c9216_3011
theorem r725 : shortcutStep^[32] 12629049364 = 4687996 ∧ oddc 32 12629049364 = 13 := by decide
theorem r726 : shortcutStep^[32] 113661444275 = 126575858 ∧ oddc 32 113661444275 = 14 := by decide
theorem r727 : shortcutStep^[23] 1997955019 = 4687996 ∧ oddc 23 1997955019 = 9 := by decide
theorem r728 : shortcutStep^[23] 17981595170 = 126575855 ∧ oddc 23 17981595170 = 10 := by decide
theorem r729 : shortcutStep^[26] 1775960020 = 379727570 ∧ oddc 26 1775960020 = 15 := by decide
theorem r730 : shortcutStep^[26] 15983640179 = 126575855 ∧ oddc 26 15983640179 = 12 := by decide
theorem r731 : shortcutStep^[10] 533389618 = 126575858 ∧ oddc 10 533389618 = 5 := by decide
theorem r732 : shortcutStep^[10] 4800506561 = 379727570 ∧ oddc 10 4800506561 = 4 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (12629049364 + 38654705664*m)) :
    P (12629049364 + 38654705664*m) ↔ P (9*(12629049364 + 38654705664*m) - 1) := by
  have hB : Bottom (12629049364 + 38654705664*m) := Or.inl ((mod_fact 12629049364 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (12629049364 + 38654705664*m) ↔ P (4687996 + 14348907*m) := form_run hp 12629049364 32 13 4687996 2 38654705664 14348907 m r725.1 r725.2 (by norm_num) (by norm_num)
  have s9 : P (113661444275 + 347892350976*m) ↔ P (126575858 + 387420489*m) := form_run hp 113661444275 32 14 126575858 4 347892350976 387420489 m r726.1 r726.2 (by norm_num) (by norm_num)
  have q1 : P (1997955019 + 6115295232*m) ↔ P (17981595170 + 55037657088*m) := by
    rw [← nine 1997955019 6115295232 17981595170 55037657088 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1997955019 6115295232 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1997955019 6115295232 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (1997955019 + 6115295232*m) ↔ P (4687996 + 14348907*m) := form_run hp 1997955019 23 9 4687996 6 6115295232 14348907 m r727.1 r727.2 (by norm_num) (by norm_num)
  have up1 : P (17981595170 + 55037657088*m) ↔ P (126575855 + 387420489*m) := form_run hp 17981595170 23 10 126575855 8 55037657088 387420489 m r728.1 r728.2 (by norm_num) (by norm_num)
  have t1 : P (4687996 + 14348907*m) ↔ P (126575855 + 387420489*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (1775960020 + 5435817984*m) ↔ P (15983640179 + 48922361856*m) := by
    rw [← nine 1775960020 5435817984 15983640179 48922361856 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1775960020 5435817984 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1775960020 5435817984 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (1775960020 + 5435817984*m) ↔ P (379727570 + 1162261467*m) := form_run hp 1775960020 26 15 379727570 4 5435817984 1162261467 m r729.1 r729.2 (by norm_num) (by norm_num)
  have up2 : P (15983640179 + 48922361856*m) ↔ P (126575855 + 387420489*m) := form_run hp 15983640179 26 12 126575855 6 48922361856 387420489 m r730.1 r730.2 (by norm_num) (by norm_num)
  have t2 : P (126575855 + 387420489*m) ↔ P (379727570 + 1162261467*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (533389618 + 1632586752*m) ↔ P (4800506561 + 14693280768*m) := by
    rw [← nine 533389618 1632586752 4800506561 14693280768 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 533389618 1632586752 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 533389618 1632586752 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (533389618 + 1632586752*m) ↔ P (126575858 + 387420489*m) := form_run hp 533389618 10 5 126575858 13 1632586752 387420489 m r731.1 r731.2 (by norm_num) (by norm_num)
  have up3 : P (4800506561 + 14693280768*m) ↔ P (379727570 + 1162261467*m) := form_run hp 4800506561 10 4 379727570 15 14693280768 1162261467 m r732.1 r732.2 (by norm_num) (by norm_num)
  have t3 : P (379727570 + 1162261467*m) ↔ P (126575858 + 387420489*m) := up3.symm.trans (q3.symm.trans lo3)
  rw [nine 12629049364 38654705664 113661444275 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c9216_3011

/-! ### Class n = 3443 mod 9216  (B = 14440988692 + 38654705664 m), 6 helpers -/
namespace c9216_3443
theorem r733 : shortcutStep^[32] 14440988692 = 48245402 ∧ oddc 32 14440988692 = 15 := by decide
theorem r734 : shortcutStep^[32] 129968898227 = 144736193 ∧ oddc 32 129968898227 = 14 := by decide
theorem r735 : shortcutStep^[21] 190384084 = 48245402 ∧ oddc 21 190384084 = 12 := by decide
theorem r736 : shortcutStep^[21] 1713456755 = 16081796 ∧ oddc 21 1713456755 = 9 := by decide
theorem r737 : shortcutStep^[18] 214182100 = 198541 ∧ oddc 18 214182100 = 5 := by decide
theorem r738 : shortcutStep^[18] 1927638899 = 16081796 ∧ oddc 18 1927638899 = 7 := by decide
theorem r739 : shortcutStep^[26] 6092292340 = 198541 ∧ oddc 26 6092292340 = 7 := by decide
theorem r740 : shortcutStep^[26] 54830631059 = 3907877339 ∧ oddc 26 54830631059 = 14 := by decide
theorem r741 : shortcutStep^[16] 13011565771 = 3907877339 ∧ oddc 16 13011565771 = 9 := by decide
theorem r742 : shortcutStep^[16] 117104091938 = 434208593 ∧ oddc 16 117104091938 = 5 := by decide
theorem r743 : shortcutStep^[13] 542148571 = 434208593 ∧ oddc 13 542148571 = 8 := by decide
theorem r744 : shortcutStep^[13] 4879337138 = 48245399 ∧ oddc 13 4879337138 = 4 := by decide
theorem r745 : shortcutStep^[32] 14440988683 = 48245399 ∧ oddc 32 14440988683 = 15 := by decide
theorem r746 : shortcutStep^[32] 129968898146 = 144736193 ∧ oddc 32 129968898146 = 14 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (14440988692 + 38654705664*m)) :
    P (14440988692 + 38654705664*m) ↔ P (9*(14440988692 + 38654705664*m) - 1) := by
  have hB : Bottom (14440988692 + 38654705664*m) := Or.inl ((mod_fact 14440988692 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (14440988692 + 38654705664*m) ↔ P (48245402 + 129140163*m) := form_run hp 14440988692 32 15 48245402 2 38654705664 129140163 m r733.1 r733.2 (by norm_num) (by norm_num)
  have s9 : P (129968898227 + 347892350976*m) ↔ P (144736193 + 387420489*m) := form_run hp 129968898227 32 14 144736193 4 347892350976 387420489 m r734.1 r734.2 (by norm_num) (by norm_num)
  have q1 : P (190384084 + 509607936*m) ↔ P (1713456755 + 4586471424*m) := by
    rw [← nine 190384084 509607936 1713456755 4586471424 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 190384084 509607936 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 190384084 509607936 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (190384084 + 509607936*m) ↔ P (48245402 + 129140163*m) := form_run hp 190384084 21 12 48245402 5 509607936 129140163 m r735.1 r735.2 (by norm_num) (by norm_num)
  have up1 : P (1713456755 + 4586471424*m) ↔ P (16081796 + 43046721*m) := form_run hp 1713456755 21 9 16081796 7 4586471424 43046721 m r736.1 r736.2 (by norm_num) (by norm_num)
  have t1 : P (48245402 + 129140163*m) ↔ P (16081796 + 43046721*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (214182100 + 573308928*m) ↔ P (1927638899 + 5159780352*m) := by
    rw [← nine 214182100 573308928 1927638899 5159780352 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 214182100 573308928 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 214182100 573308928 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (214182100 + 573308928*m) ↔ P (198541 + 531441*m) := form_run hp 214182100 18 5 198541 7 573308928 531441 m r737.1 r737.2 (by norm_num) (by norm_num)
  have up2 : P (1927638899 + 5159780352*m) ↔ P (16081796 + 43046721*m) := form_run hp 1927638899 18 7 16081796 9 5159780352 43046721 m r738.1 r738.2 (by norm_num) (by norm_num)
  have t2 : P (16081796 + 43046721*m) ↔ P (198541 + 531441*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (6092292340 + 16307453952*m) ↔ P (54830631059 + 146767085568*m) := by
    rw [← nine 6092292340 16307453952 54830631059 146767085568 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 6092292340 16307453952 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 6092292340 16307453952 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (6092292340 + 16307453952*m) ↔ P (198541 + 531441*m) := form_run hp 6092292340 26 7 198541 5 16307453952 531441 m r739.1 r739.2 (by norm_num) (by norm_num)
  have up3 : P (54830631059 + 146767085568*m) ↔ P (3907877339 + 10460353203*m) := form_run hp 54830631059 26 14 3907877339 7 146767085568 10460353203 m r740.1 r740.2 (by norm_num) (by norm_num)
  have t3 : P (198541 + 531441*m) ↔ P (3907877339 + 10460353203*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (13011565771 + 34828517376*m) ↔ P (117104091938 + 313456656384*m) := by
    rw [← nine 13011565771 34828517376 117104091938 313456656384 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 13011565771 34828517376 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 13011565771 34828517376 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (13011565771 + 34828517376*m) ↔ P (3907877339 + 10460353203*m) := form_run hp 13011565771 16 9 3907877339 12 34828517376 10460353203 m r741.1 r741.2 (by norm_num) (by norm_num)
  have up4 : P (117104091938 + 313456656384*m) ↔ P (434208593 + 1162261467*m) := form_run hp 117104091938 16 5 434208593 14 313456656384 1162261467 m r742.1 r742.2 (by norm_num) (by norm_num)
  have t4 : P (3907877339 + 10460353203*m) ↔ P (434208593 + 1162261467*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (542148571 + 1451188224*m) ↔ P (4879337138 + 13060694016*m) := by
    rw [← nine 542148571 1451188224 4879337138 13060694016 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 542148571 1451188224 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 542148571 1451188224 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (542148571 + 1451188224*m) ↔ P (434208593 + 1162261467*m) := form_run hp 542148571 13 8 434208593 11 1451188224 1162261467 m r743.1 r743.2 (by norm_num) (by norm_num)
  have up5 : P (4879337138 + 13060694016*m) ↔ P (48245399 + 129140163*m) := form_run hp 4879337138 13 4 48245399 13 13060694016 129140163 m r744.1 r744.2 (by norm_num) (by norm_num)
  have t5 : P (434208593 + 1162261467*m) ↔ P (48245399 + 129140163*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (14440988683 + 38654705664*m) ↔ P (129968898146 + 347892350976*m) := by
    rw [← nine 14440988683 38654705664 129968898146 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 14440988683 38654705664 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 14440988683 38654705664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (14440988683 + 38654705664*m) ↔ P (48245399 + 129140163*m) := form_run hp 14440988683 32 15 48245399 2 38654705664 129140163 m r745.1 r745.2 (by norm_num) (by norm_num)
  have up6 : P (129968898146 + 347892350976*m) ↔ P (144736193 + 387420489*m) := form_run hp 129968898146 32 14 144736193 4 347892350976 387420489 m r746.1 r746.2 (by norm_num) (by norm_num)
  have t6 : P (48245399 + 129140163*m) ↔ P (144736193 + 387420489*m) := lo6.symm.trans (q6.trans up6)
  rw [nine 14440988692 38654705664 129968898227 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (s9.symm)))))))
end c9216_3443

/-! ### Class n = 3497 mod 9216  (B = 14667481108 + 38654705664 m), 3 helpers -/
namespace c9216_3497
theorem r747 : shortcutStep^[32] 14667481108 = 49002083 ∧ oddc 32 14667481108 = 15 := by decide
theorem r748 : shortcutStep^[32] 132007329971 = 49002079 ∧ oddc 32 132007329971 = 13 := by decide
theorem r749 : shortcutStep^[31] 7333740658 = 49002083 ∧ oddc 31 7333740658 = 15 := by decide
theorem r750 : shortcutStep^[31] 66003665921 = 1323056132 ∧ oddc 31 66003665921 = 16 := by decide
theorem r751 : shortcutStep^[31] 7333740667 = 1323056132 ∧ oddc 31 7333740667 = 18 := by decide
theorem r752 : shortcutStep^[31] 66003666002 = 11907505136 ∧ oddc 31 66003666002 = 18 := by decide
theorem r753 : shortcutStep^[24] 13922648299 = 49002079 ∧ oddc 24 13922648299 = 10 := by decide
theorem r754 : shortcutStep^[24] 125303834690 = 11907505136 ∧ oddc 24 125303834690 = 13 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (14667481108 + 38654705664*m)) :
    P (14667481108 + 38654705664*m) ↔ P (9*(14667481108 + 38654705664*m) - 1) := by
  have hB : Bottom (14667481108 + 38654705664*m) := Or.inl ((mod_fact 14667481108 38654705664 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (14667481108 + 38654705664*m) ↔ P (49002083 + 129140163*m) := form_run hp 14667481108 32 15 49002083 2 38654705664 129140163 m r747.1 r747.2 (by norm_num) (by norm_num)
  have s9 : P (132007329971 + 347892350976*m) ↔ P (49002079 + 129140163*m) := form_run hp 132007329971 32 13 49002079 4 347892350976 129140163 m r748.1 r748.2 (by norm_num) (by norm_num)
  have q1 : P (7333740658 + 19327352832*m) ↔ P (66003665921 + 173946175488*m) := by
    rw [← nine 7333740658 19327352832 66003665921 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 7333740658 19327352832 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 7333740658 19327352832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (7333740658 + 19327352832*m) ↔ P (49002083 + 129140163*m) := form_run hp 7333740658 31 15 49002083 2 19327352832 129140163 m r749.1 r749.2 (by norm_num) (by norm_num)
  have up1 : P (66003665921 + 173946175488*m) ↔ P (1323056132 + 3486784401*m) := form_run hp 66003665921 31 16 1323056132 4 173946175488 3486784401 m r750.1 r750.2 (by norm_num) (by norm_num)
  have t1 : P (49002083 + 129140163*m) ↔ P (1323056132 + 3486784401*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (7333740667 + 19327352832*m) ↔ P (66003666002 + 173946175488*m) := by
    rw [← nine 7333740667 19327352832 66003666002 173946175488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 7333740667 19327352832 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 7333740667 19327352832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (7333740667 + 19327352832*m) ↔ P (1323056132 + 3486784401*m) := form_run hp 7333740667 31 18 1323056132 2 19327352832 3486784401 m r751.1 r751.2 (by norm_num) (by norm_num)
  have up2 : P (66003666002 + 173946175488*m) ↔ P (11907505136 + 31381059609*m) := form_run hp 66003666002 31 18 11907505136 4 173946175488 31381059609 m r752.1 r752.2 (by norm_num) (by norm_num)
  have t2 : P (1323056132 + 3486784401*m) ↔ P (11907505136 + 31381059609*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (13922648299 + 36691771392*m) ↔ P (125303834690 + 330225942528*m) := by
    rw [← nine 13922648299 36691771392 125303834690 330225942528 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 13922648299 36691771392 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 13922648299 36691771392 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (13922648299 + 36691771392*m) ↔ P (49002079 + 129140163*m) := form_run hp 13922648299 24 10 49002079 7 36691771392 129140163 m r753.1 r753.2 (by norm_num) (by norm_num)
  have up3 : P (125303834690 + 330225942528*m) ↔ P (11907505136 + 31381059609*m) := form_run hp 125303834690 24 13 11907505136 9 330225942528 31381059609 m r754.1 r754.2 (by norm_num) (by norm_num)
  have t3 : P (11907505136 + 31381059609*m) ↔ P (49002079 + 129140163*m) := up3.symm.trans (q3.symm.trans lo3)
  rw [nine 14667481108 38654705664 132007329971 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c9216_3497

end CollatzConjecture.ThreeRow224Height20p7
