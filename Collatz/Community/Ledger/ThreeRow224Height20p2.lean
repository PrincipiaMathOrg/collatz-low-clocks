import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 224 at the original Three wallet, exact height 20: class theorems, part 2 of 14

Generated chain certificates consumed by `ThreeRow224Height20.q224_height20`; see that file. -/

namespace CollatzConjecture.ThreeRow224Height20p2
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

/-! ### Class n = 455 mod 576  (B = 1908408340 + 2415919104 m), 4 helpers -/
namespace c576_455
theorem r107 : shortcutStep^[28] 1908408340 = 11334644 ∧ oddc 28 1908408340 = 13 := by decide
theorem r108 : shortcutStep^[28] 17175675059 = 102011764 ∧ oddc 28 17175675059 = 13 := by decide
theorem r109 : shortcutStep^[24] 1073480050 = 34003934 ∧ oddc 24 1073480050 = 12 := by decide
theorem r110 : shortcutStep^[24] 9661320449 = 11334644 ∧ oddc 24 9661320449 = 9 := by decide
theorem r111 : shortcutStep^[20] 603832564 = 11334647 ∧ oddc 20 603832564 = 9 := by decide
theorem r112 : shortcutStep^[20] 5434493075 = 34003934 ∧ oddc 20 5434493075 = 8 := by decide
theorem r113 : shortcutStep^[24] 357826699 = 1259405 ∧ oddc 24 357826699 = 10 := by decide
theorem r114 : shortcutStep^[24] 3220440290 = 11334647 ∧ oddc 24 3220440290 = 10 := by decide
theorem r115 : shortcutStep^[28] 1908408331 = 1259405 ∧ oddc 28 1908408331 = 11 := by decide
theorem r116 : shortcutStep^[28] 17175674978 = 102011764 ∧ oddc 28 17175674978 = 13 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (1908408340 + 2415919104*m)) :
    P (1908408340 + 2415919104*m) ↔ P (9*(1908408340 + 2415919104*m) - 1) := by
  have hB : Bottom (1908408340 + 2415919104*m) := Or.inl ((mod_fact 1908408340 2415919104 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (1908408340 + 2415919104*m) ↔ P (11334644 + 14348907*m) := form_run hp 1908408340 28 13 11334644 2 2415919104 14348907 m r107.1 r107.2 (by norm_num) (by norm_num)
  have s9 : P (17175675059 + 21743271936*m) ↔ P (102011764 + 129140163*m) := form_run hp 17175675059 28 13 102011764 4 21743271936 129140163 m r108.1 r108.2 (by norm_num) (by norm_num)
  have q1 : P (1073480050 + 1358954496*m) ↔ P (9661320449 + 12230590464*m) := by
    rw [← nine 1073480050 1358954496 9661320449 12230590464 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 1073480050 1358954496 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1073480050 1358954496 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (1073480050 + 1358954496*m) ↔ P (34003934 + 43046721*m) := form_run hp 1073480050 24 12 34003934 4 1358954496 43046721 m r109.1 r109.2 (by norm_num) (by norm_num)
  have up1 : P (9661320449 + 12230590464*m) ↔ P (11334644 + 14348907*m) := form_run hp 9661320449 24 9 11334644 6 12230590464 14348907 m r110.1 r110.2 (by norm_num) (by norm_num)
  have t1 : P (11334644 + 14348907*m) ↔ P (34003934 + 43046721*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (603832564 + 764411904*m) ↔ P (5434493075 + 6879707136*m) := by
    rw [← nine 603832564 764411904 5434493075 6879707136 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 603832564 764411904 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 603832564 764411904 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (603832564 + 764411904*m) ↔ P (11334647 + 14348907*m) := form_run hp 603832564 20 9 11334647 6 764411904 14348907 m r111.1 r111.2 (by norm_num) (by norm_num)
  have up2 : P (5434493075 + 6879707136*m) ↔ P (34003934 + 43046721*m) := form_run hp 5434493075 20 8 34003934 8 6879707136 43046721 m r112.1 r112.2 (by norm_num) (by norm_num)
  have t2 : P (34003934 + 43046721*m) ↔ P (11334647 + 14348907*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (357826699 + 452984832*m) ↔ P (3220440290 + 4076863488*m) := by
    rw [← nine 357826699 452984832 3220440290 4076863488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 357826699 452984832 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 357826699 452984832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (357826699 + 452984832*m) ↔ P (1259405 + 1594323*m) := form_run hp 357826699 24 10 1259405 3 452984832 1594323 m r113.1 r113.2 (by norm_num) (by norm_num)
  have up3 : P (3220440290 + 4076863488*m) ↔ P (11334647 + 14348907*m) := form_run hp 3220440290 24 10 11334647 5 4076863488 14348907 m r114.1 r114.2 (by norm_num) (by norm_num)
  have t3 : P (11334647 + 14348907*m) ↔ P (1259405 + 1594323*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (1908408331 + 2415919104*m) ↔ P (17175674978 + 21743271936*m) := by
    rw [← nine 1908408331 2415919104 17175674978 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1908408331 2415919104 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1908408331 2415919104 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (1908408331 + 2415919104*m) ↔ P (1259405 + 1594323*m) := form_run hp 1908408331 28 11 1259405 2 2415919104 1594323 m r115.1 r115.2 (by norm_num) (by norm_num)
  have up4 : P (17175674978 + 21743271936*m) ↔ P (102011764 + 129140163*m) := form_run hp 17175674978 28 13 102011764 4 21743271936 129140163 m r116.1 r116.2 (by norm_num) (by norm_num)
  have t4 : P (1259405 + 1594323*m) ↔ P (102011764 + 129140163*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 1908408340 2415919104 17175675059 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c576_455

/-! ### Class n = 113 mod 1152  (B = 473956372 + 4831838208 m), 7 helpers -/
namespace c1152_113
theorem r117 : shortcutStep^[29] 473956372 = 156388 ∧ oddc 29 473956372 = 11 := by decide
theorem r118 : shortcutStep^[29] 4265607347 = 4222466 ∧ oddc 29 4265607347 = 12 := by decide
theorem r119 : shortcutStep^[26] 59244562 = 156388 ∧ oddc 26 59244562 = 11 := by decide
theorem r120 : shortcutStep^[26] 533201057 = 38002196 ∧ oddc 26 533201057 = 14 := by decide
theorem r121 : shortcutStep^[4] 22519819 = 38002196 ∧ oddc 4 22519819 = 3 := by decide
theorem r122 : shortcutStep^[4] 202678370 = 114006584 ∧ oddc 4 202678370 = 2 := by decide
theorem r123 : shortcutStep^[26] 177733684 = 469165 ∧ oddc 26 177733684 = 11 := by decide
theorem r124 : shortcutStep^[26] 1599603155 = 114006584 ∧ oddc 26 1599603155 = 14 := by decide
theorem r125 : shortcutStep^[7] 741394 = 469165 ∧ oddc 7 741394 = 4 := by decide
theorem r126 : shortcutStep^[7] 6672545 = 4222471 ∧ oddc 7 6672545 = 4 := by decide
theorem r127 : shortcutStep^[28] 236978452 = 52130 ∧ oddc 28 236978452 = 10 := by decide
theorem r128 : shortcutStep^[28] 2132806067 = 4222471 ∧ oddc 28 2132806067 = 12 := by decide
theorem r129 : shortcutStep^[21] 16662475 = 52130 ∧ oddc 21 16662475 = 8 := by decide
theorem r130 : shortcutStep^[21] 149962274 = 12667357 ∧ oddc 21 149962274 = 11 := by decide
theorem r131 : shortcutStep^[22] 3702772 = 4222466 ∧ oddc 22 3702772 = 14 := by decide
theorem r132 : shortcutStep^[22] 33324947 = 12667357 ∧ oddc 22 33324947 = 13 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (473956372 + 4831838208*m)) :
    P (473956372 + 4831838208*m) ↔ P (9*(473956372 + 4831838208*m) - 1) := by
  have hB : Bottom (473956372 + 4831838208*m) := Or.inl ((mod_fact 473956372 4831838208 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (473956372 + 4831838208*m) ↔ P (156388 + 1594323*m) := form_run hp 473956372 29 11 156388 2 4831838208 1594323 m r117.1 r117.2 (by norm_num) (by norm_num)
  have s9 : P (4265607347 + 43486543872*m) ↔ P (4222466 + 43046721*m) := form_run hp 4265607347 29 12 4222466 4 43486543872 43046721 m r118.1 r118.2 (by norm_num) (by norm_num)
  have q1 : P (59244562 + 603979776*m) ↔ P (533201057 + 5435817984*m) := by
    rw [← nine 59244562 603979776 533201057 5435817984 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 59244562 603979776 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 59244562 603979776 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (59244562 + 603979776*m) ↔ P (156388 + 1594323*m) := form_run hp 59244562 26 11 156388 2 603979776 1594323 m r119.1 r119.2 (by norm_num) (by norm_num)
  have up1 : P (533201057 + 5435817984*m) ↔ P (38002196 + 387420489*m) := form_run hp 533201057 26 14 38002196 4 5435817984 387420489 m r120.1 r120.2 (by norm_num) (by norm_num)
  have t1 : P (156388 + 1594323*m) ↔ P (38002196 + 387420489*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (22519819 + 229582512*m) ↔ P (202678370 + 2066242608*m) := by
    rw [← nine 22519819 229582512 202678370 2066242608 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 22519819 229582512 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 22519819 229582512 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (22519819 + 229582512*m) ↔ P (38002196 + 387420489*m) := form_run hp 22519819 4 3 38002196 15 229582512 387420489 m r121.1 r121.2 (by norm_num) (by norm_num)
  have up2 : P (202678370 + 2066242608*m) ↔ P (114006584 + 1162261467*m) := form_run hp 202678370 4 2 114006584 17 2066242608 1162261467 m r122.1 r122.2 (by norm_num) (by norm_num)
  have t2 : P (38002196 + 387420489*m) ↔ P (114006584 + 1162261467*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (177733684 + 1811939328*m) ↔ P (1599603155 + 16307453952*m) := by
    rw [← nine 177733684 1811939328 1599603155 16307453952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 177733684 1811939328 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 177733684 1811939328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (177733684 + 1811939328*m) ↔ P (469165 + 4782969*m) := form_run hp 177733684 26 11 469165 3 1811939328 4782969 m r123.1 r123.2 (by norm_num) (by norm_num)
  have up3 : P (1599603155 + 16307453952*m) ↔ P (114006584 + 1162261467*m) := form_run hp 1599603155 26 14 114006584 5 16307453952 1162261467 m r124.1 r124.2 (by norm_num) (by norm_num)
  have t3 : P (114006584 + 1162261467*m) ↔ P (469165 + 4782969*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (741394 + 7558272*m) ↔ P (6672545 + 68024448*m) := by
    rw [← nine 741394 7558272 6672545 68024448 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 741394 7558272 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 741394 7558272 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (741394 + 7558272*m) ↔ P (469165 + 4782969*m) := form_run hp 741394 7 4 469165 10 7558272 4782969 m r125.1 r125.2 (by norm_num) (by norm_num)
  have up4 : P (6672545 + 68024448*m) ↔ P (4222471 + 43046721*m) := form_run hp 6672545 7 4 4222471 12 68024448 43046721 m r126.1 r126.2 (by norm_num) (by norm_num)
  have t4 : P (469165 + 4782969*m) ↔ P (4222471 + 43046721*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (236978452 + 2415919104*m) ↔ P (2132806067 + 21743271936*m) := by
    rw [← nine 236978452 2415919104 2132806067 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 236978452 2415919104 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 236978452 2415919104 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (236978452 + 2415919104*m) ↔ P (52130 + 531441*m) := form_run hp 236978452 28 10 52130 2 2415919104 531441 m r127.1 r127.2 (by norm_num) (by norm_num)
  have up5 : P (2132806067 + 21743271936*m) ↔ P (4222471 + 43046721*m) := form_run hp 2132806067 28 12 4222471 4 21743271936 43046721 m r128.1 r128.2 (by norm_num) (by norm_num)
  have t5 : P (4222471 + 43046721*m) ↔ P (52130 + 531441*m) := up5.symm.trans (q5.symm.trans lo5)
  have q6 : P (16662475 + 169869312*m) ↔ P (149962274 + 1528823808*m) := by
    rw [← nine 16662475 169869312 149962274 1528823808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 16662475 169869312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 16662475 169869312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (16662475 + 169869312*m) ↔ P (52130 + 531441*m) := form_run hp 16662475 21 8 52130 4 169869312 531441 m r129.1 r129.2 (by norm_num) (by norm_num)
  have up6 : P (149962274 + 1528823808*m) ↔ P (12667357 + 129140163*m) := form_run hp 149962274 21 11 12667357 6 1528823808 129140163 m r130.1 r130.2 (by norm_num) (by norm_num)
  have t6 : P (52130 + 531441*m) ↔ P (12667357 + 129140163*m) := lo6.symm.trans (q6.trans up6)
  have q7 : P (3702772 + 37748736*m) ↔ P (33324947 + 339738624*m) := by
    rw [← nine 3702772 37748736 33324947 339738624 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 3702772 37748736 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 3702772 37748736 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (3702772 + 37748736*m) ↔ P (4222466 + 43046721*m) := form_run hp 3702772 22 14 4222466 2 37748736 43046721 m r131.1 r131.2 (by norm_num) (by norm_num)
  have up7 : P (33324947 + 339738624*m) ↔ P (12667357 + 129140163*m) := form_run hp 33324947 22 13 12667357 4 339738624 129140163 m r132.1 r132.2 (by norm_num) (by norm_num)
  have t7 : P (12667357 + 129140163*m) ↔ P (4222466 + 43046721*m) := up7.symm.trans (q7.symm.trans lo7)
  rw [nine 473956372 4831838208 4265607347 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (s9.symm))))))))
end c1152_113

/-! ### Class n = 347 mod 1152  (B = 1455423508 + 4831838208 m), 1 helpers -/
namespace c1152_347
theorem r133 : shortcutStep^[29] 1455423508 = 1440704 ∧ oddc 29 1455423508 = 12 := by decide
theorem r134 : shortcutStep^[29] 13098811571 = 12966331 ∧ oddc 29 13098811571 = 12 := by decide
theorem r135 : shortcutStep^[29] 1455423499 = 1440704 ∧ oddc 29 1455423499 = 12 := by decide
theorem r136 : shortcutStep^[29] 13098811490 = 12966331 ∧ oddc 29 13098811490 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (1455423508 + 4831838208*m)) :
    P (1455423508 + 4831838208*m) ↔ P (9*(1455423508 + 4831838208*m) - 1) := by
  have hB : Bottom (1455423508 + 4831838208*m) := Or.inl ((mod_fact 1455423508 4831838208 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (1455423508 + 4831838208*m) ↔ P (1440704 + 4782969*m) := form_run hp 1455423508 29 12 1440704 2 4831838208 4782969 m r133.1 r133.2 (by norm_num) (by norm_num)
  have s9 : P (13098811571 + 43486543872*m) ↔ P (12966331 + 43046721*m) := form_run hp 13098811571 29 12 12966331 4 43486543872 43046721 m r134.1 r134.2 (by norm_num) (by norm_num)
  have q1 : P (1455423499 + 4831838208*m) ↔ P (13098811490 + 43486543872*m) := by
    rw [← nine 1455423499 4831838208 13098811490 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1455423499 4831838208 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1455423499 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (1455423499 + 4831838208*m) ↔ P (1440704 + 4782969*m) := form_run hp 1455423499 29 12 1440704 2 4831838208 4782969 m r135.1 r135.2 (by norm_num) (by norm_num)
  have up1 : P (13098811490 + 43486543872*m) ↔ P (12966331 + 43046721*m) := form_run hp 13098811490 29 12 12966331 4 43486543872 43046721 m r136.1 r136.2 (by norm_num) (by norm_num)
  have t1 : P (1440704 + 4782969*m) ↔ P (12966331 + 43046721*m) := lo1.symm.trans (q1.trans up1)
  rw [nine 1455423508 4831838208 13098811571 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (s9.symm))
end c1152_347

/-! ### Class n = 491 mod 1152  (B = 2059403284 + 4831838208 m), 1 helpers -/
namespace c1152_491
theorem r137 : shortcutStep^[29] 2059403284 = 679525 ∧ oddc 29 2059403284 = 11 := by decide
theorem r138 : shortcutStep^[29] 18534629555 = 6115724 ∧ oddc 29 18534629555 = 11 := by decide
theorem r139 : shortcutStep^[27] 1544552587 = 6115724 ∧ oddc 27 1544552587 = 12 := by decide
theorem r140 : shortcutStep^[27] 13900973282 = 679525 ∧ oddc 27 13900973282 = 8 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (2059403284 + 4831838208*m)) :
    P (2059403284 + 4831838208*m) ↔ P (9*(2059403284 + 4831838208*m) - 1) := by
  have hB : Bottom (2059403284 + 4831838208*m) := Or.inl ((mod_fact 2059403284 4831838208 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (2059403284 + 4831838208*m) ↔ P (679525 + 1594323*m) := form_run hp 2059403284 29 11 679525 2 4831838208 1594323 m r137.1 r137.2 (by norm_num) (by norm_num)
  have s9 : P (18534629555 + 43486543872*m) ↔ P (6115724 + 14348907*m) := form_run hp 18534629555 29 11 6115724 4 43486543872 14348907 m r138.1 r138.2 (by norm_num) (by norm_num)
  have q1 : P (1544552587 + 3623878656*m) ↔ P (13900973282 + 32614907904*m) := by
    rw [← nine 1544552587 3623878656 13900973282 32614907904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1544552587 3623878656 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1544552587 3623878656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (1544552587 + 3623878656*m) ↔ P (6115724 + 14348907*m) := form_run hp 1544552587 27 12 6115724 3 3623878656 14348907 m r139.1 r139.2 (by norm_num) (by norm_num)
  have up1 : P (13900973282 + 32614907904*m) ↔ P (679525 + 1594323*m) := form_run hp 13900973282 27 8 679525 5 32614907904 1594323 m r140.1 r140.2 (by norm_num) (by norm_num)
  have t1 : P (679525 + 1594323*m) ↔ P (6115724 + 14348907*m) := up1.symm.trans (q1.symm.trans lo1)
  rw [nine 2059403284 4831838208 18534629555 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (s9.symm))
end c1152_491

/-! ### Class n = 545 mod 1152  (B = 2285895700 + 4831838208 m), 5 helpers -/
namespace c1152_545
theorem r141 : shortcutStep^[29] 2285895700 = 754259 ∧ oddc 29 2285895700 = 11 := by decide
theorem r142 : shortcutStep^[29] 20573061299 = 20364986 ∧ oddc 29 20573061299 = 12 := by decide
theorem r143 : shortcutStep^[21] 241090651 = 549854813 ∧ oddc 21 241090651 = 14 := by decide
theorem r144 : shortcutStep^[21] 2169815858 = 754259 ∧ oddc 21 2169815858 = 6 := by decide
theorem r145 : shortcutStep^[23] 964362610 = 61094981 ∧ oddc 23 964362610 = 12 := by decide
theorem r146 : shortcutStep^[23] 8679263489 = 549854813 ∧ oddc 23 8679263489 = 12 := by decide
theorem r147 : shortcutStep^[26] 857211211 = 2262779 ∧ oddc 26 857211211 = 11 := by decide
theorem r148 : shortcutStep^[26] 7714900898 = 61094981 ∧ oddc 26 7714900898 = 12 := by decide
theorem r149 : shortcutStep^[28] 1142948107 = 2262779 ∧ oddc 28 1142948107 = 12 := by decide
theorem r150 : shortcutStep^[28] 10286532962 = 6788330 ∧ oddc 28 10286532962 = 11 := by decide
theorem r151 : shortcutStep^[29] 2285895691 = 6788330 ∧ oddc 29 2285895691 = 13 := by decide
theorem r152 : shortcutStep^[29] 20573061218 = 20364986 ∧ oddc 29 20573061218 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (2285895700 + 4831838208*m)) :
    P (2285895700 + 4831838208*m) ↔ P (9*(2285895700 + 4831838208*m) - 1) := by
  have hB : Bottom (2285895700 + 4831838208*m) := Or.inl ((mod_fact 2285895700 4831838208 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (2285895700 + 4831838208*m) ↔ P (754259 + 1594323*m) := form_run hp 2285895700 29 11 754259 2 4831838208 1594323 m r141.1 r141.2 (by norm_num) (by norm_num)
  have s9 : P (20573061299 + 43486543872*m) ↔ P (20364986 + 43046721*m) := form_run hp 20573061299 29 12 20364986 4 43486543872 43046721 m r142.1 r142.2 (by norm_num) (by norm_num)
  have q1 : P (241090651 + 509607936*m) ↔ P (2169815858 + 4586471424*m) := by
    rw [← nine 241090651 509607936 2169815858 4586471424 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 241090651 509607936 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 241090651 509607936 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (241090651 + 509607936*m) ↔ P (549854813 + 1162261467*m) := form_run hp 241090651 21 14 549854813 5 509607936 1162261467 m r143.1 r143.2 (by norm_num) (by norm_num)
  have up1 : P (2169815858 + 4586471424*m) ↔ P (754259 + 1594323*m) := form_run hp 2169815858 21 6 754259 7 4586471424 1594323 m r144.1 r144.2 (by norm_num) (by norm_num)
  have t1 : P (754259 + 1594323*m) ↔ P (549854813 + 1162261467*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (964362610 + 2038431744*m) ↔ P (8679263489 + 18345885696*m) := by
    rw [← nine 964362610 2038431744 8679263489 18345885696 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 964362610 2038431744 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 964362610 2038431744 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (964362610 + 2038431744*m) ↔ P (61094981 + 129140163*m) := form_run hp 964362610 23 12 61094981 5 2038431744 129140163 m r145.1 r145.2 (by norm_num) (by norm_num)
  have up2 : P (8679263489 + 18345885696*m) ↔ P (549854813 + 1162261467*m) := form_run hp 8679263489 23 12 549854813 7 18345885696 1162261467 m r146.1 r146.2 (by norm_num) (by norm_num)
  have t2 : P (549854813 + 1162261467*m) ↔ P (61094981 + 129140163*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (857211211 + 1811939328*m) ↔ P (7714900898 + 16307453952*m) := by
    rw [← nine 857211211 1811939328 7714900898 16307453952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 857211211 1811939328 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 857211211 1811939328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (857211211 + 1811939328*m) ↔ P (2262779 + 4782969*m) := form_run hp 857211211 26 11 2262779 3 1811939328 4782969 m r147.1 r147.2 (by norm_num) (by norm_num)
  have up3 : P (7714900898 + 16307453952*m) ↔ P (61094981 + 129140163*m) := form_run hp 7714900898 26 12 61094981 5 16307453952 129140163 m r148.1 r148.2 (by norm_num) (by norm_num)
  have t3 : P (61094981 + 129140163*m) ↔ P (2262779 + 4782969*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (1142948107 + 2415919104*m) ↔ P (10286532962 + 21743271936*m) := by
    rw [← nine 1142948107 2415919104 10286532962 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1142948107 2415919104 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1142948107 2415919104 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (1142948107 + 2415919104*m) ↔ P (2262779 + 4782969*m) := form_run hp 1142948107 28 12 2262779 2 2415919104 4782969 m r149.1 r149.2 (by norm_num) (by norm_num)
  have up4 : P (10286532962 + 21743271936*m) ↔ P (6788330 + 14348907*m) := form_run hp 10286532962 28 11 6788330 4 21743271936 14348907 m r150.1 r150.2 (by norm_num) (by norm_num)
  have t4 : P (2262779 + 4782969*m) ↔ P (6788330 + 14348907*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (2285895691 + 4831838208*m) ↔ P (20573061218 + 43486543872*m) := by
    rw [← nine 2285895691 4831838208 20573061218 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2285895691 4831838208 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2285895691 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (2285895691 + 4831838208*m) ↔ P (6788330 + 14348907*m) := form_run hp 2285895691 29 13 6788330 2 4831838208 14348907 m r151.1 r151.2 (by norm_num) (by norm_num)
  have up5 : P (20573061218 + 43486543872*m) ↔ P (20364986 + 43046721*m) := form_run hp 20573061218 29 12 20364986 4 43486543872 43046721 m r152.1 r152.2 (by norm_num) (by norm_num)
  have t5 : P (6788330 + 14348907*m) ↔ P (20364986 + 43046721*m) := lo5.symm.trans (q5.trans up5)
  rw [nine 2285895700 4831838208 20573061299 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (s9.symm))))))
end c1152_545

/-! ### Class n = 905 mod 1152  (B = 3795845140 + 4831838208 m), 3 helpers -/
namespace c1152_905
theorem r153 : shortcutStep^[29] 3795845140 = 33817094 ∧ oddc 29 3795845140 = 14 := by decide
theorem r154 : shortcutStep^[29] 34162606259 = 3757454 ∧ oddc 29 34162606259 = 10 := by decide
theorem r155 : shortcutStep^[25] 2135163412 = 139165 ∧ oddc 25 2135163412 = 7 := by decide
theorem r156 : shortcutStep^[25] 19216470707 = 33817094 ∧ oddc 25 19216470707 = 10 := by decide
theorem r157 : shortcutStep^[20] 66723787 = 139165 ∧ oddc 20 66723787 = 7 := by decide
theorem r158 : shortcutStep^[20] 600514082 = 11272355 ∧ oddc 20 600514082 = 9 := by decide
theorem r159 : shortcutStep^[17] 75064267 = 3757454 ∧ oddc 17 75064267 = 8 := by decide
theorem r160 : shortcutStep^[17] 675578402 = 11272355 ∧ oddc 17 675578402 = 7 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (3795845140 + 4831838208*m)) :
    P (3795845140 + 4831838208*m) ↔ P (9*(3795845140 + 4831838208*m) - 1) := by
  have hB : Bottom (3795845140 + 4831838208*m) := Or.inl ((mod_fact 3795845140 4831838208 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (3795845140 + 4831838208*m) ↔ P (33817094 + 43046721*m) := form_run hp 3795845140 29 14 33817094 2 4831838208 43046721 m r153.1 r153.2 (by norm_num) (by norm_num)
  have s9 : P (34162606259 + 43486543872*m) ↔ P (3757454 + 4782969*m) := form_run hp 34162606259 29 10 3757454 4 43486543872 4782969 m r154.1 r154.2 (by norm_num) (by norm_num)
  have q1 : P (2135163412 + 2717908992*m) ↔ P (19216470707 + 24461180928*m) := by
    rw [← nine 2135163412 2717908992 19216470707 24461180928 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 2135163412 2717908992 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 2135163412 2717908992 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (2135163412 + 2717908992*m) ↔ P (139165 + 177147*m) := form_run hp 2135163412 25 7 139165 4 2717908992 177147 m r155.1 r155.2 (by norm_num) (by norm_num)
  have up1 : P (19216470707 + 24461180928*m) ↔ P (33817094 + 43046721*m) := form_run hp 19216470707 25 10 33817094 6 24461180928 43046721 m r156.1 r156.2 (by norm_num) (by norm_num)
  have t1 : P (33817094 + 43046721*m) ↔ P (139165 + 177147*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (66723787 + 84934656*m) ↔ P (600514082 + 764411904*m) := by
    rw [← nine 66723787 84934656 600514082 764411904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 66723787 84934656 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 66723787 84934656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (66723787 + 84934656*m) ↔ P (139165 + 177147*m) := form_run hp 66723787 20 7 139165 4 84934656 177147 m r157.1 r157.2 (by norm_num) (by norm_num)
  have up2 : P (600514082 + 764411904*m) ↔ P (11272355 + 14348907*m) := form_run hp 600514082 20 9 11272355 6 764411904 14348907 m r158.1 r158.2 (by norm_num) (by norm_num)
  have t2 : P (139165 + 177147*m) ↔ P (11272355 + 14348907*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (75064267 + 95551488*m) ↔ P (675578402 + 859963392*m) := by
    rw [← nine 75064267 95551488 675578402 859963392 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 75064267 95551488 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 75064267 95551488 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (75064267 + 95551488*m) ↔ P (3757454 + 4782969*m) := form_run hp 75064267 17 8 3757454 6 95551488 4782969 m r159.1 r159.2 (by norm_num) (by norm_num)
  have up3 : P (675578402 + 859963392*m) ↔ P (11272355 + 14348907*m) := form_run hp 675578402 17 7 11272355 8 859963392 14348907 m r160.1 r160.2 (by norm_num) (by norm_num)
  have t3 : P (11272355 + 14348907*m) ↔ P (3757454 + 4782969*m) := up3.symm.trans (q3.symm.trans lo3)
  rw [nine 3795845140 4831838208 34162606259 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c1152_905

/-! ### Class n = 923 mod 1152  (B = 3871342612 + 4831838208 m), 5 helpers -/
namespace c1152_923
theorem r161 : shortcutStep^[29] 3871342612 = 11496566 ∧ oddc 29 3871342612 = 13 := by decide
theorem r162 : shortcutStep^[29] 34842083507 = 103469075 ∧ oddc 29 34842083507 = 13 := by decide
theorem r163 : shortcutStep^[24] 1088815339 = 310407284 ∧ oddc 24 1088815339 = 14 := by decide
theorem r164 : shortcutStep^[24] 9799338050 = 11496566 ∧ oddc 24 9799338050 = 9 := by decide
theorem r165 : shortcutStep^[22] 2449834507 = 310407284 ∧ oddc 22 2449834507 = 12 := by decide
theorem r166 : shortcutStep^[22] 22048510562 = 103469096 ∧ oddc 22 22048510562 = 9 := by decide
theorem r167 : shortcutStep^[25] 725876875 = 103469096 ∧ oddc 25 725876875 = 14 := by decide
theorem r168 : shortcutStep^[25] 6532891874 = 3832190 ∧ oddc 25 6532891874 = 9 := by decide
theorem r169 : shortcutStep^[21] 136101835 = 3832190 ∧ oddc 21 136101835 = 10 := by decide
theorem r170 : shortcutStep^[21] 1224916514 = 103469035 ∧ oddc 21 1224916514 = 11 := by decide
theorem r171 : shortcutStep^[22] 30244852 = 103469075 ∧ oddc 22 30244852 = 15 := by decide
theorem r172 : shortcutStep^[22] 272203667 = 103469035 ∧ oddc 22 272203667 = 13 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (3871342612 + 4831838208*m)) :
    P (3871342612 + 4831838208*m) ↔ P (9*(3871342612 + 4831838208*m) - 1) := by
  have hB : Bottom (3871342612 + 4831838208*m) := Or.inl ((mod_fact 3871342612 4831838208 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (3871342612 + 4831838208*m) ↔ P (11496566 + 14348907*m) := form_run hp 3871342612 29 13 11496566 2 4831838208 14348907 m r161.1 r161.2 (by norm_num) (by norm_num)
  have s9 : P (34842083507 + 43486543872*m) ↔ P (103469075 + 129140163*m) := form_run hp 34842083507 29 13 103469075 4 43486543872 129140163 m r162.1 r162.2 (by norm_num) (by norm_num)
  have q1 : P (1088815339 + 1358954496*m) ↔ P (9799338050 + 12230590464*m) := by
    rw [← nine 1088815339 1358954496 9799338050 12230590464 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1088815339 1358954496 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1088815339 1358954496 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (1088815339 + 1358954496*m) ↔ P (310407284 + 387420489*m) := form_run hp 1088815339 24 14 310407284 4 1358954496 387420489 m r163.1 r163.2 (by norm_num) (by norm_num)
  have up1 : P (9799338050 + 12230590464*m) ↔ P (11496566 + 14348907*m) := form_run hp 9799338050 24 9 11496566 6 12230590464 14348907 m r164.1 r164.2 (by norm_num) (by norm_num)
  have t1 : P (11496566 + 14348907*m) ↔ P (310407284 + 387420489*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (2449834507 + 3057647616*m) ↔ P (22048510562 + 27518828544*m) := by
    rw [← nine 2449834507 3057647616 22048510562 27518828544 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2449834507 3057647616 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2449834507 3057647616 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (2449834507 + 3057647616*m) ↔ P (310407284 + 387420489*m) := form_run hp 2449834507 22 12 310407284 6 3057647616 387420489 m r165.1 r165.2 (by norm_num) (by norm_num)
  have up2 : P (22048510562 + 27518828544*m) ↔ P (103469096 + 129140163*m) := form_run hp 22048510562 22 9 103469096 8 27518828544 129140163 m r166.1 r166.2 (by norm_num) (by norm_num)
  have t2 : P (310407284 + 387420489*m) ↔ P (103469096 + 129140163*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (725876875 + 905969664*m) ↔ P (6532891874 + 8153726976*m) := by
    rw [← nine 725876875 905969664 6532891874 8153726976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 725876875 905969664 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 725876875 905969664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (725876875 + 905969664*m) ↔ P (103469096 + 129140163*m) := form_run hp 725876875 25 14 103469096 3 905969664 129140163 m r167.1 r167.2 (by norm_num) (by norm_num)
  have up3 : P (6532891874 + 8153726976*m) ↔ P (3832190 + 4782969*m) := form_run hp 6532891874 25 9 3832190 5 8153726976 4782969 m r168.1 r168.2 (by norm_num) (by norm_num)
  have t3 : P (103469096 + 129140163*m) ↔ P (3832190 + 4782969*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (136101835 + 169869312*m) ↔ P (1224916514 + 1528823808*m) := by
    rw [← nine 136101835 169869312 1224916514 1528823808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 136101835 169869312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 136101835 169869312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (136101835 + 169869312*m) ↔ P (3832190 + 4782969*m) := form_run hp 136101835 21 10 3832190 4 169869312 4782969 m r169.1 r169.2 (by norm_num) (by norm_num)
  have up4 : P (1224916514 + 1528823808*m) ↔ P (103469035 + 129140163*m) := form_run hp 1224916514 21 11 103469035 6 1528823808 129140163 m r170.1 r170.2 (by norm_num) (by norm_num)
  have t4 : P (3832190 + 4782969*m) ↔ P (103469035 + 129140163*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (30244852 + 37748736*m) ↔ P (272203667 + 339738624*m) := by
    rw [← nine 30244852 37748736 272203667 339738624 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 30244852 37748736 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 30244852 37748736 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (30244852 + 37748736*m) ↔ P (103469075 + 129140163*m) := form_run hp 30244852 22 15 103469075 2 37748736 129140163 m r171.1 r171.2 (by norm_num) (by norm_num)
  have up5 : P (272203667 + 339738624*m) ↔ P (103469035 + 129140163*m) := form_run hp 272203667 22 13 103469035 4 339738624 129140163 m r172.1 r172.2 (by norm_num) (by norm_num)
  have t5 : P (103469035 + 129140163*m) ↔ P (103469075 + 129140163*m) := up5.symm.trans (q5.symm.trans lo5)
  rw [nine 3871342612 4831838208 34842083507 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (s9.symm))))))
end c1152_923

/-! ### Class n = 977 mod 1152  (B = 4097835028 + 4831838208 m), 6 helpers -/
namespace c1152_977
theorem r173 : shortcutStep^[29] 4097835028 = 450710 ∧ oddc 29 4097835028 = 10 := by decide
theorem r174 : shortcutStep^[29] 36880515251 = 109522520 ∧ oddc 29 36880515251 = 13 := by decide
theorem r175 : shortcutStep^[26] 512229394 = 450710 ∧ oddc 26 512229394 = 10 := by decide
theorem r176 : shortcutStep^[26] 4610064545 = 985702688 ∧ oddc 26 4610064545 = 15 := by decide
theorem r177 : shortcutStep^[22] 2593161307 = 985702688 ∧ oddc 22 2593161307 = 13 := by decide
theorem r178 : shortcutStep^[22] 23338451762 = 2957108060 ∧ oddc 22 23338451762 = 12 := by decide
theorem r179 : shortcutStep^[7] 519217876 = 12169169 ∧ oddc 7 519217876 = 1 := by decide
theorem r180 : shortcutStep^[7] 4672960883 = 2957108060 ∧ oddc 7 4672960883 = 4 := by decide
theorem r181 : shortcutStep^[19] 2917306162 = 12169169 ∧ oddc 19 2917306162 = 7 := by decide
theorem r182 : shortcutStep^[19] 26255755457 = 36507503 ∧ oddc 19 26255755457 = 6 := by decide
theorem r183 : shortcutStep^[20] 648290251 = 36507509 ∧ oddc 20 648290251 = 10 := by decide
theorem r184 : shortcutStep^[20] 5834612258 = 36507503 ∧ oddc 20 5834612258 = 8 := by decide
theorem r185 : shortcutStep^[29] 4097835019 = 36507509 ∧ oddc 29 4097835019 = 14 := by decide
theorem r186 : shortcutStep^[29] 36880515170 = 109522520 ∧ oddc 29 36880515170 = 13 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (4097835028 + 4831838208*m)) :
    P (4097835028 + 4831838208*m) ↔ P (9*(4097835028 + 4831838208*m) - 1) := by
  have hB : Bottom (4097835028 + 4831838208*m) := Or.inl ((mod_fact 4097835028 4831838208 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (4097835028 + 4831838208*m) ↔ P (450710 + 531441*m) := form_run hp 4097835028 29 10 450710 2 4831838208 531441 m r173.1 r173.2 (by norm_num) (by norm_num)
  have s9 : P (36880515251 + 43486543872*m) ↔ P (109522520 + 129140163*m) := form_run hp 36880515251 29 13 109522520 4 43486543872 129140163 m r174.1 r174.2 (by norm_num) (by norm_num)
  have q1 : P (512229394 + 603979776*m) ↔ P (4610064545 + 5435817984*m) := by
    rw [← nine 512229394 603979776 4610064545 5435817984 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 512229394 603979776 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 512229394 603979776 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (512229394 + 603979776*m) ↔ P (450710 + 531441*m) := form_run hp 512229394 26 10 450710 2 603979776 531441 m r175.1 r175.2 (by norm_num) (by norm_num)
  have up1 : P (4610064545 + 5435817984*m) ↔ P (985702688 + 1162261467*m) := form_run hp 4610064545 26 15 985702688 4 5435817984 1162261467 m r176.1 r176.2 (by norm_num) (by norm_num)
  have t1 : P (450710 + 531441*m) ↔ P (985702688 + 1162261467*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (2593161307 + 3057647616*m) ↔ P (23338451762 + 27518828544*m) := by
    rw [← nine 2593161307 3057647616 23338451762 27518828544 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2593161307 3057647616 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2593161307 3057647616 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (2593161307 + 3057647616*m) ↔ P (985702688 + 1162261467*m) := form_run hp 2593161307 22 13 985702688 6 3057647616 1162261467 m r177.1 r177.2 (by norm_num) (by norm_num)
  have up2 : P (23338451762 + 27518828544*m) ↔ P (2957108060 + 3486784401*m) := form_run hp 23338451762 22 12 2957108060 8 27518828544 3486784401 m r178.1 r178.2 (by norm_num) (by norm_num)
  have t2 : P (985702688 + 1162261467*m) ↔ P (2957108060 + 3486784401*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (519217876 + 612220032*m) ↔ P (4672960883 + 5509980288*m) := by
    rw [← nine 519217876 612220032 4672960883 5509980288 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 519217876 612220032 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 519217876 612220032 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (519217876 + 612220032*m) ↔ P (12169169 + 14348907*m) := form_run hp 519217876 7 1 12169169 14 612220032 14348907 m r179.1 r179.2 (by norm_num) (by norm_num)
  have up3 : P (4672960883 + 5509980288*m) ↔ P (2957108060 + 3486784401*m) := form_run hp 4672960883 7 4 2957108060 16 5509980288 3486784401 m r180.1 r180.2 (by norm_num) (by norm_num)
  have t3 : P (2957108060 + 3486784401*m) ↔ P (12169169 + 14348907*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (2917306162 + 3439853568*m) ↔ P (26255755457 + 30958682112*m) := by
    rw [← nine 2917306162 3439853568 26255755457 30958682112 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 2917306162 3439853568 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2917306162 3439853568 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (2917306162 + 3439853568*m) ↔ P (12169169 + 14348907*m) := form_run hp 2917306162 19 7 12169169 8 3439853568 14348907 m r181.1 r181.2 (by norm_num) (by norm_num)
  have up4 : P (26255755457 + 30958682112*m) ↔ P (36507503 + 43046721*m) := form_run hp 26255755457 19 6 36507503 10 30958682112 43046721 m r182.1 r182.2 (by norm_num) (by norm_num)
  have t4 : P (12169169 + 14348907*m) ↔ P (36507503 + 43046721*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (648290251 + 764411904*m) ↔ P (5834612258 + 6879707136*m) := by
    rw [← nine 648290251 764411904 5834612258 6879707136 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 648290251 764411904 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 648290251 764411904 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (648290251 + 764411904*m) ↔ P (36507509 + 43046721*m) := form_run hp 648290251 20 10 36507509 6 764411904 43046721 m r183.1 r183.2 (by norm_num) (by norm_num)
  have up5 : P (5834612258 + 6879707136*m) ↔ P (36507503 + 43046721*m) := form_run hp 5834612258 20 8 36507503 8 6879707136 43046721 m r184.1 r184.2 (by norm_num) (by norm_num)
  have t5 : P (36507503 + 43046721*m) ↔ P (36507509 + 43046721*m) := up5.symm.trans (q5.symm.trans lo5)
  have q6 : P (4097835019 + 4831838208*m) ↔ P (36880515170 + 43486543872*m) := by
    rw [← nine 4097835019 4831838208 36880515170 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 4097835019 4831838208 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 4097835019 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (4097835019 + 4831838208*m) ↔ P (36507509 + 43046721*m) := form_run hp 4097835019 29 14 36507509 2 4831838208 43046721 m r185.1 r185.2 (by norm_num) (by norm_num)
  have up6 : P (36880515170 + 43486543872*m) ↔ P (109522520 + 129140163*m) := form_run hp 36880515170 29 13 109522520 4 43486543872 129140163 m r186.1 r186.2 (by norm_num) (by norm_num)
  have t6 : P (36507509 + 43046721*m) ↔ P (109522520 + 129140163*m) := lo6.symm.trans (q6.trans up6)
  rw [nine 4097835028 4831838208 36880515251 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (s9.symm)))))))
end c1152_977

/-! ### Class n = 995 mod 1152  (B = 4173332500 + 4831838208 m), 3 helpers -/
namespace c1152_995
theorem r187 : shortcutStep^[29] 4173332500 = 4131125 ∧ oddc 29 4173332500 = 12 := by decide
theorem r188 : shortcutStep^[29] 37559992499 = 111540334 ∧ oddc 29 37559992499 = 13 := by decide
theorem r189 : shortcutStep^[21] 146718667 = 4131125 ∧ oddc 21 146718667 = 10 := by decide
theorem r190 : shortcutStep^[21] 1320468002 = 4131122 ∧ oddc 21 1320468002 = 8 := by decide
theorem r191 : shortcutStep^[22] 32604148 = 12393371 ∧ oddc 22 32604148 = 13 := by decide
theorem r192 : shortcutStep^[22] 293437331 = 4131122 ∧ oddc 22 293437331 = 10 := by decide
theorem r193 : shortcutStep^[29] 4173332491 = 12393371 ∧ oddc 29 4173332491 = 13 := by decide
theorem r194 : shortcutStep^[29] 37559992418 = 111540334 ∧ oddc 29 37559992418 = 13 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (4173332500 + 4831838208*m)) :
    P (4173332500 + 4831838208*m) ↔ P (9*(4173332500 + 4831838208*m) - 1) := by
  have hB : Bottom (4173332500 + 4831838208*m) := Or.inl ((mod_fact 4173332500 4831838208 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (4173332500 + 4831838208*m) ↔ P (4131125 + 4782969*m) := form_run hp 4173332500 29 12 4131125 2 4831838208 4782969 m r187.1 r187.2 (by norm_num) (by norm_num)
  have s9 : P (37559992499 + 43486543872*m) ↔ P (111540334 + 129140163*m) := form_run hp 37559992499 29 13 111540334 4 43486543872 129140163 m r188.1 r188.2 (by norm_num) (by norm_num)
  have q1 : P (146718667 + 169869312*m) ↔ P (1320468002 + 1528823808*m) := by
    rw [← nine 146718667 169869312 1320468002 1528823808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 146718667 169869312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 146718667 169869312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (146718667 + 169869312*m) ↔ P (4131125 + 4782969*m) := form_run hp 146718667 21 10 4131125 4 169869312 4782969 m r189.1 r189.2 (by norm_num) (by norm_num)
  have up1 : P (1320468002 + 1528823808*m) ↔ P (4131122 + 4782969*m) := form_run hp 1320468002 21 8 4131122 6 1528823808 4782969 m r190.1 r190.2 (by norm_num) (by norm_num)
  have t1 : P (4131125 + 4782969*m) ↔ P (4131122 + 4782969*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (32604148 + 37748736*m) ↔ P (293437331 + 339738624*m) := by
    rw [← nine 32604148 37748736 293437331 339738624 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 32604148 37748736 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 32604148 37748736 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (32604148 + 37748736*m) ↔ P (12393371 + 14348907*m) := form_run hp 32604148 22 13 12393371 2 37748736 14348907 m r191.1 r191.2 (by norm_num) (by norm_num)
  have up2 : P (293437331 + 339738624*m) ↔ P (4131122 + 4782969*m) := form_run hp 293437331 22 10 4131122 4 339738624 4782969 m r192.1 r192.2 (by norm_num) (by norm_num)
  have t2 : P (4131122 + 4782969*m) ↔ P (12393371 + 14348907*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (4173332491 + 4831838208*m) ↔ P (37559992418 + 43486543872*m) := by
    rw [← nine 4173332491 4831838208 37559992418 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 4173332491 4831838208 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 4173332491 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (4173332491 + 4831838208*m) ↔ P (12393371 + 14348907*m) := form_run hp 4173332491 29 13 12393371 2 4831838208 14348907 m r193.1 r193.2 (by norm_num) (by norm_num)
  have up3 : P (37559992418 + 43486543872*m) ↔ P (111540334 + 129140163*m) := form_run hp 37559992418 29 13 111540334 4 43486543872 129140163 m r194.1 r194.2 (by norm_num) (by norm_num)
  have t3 : P (12393371 + 14348907*m) ↔ P (111540334 + 129140163*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 4173332500 4831838208 37559992499 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c1152_995

end CollatzConjecture.ThreeRow224Height20p2
