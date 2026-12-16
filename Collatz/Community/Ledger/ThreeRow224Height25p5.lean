import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 224 at the original Three wallet, exact height 25: class theorems, part 5 of 6

Generated chain certificates consumed by `ThreeRow224Height25.q224_height25`; see that file. -/

namespace CollatzConjecture.ThreeRow224Height25p5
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

/-! ### Class n = 4879 mod 18432  (B = 654848294932 + 2473901162496 m), 3 helpers -/
namespace c18432_4879
theorem r429 : shortcutStep^[38] 654848294932 = 922961216 ∧ oddc 38 654848294932 = 18 := by decide
theorem r430 : shortcutStep^[38] 5893634654387 = 74759858333 ∧ oddc 38 5893634654387 = 20 := by decide
theorem r431 : shortcutStep^[12] 1728600427 = 922961216 ∧ oddc 12 1728600427 = 7 := by decide
theorem r432 : shortcutStep^[12] 15557403842 = 2768883644 ∧ oddc 12 15557403842 = 6 := by decide
theorem r433 : shortcutStep^[30] 207198093403 = 8306650928 ∧ oddc 30 207198093403 = 16 := by decide
theorem r434 : shortcutStep^[30] 1864782840626 = 2768883644 ∧ oddc 30 1864782840626 = 13 := by decide
theorem r435 : shortcutStep^[38] 654848294923 = 8306650928 ∧ oddc 38 654848294923 = 20 := by decide
theorem r436 : shortcutStep^[38] 5893634654306 = 74759858333 ∧ oddc 38 5893634654306 = 20 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (654848294932 + 2473901162496*m)) :
    P (654848294932 + 2473901162496*m) ↔ P (9*(654848294932 + 2473901162496*m) - 1) := by
  have hB : Bottom (654848294932 + 2473901162496*m) := Or.inl ((mod_fact 654848294932 2473901162496 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (654848294932 + 2473901162496*m) ↔ P (922961216 + 3486784401*m) := form_run hp 654848294932 38 18 922961216 2 2473901162496 3486784401 m r429.1 r429.2 (by norm_num) (by norm_num)
  have s9 : P (5893634654387 + 22265110462464*m) ↔ P (74759858333 + 282429536481*m) := form_run hp 5893634654387 38 20 74759858333 4 22265110462464 282429536481 m r430.1 r430.2 (by norm_num) (by norm_num)
  have q1 : P (1728600427 + 6530347008*m) ↔ P (15557403842 + 58773123072*m) := by
    rw [← nine 1728600427 6530347008 15557403842 58773123072 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1728600427 6530347008 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1728600427 6530347008 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (1728600427 + 6530347008*m) ↔ P (922961216 + 3486784401*m) := form_run hp 1728600427 12 7 922961216 13 6530347008 3486784401 m r431.1 r431.2 (by norm_num) (by norm_num)
  have up1 : P (15557403842 + 58773123072*m) ↔ P (2768883644 + 10460353203*m) := form_run hp 15557403842 12 6 2768883644 15 58773123072 10460353203 m r432.1 r432.2 (by norm_num) (by norm_num)
  have t1 : P (922961216 + 3486784401*m) ↔ P (2768883644 + 10460353203*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (207198093403 + 782757789696*m) ↔ P (1864782840626 + 7044820107264*m) := by
    rw [← nine 207198093403 782757789696 1864782840626 7044820107264 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 207198093403 782757789696 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 207198093403 782757789696 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (207198093403 + 782757789696*m) ↔ P (8306650928 + 31381059609*m) := form_run hp 207198093403 30 16 8306650928 6 782757789696 31381059609 m r433.1 r433.2 (by norm_num) (by norm_num)
  have up2 : P (1864782840626 + 7044820107264*m) ↔ P (2768883644 + 10460353203*m) := form_run hp 1864782840626 30 13 2768883644 8 7044820107264 10460353203 m r434.1 r434.2 (by norm_num) (by norm_num)
  have t2 : P (2768883644 + 10460353203*m) ↔ P (8306650928 + 31381059609*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (654848294923 + 2473901162496*m) ↔ P (5893634654306 + 22265110462464*m) := by
    rw [← nine 654848294923 2473901162496 5893634654306 22265110462464 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 654848294923 2473901162496 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 654848294923 2473901162496 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (654848294923 + 2473901162496*m) ↔ P (8306650928 + 31381059609*m) := form_run hp 654848294923 38 20 8306650928 2 2473901162496 31381059609 m r435.1 r435.2 (by norm_num) (by norm_num)
  have up3 : P (5893634654306 + 22265110462464*m) ↔ P (74759858333 + 282429536481*m) := form_run hp 5893634654306 38 20 74759858333 4 22265110462464 282429536481 m r436.1 r436.2 (by norm_num) (by norm_num)
  have t3 : P (8306650928 + 31381059609*m) ↔ P (74759858333 + 282429536481*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 654848294932 2473901162496 5893634654387 22265110462464 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c18432_4879

/-! ### Class n = 8047 mod 18432  (B = 1080050057236 + 2473901162496 m), 3 helpers -/
namespace c18432_8047
theorem r437 : shortcutStep^[38] 1080050057236 = 4566756854 ∧ oddc 38 1080050057236 = 19 := by decide
theorem r438 : shortcutStep^[38] 9720450515123 = 123302434913 ∧ oddc 38 9720450515123 = 20 := by decide
theorem r439 : shortcutStep^[34] 202509385876 = 56379716 ∧ oddc 34 202509385876 = 14 := by decide
theorem r440 : shortcutStep^[34] 1822584472883 = 4566756854 ∧ oddc 34 1822584472883 = 16 := by decide
theorem r441 : shortcutStep^[35] 405018771499 = 56379716 ∧ oddc 35 405018771499 = 14 := by decide
theorem r442 : shortcutStep^[35] 3645168943490 = 369907304741 ∧ oddc 35 3645168943490 = 20 := by decide
theorem r443 : shortcutStep^[17] 821089099675 = 369907304741 ∧ oddc 17 821089099675 = 10 := by decide
theorem r444 : shortcutStep^[17] 7389801897074 = 123302434913 ∧ oddc 17 7389801897074 = 7 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (1080050057236 + 2473901162496*m)) :
    P (1080050057236 + 2473901162496*m) ↔ P (9*(1080050057236 + 2473901162496*m) - 1) := by
  have hB : Bottom (1080050057236 + 2473901162496*m) := Or.inl ((mod_fact 1080050057236 2473901162496 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (1080050057236 + 2473901162496*m) ↔ P (4566756854 + 10460353203*m) := form_run hp 1080050057236 38 19 4566756854 2 2473901162496 10460353203 m r437.1 r437.2 (by norm_num) (by norm_num)
  have s9 : P (9720450515123 + 22265110462464*m) ↔ P (123302434913 + 282429536481*m) := form_run hp 9720450515123 38 20 123302434913 4 22265110462464 282429536481 m r438.1 r438.2 (by norm_num) (by norm_num)
  have q1 : P (202509385876 + 463856467968*m) ↔ P (1822584472883 + 4174708211712*m) := by
    rw [← nine 202509385876 463856467968 1822584472883 4174708211712 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 202509385876 463856467968 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 202509385876 463856467968 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (202509385876 + 463856467968*m) ↔ P (56379716 + 129140163*m) := form_run hp 202509385876 34 14 56379716 3 463856467968 129140163 m r439.1 r439.2 (by norm_num) (by norm_num)
  have up1 : P (1822584472883 + 4174708211712*m) ↔ P (4566756854 + 10460353203*m) := form_run hp 1822584472883 34 16 4566756854 5 4174708211712 10460353203 m r440.1 r440.2 (by norm_num) (by norm_num)
  have t1 : P (4566756854 + 10460353203*m) ↔ P (56379716 + 129140163*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (405018771499 + 927712935936*m) ↔ P (3645168943490 + 8349416423424*m) := by
    rw [← nine 405018771499 927712935936 3645168943490 8349416423424 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 405018771499 927712935936 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 405018771499 927712935936 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (405018771499 + 927712935936*m) ↔ P (56379716 + 129140163*m) := form_run hp 405018771499 35 14 56379716 3 927712935936 129140163 m r441.1 r441.2 (by norm_num) (by norm_num)
  have up2 : P (3645168943490 + 8349416423424*m) ↔ P (369907304741 + 847288609443*m) := form_run hp 3645168943490 35 20 369907304741 5 8349416423424 847288609443 m r442.1 r442.2 (by norm_num) (by norm_num)
  have t2 : P (56379716 + 129140163*m) ↔ P (369907304741 + 847288609443*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (821089099675 + 1880739938304*m) ↔ P (7389801897074 + 16926659444736*m) := by
    rw [← nine 821089099675 1880739938304 7389801897074 16926659444736 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 821089099675 1880739938304 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 821089099675 1880739938304 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (821089099675 + 1880739938304*m) ↔ P (369907304741 + 847288609443*m) := form_run hp 821089099675 17 10 369907304741 15 1880739938304 847288609443 m r443.1 r443.2 (by norm_num) (by norm_num)
  have up3 : P (7389801897074 + 16926659444736*m) ↔ P (123302434913 + 282429536481*m) := form_run hp 7389801897074 17 7 123302434913 17 16926659444736 282429536481 m r444.1 r444.2 (by norm_num) (by norm_num)
  have t3 : P (369907304741 + 847288609443*m) ↔ P (123302434913 + 282429536481*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 1080050057236 2473901162496 9720450515123 22265110462464 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c18432_8047

/-! ### Class n = 13231 mod 18432  (B = 1775834759188 + 2473901162496 m), 3 helpers -/
namespace c18432_13231
theorem r445 : shortcutStep^[38] 1775834759188 = 834303466 ∧ oddc 38 1775834759188 = 17 := by decide
theorem r446 : shortcutStep^[38] 15982512832691 = 7508731187 ∧ oddc 38 15982512832691 = 17 := by decide
theorem r447 : shortcutStep^[35] 221979345067 = 834303466 ∧ oddc 35 221979345067 = 17 := by decide
theorem r448 : shortcutStep^[35] 1997814105602 = 278101156 ∧ oddc 35 1997814105602 = 14 := by decide
theorem r449 : shortcutStep^[33] 1498360578292 = 278101156 ∧ oddc 33 1498360578292 = 13 := by decide
theorem r450 : shortcutStep^[33] 13485245204627 = 2502910396 ∧ oddc 33 13485245204627 = 13 := by decide
theorem r451 : shortcutStep^[32] 83242254322 = 7508731187 ∧ oddc 32 83242254322 = 18 := by decide
theorem r452 : shortcutStep^[32] 749180288897 = 2502910396 ∧ oddc 32 749180288897 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (1775834759188 + 2473901162496*m)) :
    P (1775834759188 + 2473901162496*m) ↔ P (9*(1775834759188 + 2473901162496*m) - 1) := by
  have hB : Bottom (1775834759188 + 2473901162496*m) := Or.inl ((mod_fact 1775834759188 2473901162496 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (1775834759188 + 2473901162496*m) ↔ P (834303466 + 1162261467*m) := form_run hp 1775834759188 38 17 834303466 2 2473901162496 1162261467 m r445.1 r445.2 (by norm_num) (by norm_num)
  have s9 : P (15982512832691 + 22265110462464*m) ↔ P (7508731187 + 10460353203*m) := form_run hp 15982512832691 38 17 7508731187 4 22265110462464 10460353203 m r446.1 r446.2 (by norm_num) (by norm_num)
  have q1 : P (221979345067 + 309237645312*m) ↔ P (1997814105602 + 2783138807808*m) := by
    rw [← nine 221979345067 309237645312 1997814105602 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 221979345067 309237645312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 221979345067 309237645312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (221979345067 + 309237645312*m) ↔ P (834303466 + 1162261467*m) := form_run hp 221979345067 35 17 834303466 2 309237645312 1162261467 m r447.1 r447.2 (by norm_num) (by norm_num)
  have up1 : P (1997814105602 + 2783138807808*m) ↔ P (278101156 + 387420489*m) := form_run hp 1997814105602 35 14 278101156 4 2783138807808 387420489 m r448.1 r448.2 (by norm_num) (by norm_num)
  have t1 : P (834303466 + 1162261467*m) ↔ P (278101156 + 387420489*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (1498360578292 + 2087354105856*m) ↔ P (13485245204627 + 18786186952704*m) := by
    rw [← nine 1498360578292 2087354105856 13485245204627 18786186952704 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1498360578292 2087354105856 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1498360578292 2087354105856 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (1498360578292 + 2087354105856*m) ↔ P (278101156 + 387420489*m) := form_run hp 1498360578292 33 13 278101156 5 2087354105856 387420489 m r449.1 r449.2 (by norm_num) (by norm_num)
  have up2 : P (13485245204627 + 18786186952704*m) ↔ P (2502910396 + 3486784401*m) := form_run hp 13485245204627 33 13 2502910396 7 18786186952704 3486784401 m r450.1 r450.2 (by norm_num) (by norm_num)
  have t2 : P (278101156 + 387420489*m) ↔ P (2502910396 + 3486784401*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (83242254322 + 115964116992*m) ↔ P (749180288897 + 1043677052928*m) := by
    rw [← nine 83242254322 115964116992 749180288897 1043677052928 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 83242254322 115964116992 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 83242254322 115964116992 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (83242254322 + 115964116992*m) ↔ P (7508731187 + 10460353203*m) := form_run hp 83242254322 32 18 7508731187 3 115964116992 10460353203 m r451.1 r451.2 (by norm_num) (by norm_num)
  have up3 : P (749180288897 + 1043677052928*m) ↔ P (2502910396 + 3486784401*m) := form_run hp 749180288897 32 15 2502910396 5 1043677052928 3486784401 m r452.1 r452.2 (by norm_num) (by norm_num)
  have t3 : P (2502910396 + 3486784401*m) ↔ P (7508731187 + 10460353203*m) := up3.symm.trans (q3.symm.trans lo3)
  rw [nine 1775834759188 2473901162496 15982512832691 22265110462464 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c18432_13231

/-! ### Class n = 13807 mod 18432  (B = 1853144170516 + 2473901162496 m), 3 helpers -/
namespace c18432_13807
theorem r453 : shortcutStep^[38] 1853144170516 = 870624137 ∧ oddc 38 1853144170516 = 17 := by decide
theorem r454 : shortcutStep^[38] 16678297534643 = 23506851674 ∧ oddc 38 16678297534643 = 18 := by decide
theorem r455 : shortcutStep^[35] 231643021483 = 870624137 ∧ oddc 35 231643021483 = 17 := by decide
theorem r456 : shortcutStep^[35] 2084787193346 = 290208046 ∧ oddc 35 2084787193346 = 14 := by decide
theorem r457 : shortcutStep^[35] 231643021330 = 290208046 ∧ oddc 35 231643021330 = 16 := by decide
theorem r458 : shortcutStep^[35] 2084787191969 = 211561665068 ∧ oddc 35 2084787191969 = 20 := by decide
theorem r459 : shortcutStep^[28] 1319279394907 = 23506851674 ∧ oddc 28 1319279394907 = 14 := by decide
theorem r460 : shortcutStep^[28] 11873514554162 = 211561665068 ∧ oddc 28 11873514554162 = 14 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (1853144170516 + 2473901162496*m)) :
    P (1853144170516 + 2473901162496*m) ↔ P (9*(1853144170516 + 2473901162496*m) - 1) := by
  have hB : Bottom (1853144170516 + 2473901162496*m) := Or.inl ((mod_fact 1853144170516 2473901162496 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (1853144170516 + 2473901162496*m) ↔ P (870624137 + 1162261467*m) := form_run hp 1853144170516 38 17 870624137 2 2473901162496 1162261467 m r453.1 r453.2 (by norm_num) (by norm_num)
  have s9 : P (16678297534643 + 22265110462464*m) ↔ P (23506851674 + 31381059609*m) := form_run hp 16678297534643 38 18 23506851674 4 22265110462464 31381059609 m r454.1 r454.2 (by norm_num) (by norm_num)
  have q1 : P (231643021483 + 309237645312*m) ↔ P (2084787193346 + 2783138807808*m) := by
    rw [← nine 231643021483 309237645312 2084787193346 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 231643021483 309237645312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 231643021483 309237645312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (231643021483 + 309237645312*m) ↔ P (870624137 + 1162261467*m) := form_run hp 231643021483 35 17 870624137 2 309237645312 1162261467 m r455.1 r455.2 (by norm_num) (by norm_num)
  have up1 : P (2084787193346 + 2783138807808*m) ↔ P (290208046 + 387420489*m) := form_run hp 2084787193346 35 14 290208046 4 2783138807808 387420489 m r456.1 r456.2 (by norm_num) (by norm_num)
  have t1 : P (870624137 + 1162261467*m) ↔ P (290208046 + 387420489*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (231643021330 + 309237645312*m) ↔ P (2084787191969 + 2783138807808*m) := by
    rw [← nine 231643021330 309237645312 2084787191969 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 231643021330 309237645312 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 231643021330 309237645312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (231643021330 + 309237645312*m) ↔ P (290208046 + 387420489*m) := form_run hp 231643021330 35 16 290208046 2 309237645312 387420489 m r457.1 r457.2 (by norm_num) (by norm_num)
  have up2 : P (2084787191969 + 2783138807808*m) ↔ P (211561665068 + 282429536481*m) := form_run hp 2084787191969 35 20 211561665068 4 2783138807808 282429536481 m r458.1 r458.2 (by norm_num) (by norm_num)
  have t2 : P (290208046 + 387420489*m) ↔ P (211561665068 + 282429536481*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (1319279394907 + 1761205026816*m) ↔ P (11873514554162 + 15850845241344*m) := by
    rw [← nine 1319279394907 1761205026816 11873514554162 15850845241344 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1319279394907 1761205026816 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1319279394907 1761205026816 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (1319279394907 + 1761205026816*m) ↔ P (23506851674 + 31381059609*m) := form_run hp 1319279394907 28 14 23506851674 8 1761205026816 31381059609 m r459.1 r459.2 (by norm_num) (by norm_num)
  have up3 : P (11873514554162 + 15850845241344*m) ↔ P (211561665068 + 282429536481*m) := form_run hp 11873514554162 28 14 211561665068 10 15850845241344 282429536481 m r460.1 r460.2 (by norm_num) (by norm_num)
  have t3 : P (211561665068 + 282429536481*m) ↔ P (23506851674 + 31381059609*m) := up3.symm.trans (q3.symm.trans lo3)
  rw [nine 1853144170516 2473901162496 16678297534643 22265110462464 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c18432_13807

/-! ### Class n = 14095 mod 18432  (B = 1891798876180 + 2473901162496 m), 6 helpers -/
namespace c18432_14095
theorem r461 : shortcutStep^[38] 1891798876180 = 888784472 ∧ oddc 38 1891798876180 = 17 := by decide
theorem r462 : shortcutStep^[38] 17026189885619 = 71991542191 ∧ oddc 38 17026189885619 = 19 := by decide
theorem r463 : shortcutStep^[12] 4993773931 = 888784472 ∧ oddc 12 4993773931 = 6 := by decide
theorem r464 : shortcutStep^[12] 44943965378 = 2666353415 ∧ oddc 12 44943965378 = 5 := by decide
theorem r465 : shortcutStep^[33] 177356144683 = 7999060256 ∧ oddc 33 177356144683 = 18 := by decide
theorem r466 : shortcutStep^[33] 1596205302146 = 2666353415 ∧ oddc 33 1596205302146 = 15 := by decide
theorem r467 : shortcutStep^[36] 1418849157268 = 7999060256 ∧ oddc 36 1418849157268 = 18 := by decide
theorem r468 : shortcutStep^[36] 12769642415411 = 71991542194 ∧ oddc 36 12769642415411 = 18 := by decide
theorem r469 : shortcutStep^[14] 179775861499 = 71991542194 ∧ oddc 14 179775861499 = 8 := by decide
theorem r470 : shortcutStep^[14] 1617982753490 = 215974626581 ∧ oddc 14 1617982753490 = 7 := by decide
theorem r471 : shortcutStep^[21] 852270750811 = 215974626581 ∧ oddc 21 852270750811 = 12 := by decide
theorem r472 : shortcutStep^[21] 7670436757298 = 7999060244 ∧ oddc 21 7670436757298 = 7 := by decide
theorem r473 : shortcutStep^[38] 1891798876171 = 7999060244 ∧ oddc 38 1891798876171 = 19 := by decide
theorem r474 : shortcutStep^[38] 17026189885538 = 71991542191 ∧ oddc 38 17026189885538 = 19 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (1891798876180 + 2473901162496*m)) :
    P (1891798876180 + 2473901162496*m) ↔ P (9*(1891798876180 + 2473901162496*m) - 1) := by
  have hB : Bottom (1891798876180 + 2473901162496*m) := Or.inl ((mod_fact 1891798876180 2473901162496 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (1891798876180 + 2473901162496*m) ↔ P (888784472 + 1162261467*m) := form_run hp 1891798876180 38 17 888784472 2 2473901162496 1162261467 m r461.1 r461.2 (by norm_num) (by norm_num)
  have s9 : P (17026189885619 + 22265110462464*m) ↔ P (71991542191 + 94143178827*m) := form_run hp 17026189885619 38 19 71991542191 4 22265110462464 94143178827 m r462.1 r462.2 (by norm_num) (by norm_num)
  have q1 : P (4993773931 + 6530347008*m) ↔ P (44943965378 + 58773123072*m) := by
    rw [← nine 4993773931 6530347008 44943965378 58773123072 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 4993773931 6530347008 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 4993773931 6530347008 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (4993773931 + 6530347008*m) ↔ P (888784472 + 1162261467*m) := form_run hp 4993773931 12 6 888784472 13 6530347008 1162261467 m r463.1 r463.2 (by norm_num) (by norm_num)
  have up1 : P (44943965378 + 58773123072*m) ↔ P (2666353415 + 3486784401*m) := form_run hp 44943965378 12 5 2666353415 15 58773123072 3486784401 m r464.1 r464.2 (by norm_num) (by norm_num)
  have t1 : P (888784472 + 1162261467*m) ↔ P (2666353415 + 3486784401*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (177356144683 + 231928233984*m) ↔ P (1596205302146 + 2087354105856*m) := by
    rw [← nine 177356144683 231928233984 1596205302146 2087354105856 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 177356144683 231928233984 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 177356144683 231928233984 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (177356144683 + 231928233984*m) ↔ P (7999060256 + 10460353203*m) := form_run hp 177356144683 33 18 7999060256 3 231928233984 10460353203 m r465.1 r465.2 (by norm_num) (by norm_num)
  have up2 : P (1596205302146 + 2087354105856*m) ↔ P (2666353415 + 3486784401*m) := form_run hp 1596205302146 33 15 2666353415 5 2087354105856 3486784401 m r466.1 r466.2 (by norm_num) (by norm_num)
  have t2 : P (2666353415 + 3486784401*m) ↔ P (7999060256 + 10460353203*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (1418849157268 + 1855425871872*m) ↔ P (12769642415411 + 16698832846848*m) := by
    rw [← nine 1418849157268 1855425871872 12769642415411 16698832846848 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1418849157268 1855425871872 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1418849157268 1855425871872 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (1418849157268 + 1855425871872*m) ↔ P (7999060256 + 10460353203*m) := form_run hp 1418849157268 36 18 7999060256 3 1855425871872 10460353203 m r467.1 r467.2 (by norm_num) (by norm_num)
  have up3 : P (12769642415411 + 16698832846848*m) ↔ P (71991542194 + 94143178827*m) := form_run hp 12769642415411 36 18 71991542194 5 16698832846848 94143178827 m r468.1 r468.2 (by norm_num) (by norm_num)
  have t3 : P (7999060256 + 10460353203*m) ↔ P (71991542194 + 94143178827*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (179775861499 + 235092492288*m) ↔ P (1617982753490 + 2115832430592*m) := by
    rw [← nine 179775861499 235092492288 1617982753490 2115832430592 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 179775861499 235092492288 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 179775861499 235092492288 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (179775861499 + 235092492288*m) ↔ P (71991542194 + 94143178827*m) := form_run hp 179775861499 14 8 71991542194 15 235092492288 94143178827 m r469.1 r469.2 (by norm_num) (by norm_num)
  have up4 : P (1617982753490 + 2115832430592*m) ↔ P (215974626581 + 282429536481*m) := form_run hp 1617982753490 14 7 215974626581 17 2115832430592 282429536481 m r470.1 r470.2 (by norm_num) (by norm_num)
  have t4 : P (71991542194 + 94143178827*m) ↔ P (215974626581 + 282429536481*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (852270750811 + 1114512556032*m) ↔ P (7670436757298 + 10030613004288*m) := by
    rw [← nine 852270750811 1114512556032 7670436757298 10030613004288 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 852270750811 1114512556032 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 852270750811 1114512556032 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (852270750811 + 1114512556032*m) ↔ P (215974626581 + 282429536481*m) := form_run hp 852270750811 21 12 215974626581 12 1114512556032 282429536481 m r471.1 r471.2 (by norm_num) (by norm_num)
  have up5 : P (7670436757298 + 10030613004288*m) ↔ P (7999060244 + 10460353203*m) := form_run hp 7670436757298 21 7 7999060244 14 10030613004288 10460353203 m r472.1 r472.2 (by norm_num) (by norm_num)
  have t5 : P (215974626581 + 282429536481*m) ↔ P (7999060244 + 10460353203*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (1891798876171 + 2473901162496*m) ↔ P (17026189885538 + 22265110462464*m) := by
    rw [← nine 1891798876171 2473901162496 17026189885538 22265110462464 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1891798876171 2473901162496 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1891798876171 2473901162496 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (1891798876171 + 2473901162496*m) ↔ P (7999060244 + 10460353203*m) := form_run hp 1891798876171 38 19 7999060244 2 2473901162496 10460353203 m r473.1 r473.2 (by norm_num) (by norm_num)
  have up6 : P (17026189885538 + 22265110462464*m) ↔ P (71991542191 + 94143178827*m) := form_run hp 17026189885538 38 19 71991542191 4 22265110462464 94143178827 m r474.1 r474.2 (by norm_num) (by norm_num)
  have t6 : P (7999060244 + 10460353203*m) ↔ P (71991542191 + 94143178827*m) := lo6.symm.trans (q6.trans up6)
  rw [nine 1891798876180 2473901162496 17026189885619 22265110462464 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (s9.symm)))))))
end c18432_14095

/-! ### Class n = 4591 mod 36864  (B = 616193589268 + 4947802324992 m), 3 helpers -/
namespace c36864_4591
theorem r475 : shortcutStep^[39] 616193589268 = 144746702 ∧ oddc 39 616193589268 = 17 := by decide
theorem r476 : shortcutStep^[39] 5545742303411 = 3908160935 ∧ oddc 39 5545742303411 = 18 := by decide
theorem r477 : shortcutStep^[27] 12185468884 = 11724482807 ∧ oddc 27 12185468884 = 17 := by decide
theorem r478 : shortcutStep^[27] 109669219955 = 144746702 ∧ oddc 27 109669219955 = 11 := by decide
theorem r479 : shortcutStep^[27] 329007661138 = 11724482807 ∧ oddc 27 329007661138 = 14 := by decide
theorem r480 : shortcutStep^[27] 2961068950241 = 35173448414 ∧ oddc 27 2961068950241 = 13 := by decide
theorem r481 : shortcutStep^[32] 389935005787 = 35173448414 ∧ oddc 32 389935005787 = 18 := by decide
theorem r482 : shortcutStep^[32] 3509415052082 = 3908160935 ∧ oddc 32 3509415052082 = 14 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (616193589268 + 4947802324992*m)) :
    P (616193589268 + 4947802324992*m) ↔ P (9*(616193589268 + 4947802324992*m) - 1) := by
  have hB : Bottom (616193589268 + 4947802324992*m) := Or.inl ((mod_fact 616193589268 4947802324992 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (616193589268 + 4947802324992*m) ↔ P (144746702 + 1162261467*m) := form_run hp 616193589268 39 17 144746702 2 4947802324992 1162261467 m r475.1 r475.2 (by norm_num) (by norm_num)
  have s9 : P (5545742303411 + 44530220924928*m) ↔ P (3908160935 + 31381059609*m) := form_run hp 5545742303411 39 18 3908160935 4 44530220924928 31381059609 m r476.1 r476.2 (by norm_num) (by norm_num)
  have q1 : P (12185468884 + 97844723712*m) ↔ P (109669219955 + 880602513408*m) := by
    rw [← nine 12185468884 97844723712 109669219955 880602513408 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 12185468884 97844723712 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 12185468884 97844723712 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (12185468884 + 97844723712*m) ↔ P (11724482807 + 94143178827*m) := form_run hp 12185468884 27 17 11724482807 6 97844723712 94143178827 m r477.1 r477.2 (by norm_num) (by norm_num)
  have up1 : P (109669219955 + 880602513408*m) ↔ P (144746702 + 1162261467*m) := form_run hp 109669219955 27 11 144746702 8 880602513408 1162261467 m r478.1 r478.2 (by norm_num) (by norm_num)
  have t1 : P (144746702 + 1162261467*m) ↔ P (11724482807 + 94143178827*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (329007661138 + 2641807540224*m) ↔ P (2961068950241 + 23776267862016*m) := by
    rw [← nine 329007661138 2641807540224 2961068950241 23776267862016 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 329007661138 2641807540224 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 329007661138 2641807540224 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (329007661138 + 2641807540224*m) ↔ P (11724482807 + 94143178827*m) := form_run hp 329007661138 27 14 11724482807 9 2641807540224 94143178827 m r479.1 r479.2 (by norm_num) (by norm_num)
  have up2 : P (2961068950241 + 23776267862016*m) ↔ P (35173448414 + 282429536481*m) := form_run hp 2961068950241 27 13 35173448414 11 23776267862016 282429536481 m r480.1 r480.2 (by norm_num) (by norm_num)
  have t2 : P (11724482807 + 94143178827*m) ↔ P (35173448414 + 282429536481*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (389935005787 + 3131031158784*m) ↔ P (3509415052082 + 28179280429056*m) := by
    rw [← nine 389935005787 3131031158784 3509415052082 28179280429056 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 389935005787 3131031158784 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 389935005787 3131031158784 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (389935005787 + 3131031158784*m) ↔ P (35173448414 + 282429536481*m) := form_run hp 389935005787 32 18 35173448414 6 3131031158784 282429536481 m r481.1 r481.2 (by norm_num) (by norm_num)
  have up3 : P (3509415052082 + 28179280429056*m) ↔ P (3908160935 + 31381059609*m) := form_run hp 3509415052082 32 14 3908160935 8 28179280429056 31381059609 m r482.1 r482.2 (by norm_num) (by norm_num)
  have t3 : P (35173448414 + 282429536481*m) ↔ P (3908160935 + 31381059609*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 616193589268 4947802324992 5545742303411 44530220924928 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c36864_4591

/-! ### Class n = 6895 mod 36864  (B = 925431234580 + 4947802324992 m), 6 helpers -/
namespace c36864_6895
theorem r483 : shortcutStep^[39] 925431234580 = 652164130 ∧ oddc 39 925431234580 = 18 := by decide
theorem r484 : shortcutStep^[39] 8328881111219 = 52825294442 ∧ oddc 39 8328881111219 = 20 := by decide
theorem r485 : shortcutStep^[20] 312685713172 = 217388044 ∧ oddc 20 312685713172 = 6 := by decide
theorem r486 : shortcutStep^[20] 2814171418547 = 652164130 ∧ oddc 20 2814171418547 = 5 := by decide
theorem r487 : shortcutStep^[36] 115678904338 = 217388044 ∧ oddc 36 115678904338 = 17 := by decide
theorem r488 : shortcutStep^[36] 1041110139041 = 52825294444 ∧ oddc 36 1041110139041 = 20 := by decide
theorem r489 : shortcutStep^[29] 658827509851 = 17608431482 ∧ oddc 29 658827509851 = 15 := by decide
theorem r490 : shortcutStep^[29] 5929447588658 = 52825294444 ∧ oddc 29 5929447588658 = 14 := by decide
theorem r491 : shortcutStep^[12] 890421424075 = 17608431482 ∧ oddc 12 890421424075 = 4 := by decide
theorem r492 : shortcutStep^[12] 8013792816674 = 1426282950041 ∧ oddc 12 8013792816674 = 6 := by decide
theorem r493 : shortcutStep^[30] 439218339931 = 1426282950041 ∧ oddc 30 439218339931 = 20 := by decide
theorem r494 : shortcutStep^[30] 3952965059378 = 1426282950122 ∧ oddc 30 3952965059378 = 18 := by decide
theorem r495 : shortcutStep^[39] 925431234571 = 1426282950122 ∧ oddc 39 925431234571 = 25 := by decide
theorem r496 : shortcutStep^[39] 8328881111138 = 52825294442 ∧ oddc 39 8328881111138 = 20 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (925431234580 + 4947802324992*m)) :
    P (925431234580 + 4947802324992*m) ↔ P (9*(925431234580 + 4947802324992*m) - 1) := by
  have hB : Bottom (925431234580 + 4947802324992*m) := Or.inl ((mod_fact 925431234580 4947802324992 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (925431234580 + 4947802324992*m) ↔ P (652164130 + 3486784401*m) := form_run hp 925431234580 39 18 652164130 2 4947802324992 3486784401 m r483.1 r483.2 (by norm_num) (by norm_num)
  have s9 : P (8328881111219 + 44530220924928*m) ↔ P (52825294442 + 282429536481*m) := form_run hp 8328881111219 39 20 52825294442 4 44530220924928 282429536481 m r484.1 r484.2 (by norm_num) (by norm_num)
  have q1 : P (312685713172 + 1671768834048*m) ↔ P (2814171418547 + 15045919506432*m) := by
    rw [← nine 312685713172 1671768834048 2814171418547 15045919506432 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 312685713172 1671768834048 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 312685713172 1671768834048 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (312685713172 + 1671768834048*m) ↔ P (217388044 + 1162261467*m) := form_run hp 312685713172 20 6 217388044 13 1671768834048 1162261467 m r485.1 r485.2 (by norm_num) (by norm_num)
  have up1 : P (2814171418547 + 15045919506432*m) ↔ P (652164130 + 3486784401*m) := form_run hp 2814171418547 20 5 652164130 15 15045919506432 3486784401 m r486.1 r486.2 (by norm_num) (by norm_num)
  have t1 : P (652164130 + 3486784401*m) ↔ P (217388044 + 1162261467*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (115678904338 + 618475290624*m) ↔ P (1041110139041 + 5566277615616*m) := by
    rw [← nine 115678904338 618475290624 1041110139041 5566277615616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 115678904338 618475290624 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 115678904338 618475290624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (115678904338 + 618475290624*m) ↔ P (217388044 + 1162261467*m) := form_run hp 115678904338 36 17 217388044 2 618475290624 1162261467 m r487.1 r487.2 (by norm_num) (by norm_num)
  have up2 : P (1041110139041 + 5566277615616*m) ↔ P (52825294444 + 282429536481*m) := form_run hp 1041110139041 36 20 52825294444 4 5566277615616 282429536481 m r488.1 r488.2 (by norm_num) (by norm_num)
  have t2 : P (217388044 + 1162261467*m) ↔ P (52825294444 + 282429536481*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (658827509851 + 3522410053632*m) ↔ P (5929447588658 + 31701690482688*m) := by
    rw [← nine 658827509851 3522410053632 5929447588658 31701690482688 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 658827509851 3522410053632 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 658827509851 3522410053632 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (658827509851 + 3522410053632*m) ↔ P (17608431482 + 94143178827*m) := form_run hp 658827509851 29 15 17608431482 8 3522410053632 94143178827 m r489.1 r489.2 (by norm_num) (by norm_num)
  have up3 : P (5929447588658 + 31701690482688*m) ↔ P (52825294444 + 282429536481*m) := form_run hp 5929447588658 29 14 52825294444 10 31701690482688 282429536481 m r490.1 r490.2 (by norm_num) (by norm_num)
  have t3 : P (52825294444 + 282429536481*m) ↔ P (17608431482 + 94143178827*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (890421424075 + 4760622968832*m) ↔ P (8013792816674 + 42845606719488*m) := by
    rw [← nine 890421424075 4760622968832 8013792816674 42845606719488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 890421424075 4760622968832 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 890421424075 4760622968832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (890421424075 + 4760622968832*m) ↔ P (17608431482 + 94143178827*m) := form_run hp 890421424075 12 4 17608431482 19 4760622968832 94143178827 m r491.1 r491.2 (by norm_num) (by norm_num)
  have up4 : P (8013792816674 + 42845606719488*m) ↔ P (1426282950041 + 7625597484987*m) := form_run hp 8013792816674 12 6 1426282950041 21 42845606719488 7625597484987 m r492.1 r492.2 (by norm_num) (by norm_num)
  have t4 : P (17608431482 + 94143178827*m) ↔ P (1426282950041 + 7625597484987*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (439218339931 + 2348273369088*m) ↔ P (3952965059378 + 21134460321792*m) := by
    rw [← nine 439218339931 2348273369088 3952965059378 21134460321792 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 439218339931 2348273369088 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 439218339931 2348273369088 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (439218339931 + 2348273369088*m) ↔ P (1426282950041 + 7625597484987*m) := form_run hp 439218339931 30 20 1426282950041 7 2348273369088 7625597484987 m r493.1 r493.2 (by norm_num) (by norm_num)
  have up5 : P (3952965059378 + 21134460321792*m) ↔ P (1426282950122 + 7625597484987*m) := form_run hp 3952965059378 30 18 1426282950122 9 21134460321792 7625597484987 m r494.1 r494.2 (by norm_num) (by norm_num)
  have t5 : P (1426282950041 + 7625597484987*m) ↔ P (1426282950122 + 7625597484987*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (925431234571 + 4947802324992*m) ↔ P (8328881111138 + 44530220924928*m) := by
    rw [← nine 925431234571 4947802324992 8328881111138 44530220924928 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 925431234571 4947802324992 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 925431234571 4947802324992 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (925431234571 + 4947802324992*m) ↔ P (1426282950122 + 7625597484987*m) := form_run hp 925431234571 39 25 1426282950122 2 4947802324992 7625597484987 m r495.1 r495.2 (by norm_num) (by norm_num)
  have up6 : P (8328881111138 + 44530220924928*m) ↔ P (52825294442 + 282429536481*m) := form_run hp 8328881111138 39 20 52825294442 4 44530220924928 282429536481 m r496.1 r496.2 (by norm_num) (by norm_num)
  have t6 : P (1426282950122 + 7625597484987*m) ↔ P (52825294442 + 282429536481*m) := lo6.symm.trans (q6.trans up6)
  rw [nine 925431234580 4947802324992 8328881111219 44530220924928 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (s9.symm)))))))
end c36864_6895

/-! ### Class n = 11503 mod 36864  (B = 1543906525204 + 4947802324992 m), 6 helpers -/
namespace c36864_11503
theorem r497 : shortcutStep^[39] 1543906525204 = 1088012180 ∧ oddc 39 1543906525204 = 18 := by decide
theorem r498 : shortcutStep^[39] 13895158726835 = 29376328834 ∧ oddc 39 13895158726835 = 19 := by decide
theorem r499 : shortcutStep^[13] 4075443883 = 1088012180 ∧ oddc 13 4075443883 = 7 := by decide
theorem r500 : shortcutStep^[13] 36678994946 = 9792109615 ∧ oddc 13 36678994946 = 7 := by decide
theorem r501 : shortcutStep^[33] 651335565556 = 1088012182 ∧ oddc 33 651335565556 = 15 := by decide
theorem r502 : shortcutStep^[33] 5862020090003 = 9792109615 ∧ oddc 33 5862020090003 = 15 := by decide
theorem r503 : shortcutStep^[36] 192988315666 = 1088012182 ∧ oddc 36 192988315666 = 18 := by decide
theorem r504 : shortcutStep^[36] 1736894840993 = 29376328835 ∧ oddc 36 1736894840993 = 19 := by decide
theorem r505 : shortcutStep^[15] 146715979762 = 29376328835 ∧ oddc 15 146715979762 = 8 := by decide
theorem r506 : shortcutStep^[15] 1320443817857 = 88128986501 ∧ oddc 15 1320443817857 = 7 := by decide
theorem r507 : shortcutStep^[12] 495166431691 = 88128986501 ∧ oddc 12 495166431691 = 6 := by decide
theorem r508 : shortcutStep^[12] 4456497885218 = 88128986500 ∧ oddc 12 4456497885218 = 4 := by decide
theorem r509 : shortcutStep^[23] 1391084845138 = 29376328834 ∧ oddc 23 1391084845138 = 11 := by decide
theorem r510 : shortcutStep^[23] 12519763606241 = 88128986500 ∧ oddc 23 12519763606241 = 10 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (1543906525204 + 4947802324992*m)) :
    P (1543906525204 + 4947802324992*m) ↔ P (9*(1543906525204 + 4947802324992*m) - 1) := by
  have hB : Bottom (1543906525204 + 4947802324992*m) := Or.inl ((mod_fact 1543906525204 4947802324992 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (1543906525204 + 4947802324992*m) ↔ P (1088012180 + 3486784401*m) := form_run hp 1543906525204 39 18 1088012180 2 4947802324992 3486784401 m r497.1 r497.2 (by norm_num) (by norm_num)
  have s9 : P (13895158726835 + 44530220924928*m) ↔ P (29376328834 + 94143178827*m) := form_run hp 13895158726835 39 19 29376328834 4 44530220924928 94143178827 m r498.1 r498.2 (by norm_num) (by norm_num)
  have q1 : P (4075443883 + 13060694016*m) ↔ P (36678994946 + 117546246144*m) := by
    rw [← nine 4075443883 13060694016 36678994946 117546246144 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 4075443883 13060694016 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 4075443883 13060694016 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (4075443883 + 13060694016*m) ↔ P (1088012180 + 3486784401*m) := form_run hp 4075443883 13 7 1088012180 13 13060694016 3486784401 m r499.1 r499.2 (by norm_num) (by norm_num)
  have up1 : P (36678994946 + 117546246144*m) ↔ P (9792109615 + 31381059609*m) := form_run hp 36678994946 13 7 9792109615 15 117546246144 31381059609 m r500.1 r500.2 (by norm_num) (by norm_num)
  have t1 : P (1088012180 + 3486784401*m) ↔ P (9792109615 + 31381059609*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (651335565556 + 2087354105856*m) ↔ P (5862020090003 + 18786186952704*m) := by
    rw [← nine 651335565556 2087354105856 5862020090003 18786186952704 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 651335565556 2087354105856 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 651335565556 2087354105856 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (651335565556 + 2087354105856*m) ↔ P (1088012182 + 3486784401*m) := form_run hp 651335565556 33 15 1088012182 5 2087354105856 3486784401 m r501.1 r501.2 (by norm_num) (by norm_num)
  have up2 : P (5862020090003 + 18786186952704*m) ↔ P (9792109615 + 31381059609*m) := form_run hp 5862020090003 33 15 9792109615 7 18786186952704 31381059609 m r502.1 r502.2 (by norm_num) (by norm_num)
  have t2 : P (9792109615 + 31381059609*m) ↔ P (1088012182 + 3486784401*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (192988315666 + 618475290624*m) ↔ P (1736894840993 + 5566277615616*m) := by
    rw [← nine 192988315666 618475290624 1736894840993 5566277615616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 192988315666 618475290624 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 192988315666 618475290624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (192988315666 + 618475290624*m) ↔ P (1088012182 + 3486784401*m) := form_run hp 192988315666 36 18 1088012182 2 618475290624 3486784401 m r503.1 r503.2 (by norm_num) (by norm_num)
  have up3 : P (1736894840993 + 5566277615616*m) ↔ P (29376328835 + 94143178827*m) := form_run hp 1736894840993 36 19 29376328835 4 5566277615616 94143178827 m r504.1 r504.2 (by norm_num) (by norm_num)
  have t3 : P (1088012182 + 3486784401*m) ↔ P (29376328835 + 94143178827*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (146715979762 + 470184984576*m) ↔ P (1320443817857 + 4231664861184*m) := by
    rw [← nine 146715979762 470184984576 1320443817857 4231664861184 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 146715979762 470184984576 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 146715979762 470184984576 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (146715979762 + 470184984576*m) ↔ P (29376328835 + 94143178827*m) := form_run hp 146715979762 15 8 29376328835 15 470184984576 94143178827 m r505.1 r505.2 (by norm_num) (by norm_num)
  have up4 : P (1320443817857 + 4231664861184*m) ↔ P (88128986501 + 282429536481*m) := form_run hp 1320443817857 15 7 88128986501 17 4231664861184 282429536481 m r506.1 r506.2 (by norm_num) (by norm_num)
  have t4 : P (29376328835 + 94143178827*m) ↔ P (88128986501 + 282429536481*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (495166431691 + 1586874322944*m) ↔ P (4456497885218 + 14281868906496*m) := by
    rw [← nine 495166431691 1586874322944 4456497885218 14281868906496 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 495166431691 1586874322944 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 495166431691 1586874322944 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (495166431691 + 1586874322944*m) ↔ P (88128986501 + 282429536481*m) := form_run hp 495166431691 12 6 88128986501 18 1586874322944 282429536481 m r507.1 r507.2 (by norm_num) (by norm_num)
  have up5 : P (4456497885218 + 14281868906496*m) ↔ P (88128986500 + 282429536481*m) := form_run hp 4456497885218 12 4 88128986500 20 14281868906496 282429536481 m r508.1 r508.2 (by norm_num) (by norm_num)
  have t5 : P (88128986501 + 282429536481*m) ↔ P (88128986500 + 282429536481*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (1391084845138 + 4458050224128*m) ↔ P (12519763606241 + 40122452017152*m) := by
    rw [← nine 1391084845138 4458050224128 12519763606241 40122452017152 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 1391084845138 4458050224128 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1391084845138 4458050224128 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (1391084845138 + 4458050224128*m) ↔ P (29376328834 + 94143178827*m) := form_run hp 1391084845138 23 11 29376328834 12 4458050224128 94143178827 m r509.1 r509.2 (by norm_num) (by norm_num)
  have up6 : P (12519763606241 + 40122452017152*m) ↔ P (88128986500 + 282429536481*m) := form_run hp 12519763606241 23 10 88128986500 14 40122452017152 282429536481 m r510.1 r510.2 (by norm_num) (by norm_num)
  have t6 : P (88128986500 + 282429536481*m) ↔ P (29376328834 + 94143178827*m) := up6.symm.trans (q6.symm.trans lo6)
  rw [nine 1543906525204 4947802324992 13895158726835 44530220924928 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (s9.symm)))))))
end c36864_11503

/-! ### Class n = 16111 mod 36864  (B = 2162381815828 + 4947802324992 m), 2 helpers -/
namespace c36864_16111
theorem r511 : shortcutStep^[39] 2162381815828 = 507953410 ∧ oddc 39 2162381815828 = 17 := by decide
theorem r512 : shortcutStep^[39] 19461436342451 = 123432678562 ∧ oddc 39 19461436342451 = 20 := by decide
theorem r513 : shortcutStep^[37] 1621786361995 = 1110894107123 ∧ oddc 37 1621786361995 = 23 := by decide
theorem r514 : shortcutStep^[37] 14596077257954 = 507953410 ∧ oddc 37 14596077257954 = 14 := by decide
theorem r515 : shortcutStep^[39] 2162381815819 = 1110894107123 ∧ oddc 39 2162381815819 = 24 := by decide
theorem r516 : shortcutStep^[39] 19461436342370 = 123432678562 ∧ oddc 39 19461436342370 = 20 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (2162381815828 + 4947802324992*m)) :
    P (2162381815828 + 4947802324992*m) ↔ P (9*(2162381815828 + 4947802324992*m) - 1) := by
  have hB : Bottom (2162381815828 + 4947802324992*m) := Or.inl ((mod_fact 2162381815828 4947802324992 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (2162381815828 + 4947802324992*m) ↔ P (507953410 + 1162261467*m) := form_run hp 2162381815828 39 17 507953410 2 4947802324992 1162261467 m r511.1 r511.2 (by norm_num) (by norm_num)
  have s9 : P (19461436342451 + 44530220924928*m) ↔ P (123432678562 + 282429536481*m) := form_run hp 19461436342451 39 20 123432678562 4 44530220924928 282429536481 m r512.1 r512.2 (by norm_num) (by norm_num)
  have q1 : P (1621786361995 + 3710851743744*m) ↔ P (14596077257954 + 33397665693696*m) := by
    rw [← nine 1621786361995 3710851743744 14596077257954 33397665693696 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1621786361995 3710851743744 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1621786361995 3710851743744 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (1621786361995 + 3710851743744*m) ↔ P (1110894107123 + 2541865828329*m) := form_run hp 1621786361995 37 23 1110894107123 3 3710851743744 2541865828329 m r513.1 r513.2 (by norm_num) (by norm_num)
  have up1 : P (14596077257954 + 33397665693696*m) ↔ P (507953410 + 1162261467*m) := form_run hp 14596077257954 37 14 507953410 5 33397665693696 1162261467 m r514.1 r514.2 (by norm_num) (by norm_num)
  have t1 : P (507953410 + 1162261467*m) ↔ P (1110894107123 + 2541865828329*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (2162381815819 + 4947802324992*m) ↔ P (19461436342370 + 44530220924928*m) := by
    rw [← nine 2162381815819 4947802324992 19461436342370 44530220924928 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2162381815819 4947802324992 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2162381815819 4947802324992 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (2162381815819 + 4947802324992*m) ↔ P (1110894107123 + 2541865828329*m) := form_run hp 2162381815819 39 24 1110894107123 2 4947802324992 2541865828329 m r515.1 r515.2 (by norm_num) (by norm_num)
  have up2 : P (19461436342370 + 44530220924928*m) ↔ P (123432678562 + 282429536481*m) := form_run hp 19461436342370 39 20 123432678562 4 44530220924928 282429536481 m r516.1 r516.2 (by norm_num) (by norm_num)
  have t2 : P (1110894107123 + 2541865828329*m) ↔ P (123432678562 + 282429536481*m) := lo2.symm.trans (q2.trans up2)
  rw [nine 2162381815828 4947802324992 19461436342451 44530220924928 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c36864_16111

/-! ### Class n = 17263 mod 36864  (B = 2317000638484 + 4947802324992 m), 2 helpers -/
namespace c36864_17263
theorem r517 : shortcutStep^[39] 2317000638484 = 4898466728 ∧ oddc 39 2317000638484 = 19 := by decide
theorem r518 : shortcutStep^[39] 20853005746355 = 132258601577 ∧ oddc 39 20853005746355 = 20 := by decide
theorem r519 : shortcutStep^[34] 651656429812 = 60474899 ∧ oddc 34 651656429812 = 13 := by decide
theorem r520 : shortcutStep^[34] 5864907868307 = 4898466728 ∧ oddc 34 5864907868307 = 15 := by decide
theorem r521 : shortcutStep^[36] 868875239467 = 60474899 ∧ oddc 36 868875239467 = 14 := by decide
theorem r522 : shortcutStep^[36] 7819877155202 = 132258601577 ∧ oddc 36 7819877155202 = 19 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (2317000638484 + 4947802324992*m)) :
    P (2317000638484 + 4947802324992*m) ↔ P (9*(2317000638484 + 4947802324992*m) - 1) := by
  have hB : Bottom (2317000638484 + 4947802324992*m) := Or.inl ((mod_fact 2317000638484 4947802324992 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (2317000638484 + 4947802324992*m) ↔ P (4898466728 + 10460353203*m) := form_run hp 2317000638484 39 19 4898466728 2 4947802324992 10460353203 m r517.1 r517.2 (by norm_num) (by norm_num)
  have s9 : P (20853005746355 + 44530220924928*m) ↔ P (132258601577 + 282429536481*m) := form_run hp 20853005746355 39 20 132258601577 4 44530220924928 282429536481 m r518.1 r518.2 (by norm_num) (by norm_num)
  have q1 : P (651656429812 + 1391569403904*m) ↔ P (5864907868307 + 12524124635136*m) := by
    rw [← nine 651656429812 1391569403904 5864907868307 12524124635136 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 651656429812 1391569403904 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 651656429812 1391569403904 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (651656429812 + 1391569403904*m) ↔ P (60474899 + 129140163*m) := form_run hp 651656429812 34 13 60474899 4 1391569403904 129140163 m r519.1 r519.2 (by norm_num) (by norm_num)
  have up1 : P (5864907868307 + 12524124635136*m) ↔ P (4898466728 + 10460353203*m) := form_run hp 5864907868307 34 15 4898466728 6 12524124635136 10460353203 m r520.1 r520.2 (by norm_num) (by norm_num)
  have t1 : P (4898466728 + 10460353203*m) ↔ P (60474899 + 129140163*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (868875239467 + 1855425871872*m) ↔ P (7819877155202 + 16698832846848*m) := by
    rw [← nine 868875239467 1855425871872 7819877155202 16698832846848 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 868875239467 1855425871872 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 868875239467 1855425871872 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (868875239467 + 1855425871872*m) ↔ P (60474899 + 129140163*m) := form_run hp 868875239467 36 14 60474899 3 1855425871872 129140163 m r521.1 r521.2 (by norm_num) (by norm_num)
  have up2 : P (7819877155202 + 16698832846848*m) ↔ P (132258601577 + 282429536481*m) := form_run hp 7819877155202 36 19 132258601577 5 16698832846848 282429536481 m r522.1 r522.2 (by norm_num) (by norm_num)
  have t2 : P (60474899 + 129140163*m) ↔ P (132258601577 + 282429536481*m) := lo2.symm.trans (q2.trans up2)
  rw [nine 2317000638484 4947802324992 20853005746355 44530220924928 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c36864_17263

/-! ### Class n = 23023 mod 36864  (B = 3090094751764 + 4947802324992 m), 4 helpers -/
namespace c36864_23023
theorem r523 : shortcutStep^[39] 3090094751764 = 241959145 ∧ oddc 39 3090094751764 = 16 := by decide
theorem r524 : shortcutStep^[39] 27810852765875 = 6532896913 ∧ oddc 39 27810852765875 = 17 := by decide
theorem r525 : shortcutStep^[27] 61107830740 = 19598690740 ∧ oddc 27 61107830740 = 16 := by decide
theorem r526 : shortcutStep^[27] 549970476659 = 241959145 ∧ oddc 27 549970476659 = 10 := by decide
theorem r527 : shortcutStep^[32] 651816861652 = 176388216646 ∧ oddc 32 651816861652 = 19 := by decide
theorem r528 : shortcutStep^[32] 5866351754867 = 19598690740 ∧ oddc 32 5866351754867 = 15 := by decide
theorem r529 : shortcutStep^[13] 660709771723 = 58796072216 ∧ oddc 13 660709771723 = 6 := by decide
theorem r530 : shortcutStep^[13] 5946387945506 = 176388216646 ∧ oddc 13 5946387945506 = 5 := by decide
theorem r531 : shortcutStep^[13] 73412196859 = 6532896913 ∧ oddc 13 73412196859 = 6 := by decide
theorem r532 : shortcutStep^[13] 660709771730 = 58796072216 ∧ oddc 13 660709771730 = 6 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (3090094751764 + 4947802324992*m)) :
    P (3090094751764 + 4947802324992*m) ↔ P (9*(3090094751764 + 4947802324992*m) - 1) := by
  have hB : Bottom (3090094751764 + 4947802324992*m) := Or.inl ((mod_fact 3090094751764 4947802324992 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (3090094751764 + 4947802324992*m) ↔ P (241959145 + 387420489*m) := form_run hp 3090094751764 39 16 241959145 2 4947802324992 387420489 m r523.1 r523.2 (by norm_num) (by norm_num)
  have s9 : P (27810852765875 + 44530220924928*m) ↔ P (6532896913 + 10460353203*m) := form_run hp 27810852765875 39 17 6532896913 4 44530220924928 10460353203 m r524.1 r524.2 (by norm_num) (by norm_num)
  have q1 : P (61107830740 + 97844723712*m) ↔ P (549970476659 + 880602513408*m) := by
    rw [← nine 61107830740 97844723712 549970476659 880602513408 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 61107830740 97844723712 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 61107830740 97844723712 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (61107830740 + 97844723712*m) ↔ P (19598690740 + 31381059609*m) := form_run hp 61107830740 27 16 19598690740 6 97844723712 31381059609 m r525.1 r525.2 (by norm_num) (by norm_num)
  have up1 : P (549970476659 + 880602513408*m) ↔ P (241959145 + 387420489*m) := form_run hp 549970476659 27 10 241959145 8 880602513408 387420489 m r526.1 r526.2 (by norm_num) (by norm_num)
  have t1 : P (241959145 + 387420489*m) ↔ P (19598690740 + 31381059609*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (651816861652 + 1043677052928*m) ↔ P (5866351754867 + 9393093476352*m) := by
    rw [← nine 651816861652 1043677052928 5866351754867 9393093476352 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 651816861652 1043677052928 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 651816861652 1043677052928 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (651816861652 + 1043677052928*m) ↔ P (176388216646 + 282429536481*m) := form_run hp 651816861652 32 19 176388216646 5 1043677052928 282429536481 m r527.1 r527.2 (by norm_num) (by norm_num)
  have up2 : P (5866351754867 + 9393093476352*m) ↔ P (19598690740 + 31381059609*m) := form_run hp 5866351754867 32 15 19598690740 7 9393093476352 31381059609 m r528.1 r528.2 (by norm_num) (by norm_num)
  have t2 : P (19598690740 + 31381059609*m) ↔ P (176388216646 + 282429536481*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (660709771723 + 1057916215296*m) ↔ P (5946387945506 + 9521245937664*m) := by
    rw [← nine 660709771723 1057916215296 5946387945506 9521245937664 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 660709771723 1057916215296 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 660709771723 1057916215296 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (660709771723 + 1057916215296*m) ↔ P (58796072216 + 94143178827*m) := form_run hp 660709771723 13 6 58796072216 17 1057916215296 94143178827 m r529.1 r529.2 (by norm_num) (by norm_num)
  have up3 : P (5946387945506 + 9521245937664*m) ↔ P (176388216646 + 282429536481*m) := form_run hp 5946387945506 13 5 176388216646 19 9521245937664 282429536481 m r530.1 r530.2 (by norm_num) (by norm_num)
  have t3 : P (176388216646 + 282429536481*m) ↔ P (58796072216 + 94143178827*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (73412196859 + 117546246144*m) ↔ P (660709771730 + 1057916215296*m) := by
    rw [← nine 73412196859 117546246144 660709771730 1057916215296 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 73412196859 117546246144 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 73412196859 117546246144 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (73412196859 + 117546246144*m) ↔ P (6532896913 + 10460353203*m) := form_run hp 73412196859 13 6 6532896913 15 117546246144 10460353203 m r531.1 r531.2 (by norm_num) (by norm_num)
  have up4 : P (660709771730 + 1057916215296*m) ↔ P (58796072216 + 94143178827*m) := form_run hp 660709771730 13 6 58796072216 17 1057916215296 94143178827 m r532.1 r532.2 (by norm_num) (by norm_num)
  have t4 : P (58796072216 + 94143178827*m) ↔ P (6532896913 + 10460353203*m) := up4.symm.trans (q4.symm.trans lo4)
  rw [nine 3090094751764 4947802324992 27810852765875 44530220924928 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c36864_23023

/-! ### Class n = 29935 mod 36864  (B = 4017807687700 + 4947802324992 m), 4 helpers -/
namespace c36864_29935
theorem r533 : shortcutStep^[39] 4017807687700 = 8494213142 ∧ oddc 39 4017807687700 = 19 := by decide
theorem r534 : shortcutStep^[39] 36160269189299 = 229343754743 ∧ oddc 39 36160269189299 = 20 := by decide
theorem r535 : shortcutStep^[20] 1357541234452 = 8494213148 ∧ oddc 20 1357541234452 = 8 := by decide
theorem r536 : shortcutStep^[20] 12217871110067 = 8494213142 ∧ oddc 20 12217871110067 = 6 := by decide
theorem r537 : shortcutStep^[36] 502225960978 = 8494213148 ∧ oddc 36 502225960978 = 19 := by decide
theorem r538 : shortcutStep^[36] 4520033648801 = 25482639416 ∧ oddc 36 4520033648801 = 18 := by decide
theorem r539 : shortcutStep^[32] 2542518927442 = 2064093792689 ∧ oddc 32 2542518927442 = 20 := by decide
theorem r540 : shortcutStep^[32] 22882670346977 = 25482639416 ∧ oddc 32 22882670346977 = 14 := by decide
theorem r541 : shortcutStep^[21] 2715082467931 = 2064093792689 ∧ oddc 21 2715082467931 = 13 := by decide
theorem r542 : shortcutStep^[21] 24435742211378 = 229343754743 ∧ oddc 21 24435742211378 = 9 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (4017807687700 + 4947802324992*m)) :
    P (4017807687700 + 4947802324992*m) ↔ P (9*(4017807687700 + 4947802324992*m) - 1) := by
  have hB : Bottom (4017807687700 + 4947802324992*m) := Or.inl ((mod_fact 4017807687700 4947802324992 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (4017807687700 + 4947802324992*m) ↔ P (8494213142 + 10460353203*m) := form_run hp 4017807687700 39 19 8494213142 2 4947802324992 10460353203 m r533.1 r533.2 (by norm_num) (by norm_num)
  have s9 : P (36160269189299 + 44530220924928*m) ↔ P (229343754743 + 282429536481*m) := form_run hp 36160269189299 39 20 229343754743 4 44530220924928 282429536481 m r534.1 r534.2 (by norm_num) (by norm_num)
  have q1 : P (1357541234452 + 1671768834048*m) ↔ P (12217871110067 + 15045919506432*m) := by
    rw [← nine 1357541234452 1671768834048 12217871110067 15045919506432 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1357541234452 1671768834048 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1357541234452 1671768834048 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (1357541234452 + 1671768834048*m) ↔ P (8494213148 + 10460353203*m) := form_run hp 1357541234452 20 8 8494213148 13 1671768834048 10460353203 m r535.1 r535.2 (by norm_num) (by norm_num)
  have up1 : P (12217871110067 + 15045919506432*m) ↔ P (8494213142 + 10460353203*m) := form_run hp 12217871110067 20 6 8494213142 15 15045919506432 10460353203 m r536.1 r536.2 (by norm_num) (by norm_num)
  have t1 : P (8494213142 + 10460353203*m) ↔ P (8494213148 + 10460353203*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (502225960978 + 618475290624*m) ↔ P (4520033648801 + 5566277615616*m) := by
    rw [← nine 502225960978 618475290624 4520033648801 5566277615616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 502225960978 618475290624 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 502225960978 618475290624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (502225960978 + 618475290624*m) ↔ P (8494213148 + 10460353203*m) := form_run hp 502225960978 36 19 8494213148 2 618475290624 10460353203 m r537.1 r537.2 (by norm_num) (by norm_num)
  have up2 : P (4520033648801 + 5566277615616*m) ↔ P (25482639416 + 31381059609*m) := form_run hp 4520033648801 36 18 25482639416 4 5566277615616 31381059609 m r538.1 r538.2 (by norm_num) (by norm_num)
  have t2 : P (8494213148 + 10460353203*m) ↔ P (25482639416 + 31381059609*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (2542518927442 + 3131031158784*m) ↔ P (22882670346977 + 28179280429056*m) := by
    rw [← nine 2542518927442 3131031158784 22882670346977 28179280429056 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 2542518927442 3131031158784 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2542518927442 3131031158784 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (2542518927442 + 3131031158784*m) ↔ P (2064093792689 + 2541865828329*m) := form_run hp 2542518927442 32 20 2064093792689 6 3131031158784 2541865828329 m r539.1 r539.2 (by norm_num) (by norm_num)
  have up3 : P (22882670346977 + 28179280429056*m) ↔ P (25482639416 + 31381059609*m) := form_run hp 22882670346977 32 14 25482639416 8 28179280429056 31381059609 m r540.1 r540.2 (by norm_num) (by norm_num)
  have t3 : P (25482639416 + 31381059609*m) ↔ P (2064093792689 + 2541865828329*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (2715082467931 + 3343537668096*m) ↔ P (24435742211378 + 30091839012864*m) := by
    rw [← nine 2715082467931 3343537668096 24435742211378 30091839012864 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2715082467931 3343537668096 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2715082467931 3343537668096 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (2715082467931 + 3343537668096*m) ↔ P (2064093792689 + 2541865828329*m) := form_run hp 2715082467931 21 13 2064093792689 13 3343537668096 2541865828329 m r541.1 r541.2 (by norm_num) (by norm_num)
  have up4 : P (24435742211378 + 30091839012864*m) ↔ P (229343754743 + 282429536481*m) := form_run hp 24435742211378 21 9 229343754743 15 30091839012864 282429536481 m r542.1 r542.2 (by norm_num) (by norm_num)
  have t4 : P (2064093792689 + 2541865828329*m) ↔ P (229343754743 + 282429536481*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 4017807687700 4947802324992 36160269189299 44530220924928 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c36864_29935

end CollatzConjecture.ThreeRow224Height25p5
