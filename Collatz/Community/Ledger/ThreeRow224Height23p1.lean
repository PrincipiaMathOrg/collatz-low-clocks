import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 224 at the original Three wallet, exact height 23: class theorems, part 1 of 2

Generated chain certificates consumed by `ThreeRow224Height23.q224_height23`; see that file. -/

namespace CollatzConjecture.ThreeRow224Height23p1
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

/-! ### Class n = 49 mod 72  (B = 1644167188 + 2415919104 m), 6 helpers -/
namespace c72_49
theorem r1 : shortcutStep^[28] 1644167188 = 3255077 ∧ oddc 28 1644167188 = 12 := by decide
theorem r2 : shortcutStep^[28] 14797504691 = 29295686 ∧ oddc 28 14797504691 = 12 := by decide
theorem r3 : shortcutStep^[21] 346816603 = 7118853398 ∧ oddc 21 346816603 = 16 := by decide
theorem r4 : shortcutStep^[21] 3121349426 = 3255077 ∧ oddc 21 3121349426 = 7 := by decide
theorem r5 : shortcutStep^[23] 1387266418 = 87887081 ∧ oddc 23 1387266418 = 12 := by decide
theorem r6 : shortcutStep^[23] 12485397761 = 7118853398 ∧ oddc 23 12485397761 = 14 := by decide
theorem r7 : shortcutStep^[25] 616562866 = 1085026 ∧ oddc 25 616562866 = 10 := by decide
theorem r8 : shortcutStep^[25] 5549065793 = 87887081 ∧ oddc 25 5549065793 = 12 := by decide
theorem r9 : shortcutStep^[25] 205520914 = 1085026 ∧ oddc 25 205520914 = 11 := by decide
theorem r10 : shortcutStep^[25] 1849688225 = 7118852123 ∧ oddc 25 1849688225 = 17 := by decide
theorem r11 : shortcutStep^[21] 1040449627 = 7118852123 ∧ oddc 21 1040449627 = 15 := by decide
theorem r12 : shortcutStep^[21] 9364046642 = 29295688 ∧ oddc 21 9364046642 = 8 := by decide
theorem r13 : shortcutStep^[28] 1644167179 = 29295688 ∧ oddc 28 1644167179 = 14 := by decide
theorem r14 : shortcutStep^[28] 14797504610 = 29295686 ∧ oddc 28 14797504610 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (1644167188 + 2415919104*m)) :
    P (1644167188 + 2415919104*m) ↔ P (9*(1644167188 + 2415919104*m) - 1) := by
  have hB : Bottom (1644167188 + 2415919104*m) := Or.inl ((mod_fact 1644167188 2415919104 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (1644167188 + 2415919104*m) ↔ P (3255077 + 4782969*m) := form_run hp 1644167188 28 12 3255077 2 2415919104 4782969 m r1.1 r1.2 (by norm_num) (by norm_num)
  have s9 : P (14797504691 + 21743271936*m) ↔ P (29295686 + 43046721*m) := form_run hp 14797504691 28 12 29295686 4 21743271936 43046721 m r2.1 r2.2 (by norm_num) (by norm_num)
  have q1 : P (346816603 + 509607936*m) ↔ P (3121349426 + 4586471424*m) := by
    rw [← nine 346816603 509607936 3121349426 4586471424 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 346816603 509607936 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 346816603 509607936 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (346816603 + 509607936*m) ↔ P (7118853398 + 10460353203*m) := form_run hp 346816603 21 16 7118853398 5 509607936 10460353203 m r3.1 r3.2 (by norm_num) (by norm_num)
  have up1 : P (3121349426 + 4586471424*m) ↔ P (3255077 + 4782969*m) := form_run hp 3121349426 21 7 3255077 7 4586471424 4782969 m r4.1 r4.2 (by norm_num) (by norm_num)
  have t1 : P (3255077 + 4782969*m) ↔ P (7118853398 + 10460353203*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (1387266418 + 2038431744*m) ↔ P (12485397761 + 18345885696*m) := by
    rw [← nine 1387266418 2038431744 12485397761 18345885696 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 1387266418 2038431744 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1387266418 2038431744 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (1387266418 + 2038431744*m) ↔ P (87887081 + 129140163*m) := form_run hp 1387266418 23 12 87887081 5 2038431744 129140163 m r5.1 r5.2 (by norm_num) (by norm_num)
  have up2 : P (12485397761 + 18345885696*m) ↔ P (7118853398 + 10460353203*m) := form_run hp 12485397761 23 14 7118853398 7 18345885696 10460353203 m r6.1 r6.2 (by norm_num) (by norm_num)
  have t2 : P (7118853398 + 10460353203*m) ↔ P (87887081 + 129140163*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (616562866 + 905969664*m) ↔ P (5549065793 + 8153726976*m) := by
    rw [← nine 616562866 905969664 5549065793 8153726976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 616562866 905969664 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 616562866 905969664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (616562866 + 905969664*m) ↔ P (1085026 + 1594323*m) := form_run hp 616562866 25 10 1085026 3 905969664 1594323 m r7.1 r7.2 (by norm_num) (by norm_num)
  have up3 : P (5549065793 + 8153726976*m) ↔ P (87887081 + 129140163*m) := form_run hp 5549065793 25 12 87887081 5 8153726976 129140163 m r8.1 r8.2 (by norm_num) (by norm_num)
  have t3 : P (87887081 + 129140163*m) ↔ P (1085026 + 1594323*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (205520914 + 301989888*m) ↔ P (1849688225 + 2717908992*m) := by
    rw [← nine 205520914 301989888 1849688225 2717908992 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 205520914 301989888 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 205520914 301989888 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (205520914 + 301989888*m) ↔ P (1085026 + 1594323*m) := form_run hp 205520914 25 11 1085026 2 301989888 1594323 m r9.1 r9.2 (by norm_num) (by norm_num)
  have up4 : P (1849688225 + 2717908992*m) ↔ P (7118852123 + 10460353203*m) := form_run hp 1849688225 25 17 7118852123 4 2717908992 10460353203 m r10.1 r10.2 (by norm_num) (by norm_num)
  have t4 : P (1085026 + 1594323*m) ↔ P (7118852123 + 10460353203*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (1040449627 + 1528823808*m) ↔ P (9364046642 + 13759414272*m) := by
    rw [← nine 1040449627 1528823808 9364046642 13759414272 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1040449627 1528823808 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1040449627 1528823808 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (1040449627 + 1528823808*m) ↔ P (7118852123 + 10460353203*m) := form_run hp 1040449627 21 15 7118852123 6 1528823808 10460353203 m r11.1 r11.2 (by norm_num) (by norm_num)
  have up5 : P (9364046642 + 13759414272*m) ↔ P (29295688 + 43046721*m) := form_run hp 9364046642 21 8 29295688 8 13759414272 43046721 m r12.1 r12.2 (by norm_num) (by norm_num)
  have t5 : P (7118852123 + 10460353203*m) ↔ P (29295688 + 43046721*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (1644167179 + 2415919104*m) ↔ P (14797504610 + 21743271936*m) := by
    rw [← nine 1644167179 2415919104 14797504610 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1644167179 2415919104 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1644167179 2415919104 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (1644167179 + 2415919104*m) ↔ P (29295688 + 43046721*m) := form_run hp 1644167179 28 14 29295688 2 2415919104 43046721 m r13.1 r13.2 (by norm_num) (by norm_num)
  have up6 : P (14797504610 + 21743271936*m) ↔ P (29295686 + 43046721*m) := form_run hp 14797504610 28 12 29295686 4 21743271936 43046721 m r14.1 r14.2 (by norm_num) (by norm_num)
  have t6 : P (29295688 + 43046721*m) ↔ P (29295686 + 43046721*m) := lo6.symm.trans (q6.trans up6)
  rw [nine 1644167188 2415919104 14797504691 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (s9.symm)))))))
end c72_49

/-! ### Class n = 67 mod 144  (B = 2248146964 + 4831838208 m), 5 helpers -/
namespace c144_67
theorem r15 : shortcutStep^[29] 2248146964 = 6676229 ∧ oddc 29 2248146964 = 13 := by decide
theorem r16 : shortcutStep^[29] 20233322675 = 180258149 ∧ oddc 29 20233322675 = 14 := by decide
theorem r17 : shortcutStep^[27] 1686110347 = 60086054 ∧ oddc 27 1686110347 = 14 := by decide
theorem r18 : shortcutStep^[27] 15174993122 = 6676229 ∧ oddc 27 15174993122 = 10 := by decide
theorem r19 : shortcutStep^[27] 1686110356 = 2225411 ∧ oddc 27 1686110356 = 11 := by decide
theorem r20 : shortcutStep^[27] 15174993203 = 60086054 ∧ oddc 27 15174993203 = 12 := by decide
theorem r21 : shortcutStep^[26] 281018386 = 2225411 ∧ oddc 26 281018386 = 12 := by decide
theorem r22 : shortcutStep^[26] 2529165473 = 43802731907 ∧ oddc 26 2529165473 = 19 := by decide
theorem r23 : shortcutStep^[22] 1422655579 = 43802731907 ∧ oddc 22 1422655579 = 17 := by decide
theorem r24 : shortcutStep^[22] 12803900210 = 6676228 ∧ oddc 22 12803900210 = 7 := by decide
theorem r25 : shortcutStep^[29] 2248146955 = 6676228 ∧ oddc 29 2248146955 = 13 := by decide
theorem r26 : shortcutStep^[29] 20233322594 = 180258149 ∧ oddc 29 20233322594 = 14 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (2248146964 + 4831838208*m)) :
    P (2248146964 + 4831838208*m) ↔ P (9*(2248146964 + 4831838208*m) - 1) := by
  have hB : Bottom (2248146964 + 4831838208*m) := Or.inl ((mod_fact 2248146964 4831838208 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (2248146964 + 4831838208*m) ↔ P (6676229 + 14348907*m) := form_run hp 2248146964 29 13 6676229 2 4831838208 14348907 m r15.1 r15.2 (by norm_num) (by norm_num)
  have s9 : P (20233322675 + 43486543872*m) ↔ P (180258149 + 387420489*m) := form_run hp 20233322675 29 14 180258149 4 43486543872 387420489 m r16.1 r16.2 (by norm_num) (by norm_num)
  have q1 : P (1686110347 + 3623878656*m) ↔ P (15174993122 + 32614907904*m) := by
    rw [← nine 1686110347 3623878656 15174993122 32614907904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1686110347 3623878656 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1686110347 3623878656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (1686110347 + 3623878656*m) ↔ P (60086054 + 129140163*m) := form_run hp 1686110347 27 14 60086054 3 3623878656 129140163 m r17.1 r17.2 (by norm_num) (by norm_num)
  have up1 : P (15174993122 + 32614907904*m) ↔ P (6676229 + 14348907*m) := form_run hp 15174993122 27 10 6676229 5 32614907904 14348907 m r18.1 r18.2 (by norm_num) (by norm_num)
  have t1 : P (6676229 + 14348907*m) ↔ P (60086054 + 129140163*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (1686110356 + 3623878656*m) ↔ P (15174993203 + 32614907904*m) := by
    rw [← nine 1686110356 3623878656 15174993203 32614907904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1686110356 3623878656 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1686110356 3623878656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (1686110356 + 3623878656*m) ↔ P (2225411 + 4782969*m) := form_run hp 1686110356 27 11 2225411 3 3623878656 4782969 m r19.1 r19.2 (by norm_num) (by norm_num)
  have up2 : P (15174993203 + 32614907904*m) ↔ P (60086054 + 129140163*m) := form_run hp 15174993203 27 12 60086054 5 32614907904 129140163 m r20.1 r20.2 (by norm_num) (by norm_num)
  have t2 : P (60086054 + 129140163*m) ↔ P (2225411 + 4782969*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (281018386 + 603979776*m) ↔ P (2529165473 + 5435817984*m) := by
    rw [← nine 281018386 603979776 2529165473 5435817984 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 281018386 603979776 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 281018386 603979776 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (281018386 + 603979776*m) ↔ P (2225411 + 4782969*m) := form_run hp 281018386 26 12 2225411 2 603979776 4782969 m r21.1 r21.2 (by norm_num) (by norm_num)
  have up3 : P (2529165473 + 5435817984*m) ↔ P (43802731907 + 94143178827*m) := form_run hp 2529165473 26 19 43802731907 4 5435817984 94143178827 m r22.1 r22.2 (by norm_num) (by norm_num)
  have t3 : P (2225411 + 4782969*m) ↔ P (43802731907 + 94143178827*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (1422655579 + 3057647616*m) ↔ P (12803900210 + 27518828544*m) := by
    rw [← nine 1422655579 3057647616 12803900210 27518828544 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1422655579 3057647616 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1422655579 3057647616 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (1422655579 + 3057647616*m) ↔ P (43802731907 + 94143178827*m) := form_run hp 1422655579 22 17 43802731907 6 3057647616 94143178827 m r23.1 r23.2 (by norm_num) (by norm_num)
  have up4 : P (12803900210 + 27518828544*m) ↔ P (6676228 + 14348907*m) := form_run hp 12803900210 22 7 6676228 8 27518828544 14348907 m r24.1 r24.2 (by norm_num) (by norm_num)
  have t4 : P (43802731907 + 94143178827*m) ↔ P (6676228 + 14348907*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (2248146955 + 4831838208*m) ↔ P (20233322594 + 43486543872*m) := by
    rw [← nine 2248146955 4831838208 20233322594 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2248146955 4831838208 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2248146955 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (2248146955 + 4831838208*m) ↔ P (6676228 + 14348907*m) := form_run hp 2248146955 29 13 6676228 2 4831838208 14348907 m r25.1 r25.2 (by norm_num) (by norm_num)
  have up5 : P (20233322594 + 43486543872*m) ↔ P (180258149 + 387420489*m) := form_run hp 20233322594 29 14 180258149 4 43486543872 387420489 m r26.1 r26.2 (by norm_num) (by norm_num)
  have t5 : P (6676228 + 14348907*m) ↔ P (180258149 + 387420489*m) := lo5.symm.trans (q5.trans up5)
  rw [nine 2248146964 4831838208 20233322675 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (s9.symm))))))
end c144_67

/-! ### Class n = 103 mod 144  (B = 3456106516 + 4831838208 m), 6 helpers -/
namespace c144_103
theorem r27 : shortcutStep^[29] 3456106516 = 92371103 ∧ oddc 29 3456106516 = 15 := by decide
theorem r28 : shortcutStep^[29] 31104958643 = 277113271 ∧ oddc 29 31104958643 = 14 := by decide
theorem r29 : shortcutStep^[22] 729022555 = 2494019717 ∧ oddc 22 729022555 = 15 := by decide
theorem r30 : shortcutStep^[22] 6561202994 = 92371103 ∧ oddc 22 6561202994 = 10 := by decide
theorem r31 : shortcutStep^[24] 2916090226 = 277113305 ∧ oddc 24 2916090226 = 13 := by decide
theorem r32 : shortcutStep^[24] 26244812033 = 2494019717 ∧ oddc 24 26244812033 = 13 := by decide
theorem r33 : shortcutStep^[26] 1296040114 = 380128 ∧ oddc 26 1296040114 = 9 := by decide
theorem r34 : shortcutStep^[26] 11664361025 = 277113305 ∧ oddc 26 11664361025 = 13 := by decide
theorem r35 : shortcutStep^[26] 432013330 = 380128 ∧ oddc 26 432013330 = 10 := by decide
theorem r36 : shortcutStep^[26] 3888119969 = 22446175538 ∧ oddc 26 3888119969 = 18 := by decide
theorem r37 : shortcutStep^[22] 2187067483 = 22446175538 ∧ oddc 22 2187067483 = 16 := by decide
theorem r38 : shortcutStep^[22] 19683607346 = 92371094 ∧ oddc 22 19683607346 = 9 := by decide
theorem r39 : shortcutStep^[29] 3456106507 = 92371094 ∧ oddc 29 3456106507 = 15 := by decide
theorem r40 : shortcutStep^[29] 31104958562 = 277113271 ∧ oddc 29 31104958562 = 14 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (3456106516 + 4831838208*m)) :
    P (3456106516 + 4831838208*m) ↔ P (9*(3456106516 + 4831838208*m) - 1) := by
  have hB : Bottom (3456106516 + 4831838208*m) := Or.inl ((mod_fact 3456106516 4831838208 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (3456106516 + 4831838208*m) ↔ P (92371103 + 129140163*m) := form_run hp 3456106516 29 15 92371103 2 4831838208 129140163 m r27.1 r27.2 (by norm_num) (by norm_num)
  have s9 : P (31104958643 + 43486543872*m) ↔ P (277113271 + 387420489*m) := form_run hp 31104958643 29 14 277113271 4 43486543872 387420489 m r28.1 r28.2 (by norm_num) (by norm_num)
  have q1 : P (729022555 + 1019215872*m) ↔ P (6561202994 + 9172942848*m) := by
    rw [← nine 729022555 1019215872 6561202994 9172942848 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 729022555 1019215872 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 729022555 1019215872 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (729022555 + 1019215872*m) ↔ P (2494019717 + 3486784401*m) := form_run hp 729022555 22 15 2494019717 5 1019215872 3486784401 m r29.1 r29.2 (by norm_num) (by norm_num)
  have up1 : P (6561202994 + 9172942848*m) ↔ P (92371103 + 129140163*m) := form_run hp 6561202994 22 10 92371103 7 9172942848 129140163 m r30.1 r30.2 (by norm_num) (by norm_num)
  have t1 : P (92371103 + 129140163*m) ↔ P (2494019717 + 3486784401*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (2916090226 + 4076863488*m) ↔ P (26244812033 + 36691771392*m) := by
    rw [← nine 2916090226 4076863488 26244812033 36691771392 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 2916090226 4076863488 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2916090226 4076863488 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (2916090226 + 4076863488*m) ↔ P (277113305 + 387420489*m) := form_run hp 2916090226 24 13 277113305 5 4076863488 387420489 m r31.1 r31.2 (by norm_num) (by norm_num)
  have up2 : P (26244812033 + 36691771392*m) ↔ P (2494019717 + 3486784401*m) := form_run hp 26244812033 24 13 2494019717 7 36691771392 3486784401 m r32.1 r32.2 (by norm_num) (by norm_num)
  have t2 : P (2494019717 + 3486784401*m) ↔ P (277113305 + 387420489*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (1296040114 + 1811939328*m) ↔ P (11664361025 + 16307453952*m) := by
    rw [← nine 1296040114 1811939328 11664361025 16307453952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 1296040114 1811939328 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1296040114 1811939328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (1296040114 + 1811939328*m) ↔ P (380128 + 531441*m) := form_run hp 1296040114 26 9 380128 3 1811939328 531441 m r33.1 r33.2 (by norm_num) (by norm_num)
  have up3 : P (11664361025 + 16307453952*m) ↔ P (277113305 + 387420489*m) := form_run hp 11664361025 26 13 277113305 5 16307453952 387420489 m r34.1 r34.2 (by norm_num) (by norm_num)
  have t3 : P (277113305 + 387420489*m) ↔ P (380128 + 531441*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (432013330 + 603979776*m) ↔ P (3888119969 + 5435817984*m) := by
    rw [← nine 432013330 603979776 3888119969 5435817984 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 432013330 603979776 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 432013330 603979776 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (432013330 + 603979776*m) ↔ P (380128 + 531441*m) := form_run hp 432013330 26 10 380128 2 603979776 531441 m r35.1 r35.2 (by norm_num) (by norm_num)
  have up4 : P (3888119969 + 5435817984*m) ↔ P (22446175538 + 31381059609*m) := form_run hp 3888119969 26 18 22446175538 4 5435817984 31381059609 m r36.1 r36.2 (by norm_num) (by norm_num)
  have t4 : P (380128 + 531441*m) ↔ P (22446175538 + 31381059609*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (2187067483 + 3057647616*m) ↔ P (19683607346 + 27518828544*m) := by
    rw [← nine 2187067483 3057647616 19683607346 27518828544 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2187067483 3057647616 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2187067483 3057647616 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (2187067483 + 3057647616*m) ↔ P (22446175538 + 31381059609*m) := form_run hp 2187067483 22 16 22446175538 6 3057647616 31381059609 m r37.1 r37.2 (by norm_num) (by norm_num)
  have up5 : P (19683607346 + 27518828544*m) ↔ P (92371094 + 129140163*m) := form_run hp 19683607346 22 9 92371094 8 27518828544 129140163 m r38.1 r38.2 (by norm_num) (by norm_num)
  have t5 : P (22446175538 + 31381059609*m) ↔ P (92371094 + 129140163*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (3456106507 + 4831838208*m) ↔ P (31104958562 + 43486543872*m) := by
    rw [← nine 3456106507 4831838208 31104958562 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 3456106507 4831838208 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 3456106507 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (3456106507 + 4831838208*m) ↔ P (92371094 + 129140163*m) := form_run hp 3456106507 29 15 92371094 2 4831838208 129140163 m r39.1 r39.2 (by norm_num) (by norm_num)
  have up6 : P (31104958562 + 43486543872*m) ↔ P (277113271 + 387420489*m) := form_run hp 31104958562 29 14 277113271 4 43486543872 387420489 m r40.1 r40.2 (by norm_num) (by norm_num)
  have t6 : P (92371094 + 129140163*m) ↔ P (277113271 + 387420489*m) := lo6.symm.trans (q6.trans up6)
  rw [nine 3456106516 4831838208 31104958643 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (s9.symm)))))))
end c144_103

/-! ### Class n = 139 mod 144  (B = 4664066068 + 4831838208 m), 4 helpers -/
namespace c144_139
theorem r41 : shortcutStep^[29] 4664066068 = 41552048 ∧ oddc 29 4664066068 = 14 := by decide
theorem r42 : shortcutStep^[29] 41976594611 = 124656131 ∧ oddc 29 41976594611 = 13 := by decide
theorem r43 : shortcutStep^[28] 2332033291 = 1538966 ∧ oddc 28 2332033291 = 11 := by decide
theorem r44 : shortcutStep^[28] 20988299618 = 41552048 ∧ oddc 28 20988299618 = 12 := by decide
theorem r45 : shortcutStep^[23] 72876043 = 1538966 ∧ oddc 23 72876043 = 11 := by decide
theorem r46 : shortcutStep^[23] 655884386 = 1538965 ∧ oddc 23 655884386 = 9 := by decide
theorem r47 : shortcutStep^[27] 3498049684 = 1538965 ∧ oddc 27 3498049684 = 10 := by decide
theorem r48 : shortcutStep^[27] 31482447155 = 41552045 ∧ oddc 27 31482447155 = 11 := by decide
theorem r49 : shortcutStep^[29] 4664066059 = 41552045 ∧ oddc 29 4664066059 = 14 := by decide
theorem r50 : shortcutStep^[29] 41976594530 = 124656131 ∧ oddc 29 41976594530 = 13 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (4664066068 + 4831838208*m)) :
    P (4664066068 + 4831838208*m) ↔ P (9*(4664066068 + 4831838208*m) - 1) := by
  have hB : Bottom (4664066068 + 4831838208*m) := Or.inl ((mod_fact 4664066068 4831838208 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (4664066068 + 4831838208*m) ↔ P (41552048 + 43046721*m) := form_run hp 4664066068 29 14 41552048 2 4831838208 43046721 m r41.1 r41.2 (by norm_num) (by norm_num)
  have s9 : P (41976594611 + 43486543872*m) ↔ P (124656131 + 129140163*m) := form_run hp 41976594611 29 13 124656131 4 43486543872 129140163 m r42.1 r42.2 (by norm_num) (by norm_num)
  have q1 : P (2332033291 + 2415919104*m) ↔ P (20988299618 + 21743271936*m) := by
    rw [← nine 2332033291 2415919104 20988299618 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 2332033291 2415919104 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 2332033291 2415919104 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (2332033291 + 2415919104*m) ↔ P (1538966 + 1594323*m) := form_run hp 2332033291 28 11 1538966 2 2415919104 1594323 m r43.1 r43.2 (by norm_num) (by norm_num)
  have up1 : P (20988299618 + 21743271936*m) ↔ P (41552048 + 43046721*m) := form_run hp 20988299618 28 12 41552048 4 21743271936 43046721 m r44.1 r44.2 (by norm_num) (by norm_num)
  have t1 : P (41552048 + 43046721*m) ↔ P (1538966 + 1594323*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (72876043 + 75497472*m) ↔ P (655884386 + 679477248*m) := by
    rw [← nine 72876043 75497472 655884386 679477248 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 72876043 75497472 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 72876043 75497472 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (72876043 + 75497472*m) ↔ P (1538966 + 1594323*m) := form_run hp 72876043 23 11 1538966 2 75497472 1594323 m r45.1 r45.2 (by norm_num) (by norm_num)
  have up2 : P (655884386 + 679477248*m) ↔ P (1538965 + 1594323*m) := form_run hp 655884386 23 9 1538965 4 679477248 1594323 m r46.1 r46.2 (by norm_num) (by norm_num)
  have t2 : P (1538966 + 1594323*m) ↔ P (1538965 + 1594323*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (3498049684 + 3623878656*m) ↔ P (31482447155 + 32614907904*m) := by
    rw [← nine 3498049684 3623878656 31482447155 32614907904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 3498049684 3623878656 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 3498049684 3623878656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (3498049684 + 3623878656*m) ↔ P (1538965 + 1594323*m) := form_run hp 3498049684 27 10 1538965 3 3623878656 1594323 m r47.1 r47.2 (by norm_num) (by norm_num)
  have up3 : P (31482447155 + 32614907904*m) ↔ P (41552045 + 43046721*m) := form_run hp 31482447155 27 11 41552045 5 32614907904 43046721 m r48.1 r48.2 (by norm_num) (by norm_num)
  have t3 : P (1538965 + 1594323*m) ↔ P (41552045 + 43046721*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (4664066059 + 4831838208*m) ↔ P (41976594530 + 43486543872*m) := by
    rw [← nine 4664066059 4831838208 41976594530 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 4664066059 4831838208 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 4664066059 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (4664066059 + 4831838208*m) ↔ P (41552045 + 43046721*m) := form_run hp 4664066059 29 14 41552045 2 4831838208 43046721 m r49.1 r49.2 (by norm_num) (by norm_num)
  have up4 : P (41976594530 + 43486543872*m) ↔ P (124656131 + 129140163*m) := form_run hp 41976594530 29 13 124656131 4 43486543872 129140163 m r50.1 r50.2 (by norm_num) (by norm_num)
  have t4 : P (41552045 + 43046721*m) ↔ P (124656131 + 129140163*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 4664066068 4831838208 41976594611 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c144_139

/-! ### Class n = 13 mod 288  (B = 436207636 + 9663676416 m), 6 helpers -/
namespace c288_13
theorem r51 : shortcutStep^[30] 436207636 = 1943084 ∧ oddc 30 436207636 = 14 := by decide
theorem r52 : shortcutStep^[30] 3925868723 = 17487733 ∧ oddc 30 3925868723 = 14 := by decide
theorem r53 : shortcutStep^[25] 368050699 = 1943084 ∧ oddc 25 368050699 = 11 := by decide
theorem r54 : shortcutStep^[25] 3312456290 = 17487758 ∧ oddc 25 3312456290 = 11 := by decide
theorem r55 : shortcutStep^[29] 218104084 = 647702 ∧ oddc 29 218104084 = 13 := by decide
theorem r56 : shortcutStep^[29] 1962936755 = 17487758 ∧ oddc 29 1962936755 = 14 := by decide
theorem r57 : shortcutStep^[24] 6815755 = 647702 ∧ oddc 24 6815755 = 13 := by decide
theorem r58 : shortcutStep^[24] 61341794 = 647696 ∧ oddc 24 61341794 = 11 := by decide
theorem r59 : shortcutStep^[27] 54525970 = 647696 ∧ oddc 27 54525970 = 13 := by decide
theorem r60 : shortcutStep^[27] 490733729 = 1416506642 ∧ oddc 27 490733729 = 18 := by decide
theorem r61 : shortcutStep^[23] 276037723 = 1416506642 ∧ oddc 23 276037723 = 16 := by decide
theorem r62 : shortcutStep^[23] 2484339506 = 52463213 ∧ oddc 23 2484339506 = 11 := by decide
theorem r63 : shortcutStep^[30] 436207627 = 52463213 ∧ oddc 30 436207627 = 17 := by decide
theorem r64 : shortcutStep^[30] 3925868642 = 17487733 ∧ oddc 30 3925868642 = 14 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (436207636 + 9663676416*m)) :
    P (436207636 + 9663676416*m) ↔ P (9*(436207636 + 9663676416*m) - 1) := by
  have hB : Bottom (436207636 + 9663676416*m) := Or.inl ((mod_fact 436207636 9663676416 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (436207636 + 9663676416*m) ↔ P (1943084 + 43046721*m) := form_run hp 436207636 30 14 1943084 2 9663676416 43046721 m r51.1 r51.2 (by norm_num) (by norm_num)
  have s9 : P (3925868723 + 86973087744*m) ↔ P (17487733 + 387420489*m) := form_run hp 3925868723 30 14 17487733 4 86973087744 387420489 m r52.1 r52.2 (by norm_num) (by norm_num)
  have q1 : P (368050699 + 8153726976*m) ↔ P (3312456290 + 73383542784*m) := by
    rw [← nine 368050699 8153726976 3312456290 73383542784 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 368050699 8153726976 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 368050699 8153726976 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (368050699 + 8153726976*m) ↔ P (1943084 + 43046721*m) := form_run hp 368050699 25 11 1943084 5 8153726976 43046721 m r53.1 r53.2 (by norm_num) (by norm_num)
  have up1 : P (3312456290 + 73383542784*m) ↔ P (17487758 + 387420489*m) := form_run hp 3312456290 25 11 17487758 7 73383542784 387420489 m r54.1 r54.2 (by norm_num) (by norm_num)
  have t1 : P (1943084 + 43046721*m) ↔ P (17487758 + 387420489*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (218104084 + 4831838208*m) ↔ P (1962936755 + 43486543872*m) := by
    rw [← nine 218104084 4831838208 1962936755 43486543872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 218104084 4831838208 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 218104084 4831838208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (218104084 + 4831838208*m) ↔ P (647702 + 14348907*m) := form_run hp 218104084 29 13 647702 2 4831838208 14348907 m r55.1 r55.2 (by norm_num) (by norm_num)
  have up2 : P (1962936755 + 43486543872*m) ↔ P (17487758 + 387420489*m) := form_run hp 1962936755 29 14 17487758 4 43486543872 387420489 m r56.1 r56.2 (by norm_num) (by norm_num)
  have t2 : P (17487758 + 387420489*m) ↔ P (647702 + 14348907*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (6815755 + 150994944*m) ↔ P (61341794 + 1358954496*m) := by
    rw [← nine 6815755 150994944 61341794 1358954496 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 6815755 150994944 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 6815755 150994944 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (6815755 + 150994944*m) ↔ P (647702 + 14348907*m) := form_run hp 6815755 24 13 647702 2 150994944 14348907 m r57.1 r57.2 (by norm_num) (by norm_num)
  have up3 : P (61341794 + 1358954496*m) ↔ P (647696 + 14348907*m) := form_run hp 61341794 24 11 647696 4 1358954496 14348907 m r58.1 r58.2 (by norm_num) (by norm_num)
  have t3 : P (647702 + 14348907*m) ↔ P (647696 + 14348907*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (54525970 + 1207959552*m) ↔ P (490733729 + 10871635968*m) := by
    rw [← nine 54525970 1207959552 490733729 10871635968 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 54525970 1207959552 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 54525970 1207959552 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (54525970 + 1207959552*m) ↔ P (647696 + 14348907*m) := form_run hp 54525970 27 13 647696 2 1207959552 14348907 m r59.1 r59.2 (by norm_num) (by norm_num)
  have up4 : P (490733729 + 10871635968*m) ↔ P (1416506642 + 31381059609*m) := form_run hp 490733729 27 18 1416506642 4 10871635968 31381059609 m r60.1 r60.2 (by norm_num) (by norm_num)
  have t4 : P (647696 + 14348907*m) ↔ P (1416506642 + 31381059609*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (276037723 + 6115295232*m) ↔ P (2484339506 + 55037657088*m) := by
    rw [← nine 276037723 6115295232 2484339506 55037657088 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 276037723 6115295232 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 276037723 6115295232 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (276037723 + 6115295232*m) ↔ P (1416506642 + 31381059609*m) := form_run hp 276037723 23 16 1416506642 6 6115295232 31381059609 m r61.1 r61.2 (by norm_num) (by norm_num)
  have up5 : P (2484339506 + 55037657088*m) ↔ P (52463213 + 1162261467*m) := form_run hp 2484339506 23 11 52463213 8 55037657088 1162261467 m r62.1 r62.2 (by norm_num) (by norm_num)
  have t5 : P (1416506642 + 31381059609*m) ↔ P (52463213 + 1162261467*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (436207627 + 9663676416*m) ↔ P (3925868642 + 86973087744*m) := by
    rw [← nine 436207627 9663676416 3925868642 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 436207627 9663676416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 436207627 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (436207627 + 9663676416*m) ↔ P (52463213 + 1162261467*m) := form_run hp 436207627 30 17 52463213 2 9663676416 1162261467 m r63.1 r63.2 (by norm_num) (by norm_num)
  have up6 : P (3925868642 + 86973087744*m) ↔ P (17487733 + 387420489*m) := form_run hp 3925868642 30 14 17487733 4 86973087744 387420489 m r64.1 r64.2 (by norm_num) (by norm_num)
  have t6 : P (52463213 + 1162261467*m) ↔ P (17487733 + 387420489*m) := lo6.symm.trans (q6.trans up6)
  rw [nine 436207636 9663676416 3925868723 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (s9.symm)))))))
end c288_13

/-! ### Class n = 31 mod 288  (B = 1040187412 + 9663676416 m), 5 helpers -/
namespace c288_31
theorem r65 : shortcutStep^[30] 1040187412 = 13900511 ∧ oddc 30 1040187412 = 15 := by decide
theorem r66 : shortcutStep^[30] 9361686707 = 125104540 ∧ oddc 30 9361686707 = 15 := by decide
theorem r67 : shortcutStep^[28] 780140683 = 41701520 ∧ oddc 28 780140683 = 15 := by decide
theorem r68 : shortcutStep^[28] 7021266146 = 13900511 ∧ oddc 28 7021266146 = 12 := by decide
theorem r69 : shortcutStep^[28] 780140692 = 514835 ∧ oddc 28 780140692 = 11 := by decide
theorem r70 : shortcutStep^[28] 7021266227 = 41701520 ∧ oddc 28 7021266227 = 13 := by decide
theorem r71 : shortcutStep^[27] 130023442 = 514835 ∧ oddc 27 130023442 = 12 := by decide
theorem r72 : shortcutStep^[27] 1170210977 = 3377822867 ∧ oddc 27 1170210977 = 18 := by decide
theorem r73 : shortcutStep^[23] 658243675 = 3377822867 ∧ oddc 23 658243675 = 16 := by decide
theorem r74 : shortcutStep^[23] 5924193074 = 4633502 ∧ oddc 23 5924193074 = 8 := by decide
theorem r75 : shortcutStep^[30] 1040187403 = 4633502 ∧ oddc 30 1040187403 = 14 := by decide
theorem r76 : shortcutStep^[30] 9361686626 = 125104540 ∧ oddc 30 9361686626 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (1040187412 + 9663676416*m)) :
    P (1040187412 + 9663676416*m) ↔ P (9*(1040187412 + 9663676416*m) - 1) := by
  have hB : Bottom (1040187412 + 9663676416*m) := Or.inl ((mod_fact 1040187412 9663676416 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (1040187412 + 9663676416*m) ↔ P (13900511 + 129140163*m) := form_run hp 1040187412 30 15 13900511 2 9663676416 129140163 m r65.1 r65.2 (by norm_num) (by norm_num)
  have s9 : P (9361686707 + 86973087744*m) ↔ P (125104540 + 1162261467*m) := form_run hp 9361686707 30 15 125104540 4 86973087744 1162261467 m r66.1 r66.2 (by norm_num) (by norm_num)
  have q1 : P (780140683 + 7247757312*m) ↔ P (7021266146 + 65229815808*m) := by
    rw [← nine 780140683 7247757312 7021266146 65229815808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 780140683 7247757312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 780140683 7247757312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (780140683 + 7247757312*m) ↔ P (41701520 + 387420489*m) := form_run hp 780140683 28 15 41701520 3 7247757312 387420489 m r67.1 r67.2 (by norm_num) (by norm_num)
  have up1 : P (7021266146 + 65229815808*m) ↔ P (13900511 + 129140163*m) := form_run hp 7021266146 28 12 13900511 5 65229815808 129140163 m r68.1 r68.2 (by norm_num) (by norm_num)
  have t1 : P (13900511 + 129140163*m) ↔ P (41701520 + 387420489*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (780140692 + 7247757312*m) ↔ P (7021266227 + 65229815808*m) := by
    rw [← nine 780140692 7247757312 7021266227 65229815808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 780140692 7247757312 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 780140692 7247757312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (780140692 + 7247757312*m) ↔ P (514835 + 4782969*m) := form_run hp 780140692 28 11 514835 3 7247757312 4782969 m r69.1 r69.2 (by norm_num) (by norm_num)
  have up2 : P (7021266227 + 65229815808*m) ↔ P (41701520 + 387420489*m) := form_run hp 7021266227 28 13 41701520 5 65229815808 387420489 m r70.1 r70.2 (by norm_num) (by norm_num)
  have t2 : P (41701520 + 387420489*m) ↔ P (514835 + 4782969*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (130023442 + 1207959552*m) ↔ P (1170210977 + 10871635968*m) := by
    rw [← nine 130023442 1207959552 1170210977 10871635968 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 130023442 1207959552 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 130023442 1207959552 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (130023442 + 1207959552*m) ↔ P (514835 + 4782969*m) := form_run hp 130023442 27 12 514835 2 1207959552 4782969 m r71.1 r71.2 (by norm_num) (by norm_num)
  have up3 : P (1170210977 + 10871635968*m) ↔ P (3377822867 + 31381059609*m) := form_run hp 1170210977 27 18 3377822867 4 10871635968 31381059609 m r72.1 r72.2 (by norm_num) (by norm_num)
  have t3 : P (514835 + 4782969*m) ↔ P (3377822867 + 31381059609*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (658243675 + 6115295232*m) ↔ P (5924193074 + 55037657088*m) := by
    rw [← nine 658243675 6115295232 5924193074 55037657088 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 658243675 6115295232 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 658243675 6115295232 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (658243675 + 6115295232*m) ↔ P (3377822867 + 31381059609*m) := form_run hp 658243675 23 16 3377822867 6 6115295232 31381059609 m r73.1 r73.2 (by norm_num) (by norm_num)
  have up4 : P (5924193074 + 55037657088*m) ↔ P (4633502 + 43046721*m) := form_run hp 5924193074 23 8 4633502 8 55037657088 43046721 m r74.1 r74.2 (by norm_num) (by norm_num)
  have t4 : P (3377822867 + 31381059609*m) ↔ P (4633502 + 43046721*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (1040187403 + 9663676416*m) ↔ P (9361686626 + 86973087744*m) := by
    rw [← nine 1040187403 9663676416 9361686626 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1040187403 9663676416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1040187403 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (1040187403 + 9663676416*m) ↔ P (4633502 + 43046721*m) := form_run hp 1040187403 30 14 4633502 2 9663676416 43046721 m r75.1 r75.2 (by norm_num) (by norm_num)
  have up5 : P (9361686626 + 86973087744*m) ↔ P (125104540 + 1162261467*m) := form_run hp 9361686626 30 15 125104540 4 86973087744 1162261467 m r76.1 r76.2 (by norm_num) (by norm_num)
  have t5 : P (4633502 + 43046721*m) ↔ P (125104540 + 1162261467*m) := lo5.symm.trans (q5.trans up5)
  rw [nine 1040187412 9663676416 9361686707 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (s9.symm))))))
end c288_31

end CollatzConjecture.ThreeRow224Height23p1
