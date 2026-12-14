import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 224 at the original Three wallet, exact height 25: class theorems, part 2 of 6

Generated chain certificates consumed by `ThreeRow224Height25.q224_height25`; see that file. -/

namespace CollatzConjecture.ThreeRow224Height25p2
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

/-! ### Class n = 577 mod 1152  (B = 77443629076 + 154618822656 m), 1 helpers -/
namespace c1152_577
theorem r127 : shortcutStep^[34] 77443629076 = 64682183 ∧ oddc 34 77443629076 = 15 := by decide
theorem r128 : shortcutStep^[34] 696992661683 = 1746418925 ∧ oddc 34 696992661683 = 16 := by decide
theorem r129 : shortcutStep^[7] 919924372 = 64682183 ∧ oddc 7 919924372 = 2 := by decide
theorem r130 : shortcutStep^[7] 8279319347 = 1746418925 ∧ oddc 7 8279319347 = 3 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (77443629076 + 154618822656*m)) :
    P (77443629076 + 154618822656*m) ↔ P (9*(77443629076 + 154618822656*m) - 1) := by
  have hB : Bottom (77443629076 + 154618822656*m) := Or.inl ((mod_fact 77443629076 154618822656 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (77443629076 + 154618822656*m) ↔ P (64682183 + 129140163*m) := form_run hp 77443629076 34 15 64682183 2 154618822656 129140163 m r127.1 r127.2 (by norm_num) (by norm_num)
  have s9 : P (696992661683 + 1391569403904*m) ↔ P (1746418925 + 3486784401*m) := form_run hp 696992661683 34 16 1746418925 4 1391569403904 3486784401 m r128.1 r128.2 (by norm_num) (by norm_num)
  have q1 : P (919924372 + 1836660096*m) ↔ P (8279319347 + 16529940864*m) := by
    rw [← nine 919924372 1836660096 8279319347 16529940864 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 919924372 1836660096 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 919924372 1836660096 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (919924372 + 1836660096*m) ↔ P (64682183 + 129140163*m) := form_run hp 919924372 7 2 64682183 15 1836660096 129140163 m r129.1 r129.2 (by norm_num) (by norm_num)
  have up1 : P (8279319347 + 16529940864*m) ↔ P (1746418925 + 3486784401*m) := form_run hp 8279319347 7 3 1746418925 17 16529940864 3486784401 m r130.1 r130.2 (by norm_num) (by norm_num)
  have t1 : P (64682183 + 129140163*m) ↔ P (1746418925 + 3486784401*m) := lo1.symm.trans (q1.trans up1)
  rw [nine 77443629076 154618822656 696992661683 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (s9.symm))
end c1152_577

/-! ### Class n = 793 mod 1152  (B = 106434658324 + 154618822656 m), 4 helpers -/
namespace c1152_793
theorem r131 : shortcutStep^[34] 106434658324 = 266687891 ∧ oddc 34 106434658324 = 16 := by decide
theorem r132 : shortcutStep^[34] 957911924915 = 7200573002 ∧ oddc 34 957911924915 = 17 := by decide
theorem r133 : shortcutStep^[31] 39912997204 = 3292444 ∧ oddc 31 39912997204 = 11 := by decide
theorem r134 : shortcutStep^[31] 359216974835 = 266687891 ∧ oddc 31 359216974835 = 13 := by decide
theorem r135 : shortcutStep^[28] 1663041556 = 3292444 ∧ oddc 28 1663041556 = 12 := by decide
theorem r136 : shortcutStep^[28] 14967374003 = 29631989 ∧ oddc 28 14967374003 = 12 := by decide
theorem r137 : shortcutStep^[27] 67353182452 = 29631989 ∧ oddc 27 67353182452 = 10 := by decide
theorem r138 : shortcutStep^[27] 606178642067 = 800063669 ∧ oddc 27 606178642067 = 11 := by decide
theorem r139 : shortcutStep^[34] 106434658315 = 800063669 ∧ oddc 34 106434658315 = 17 := by decide
theorem r140 : shortcutStep^[34] 957911924834 = 7200573002 ∧ oddc 34 957911924834 = 17 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (106434658324 + 154618822656*m)) :
    P (106434658324 + 154618822656*m) ↔ P (9*(106434658324 + 154618822656*m) - 1) := by
  have hB : Bottom (106434658324 + 154618822656*m) := Or.inl ((mod_fact 106434658324 154618822656 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (106434658324 + 154618822656*m) ↔ P (266687891 + 387420489*m) := form_run hp 106434658324 34 16 266687891 2 154618822656 387420489 m r131.1 r131.2 (by norm_num) (by norm_num)
  have s9 : P (957911924915 + 1391569403904*m) ↔ P (7200573002 + 10460353203*m) := form_run hp 957911924915 34 17 7200573002 4 1391569403904 10460353203 m r132.1 r132.2 (by norm_num) (by norm_num)
  have q1 : P (39912997204 + 57982058496*m) ↔ P (359216974835 + 521838526464*m) := by
    rw [← nine 39912997204 57982058496 359216974835 521838526464 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 39912997204 57982058496 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 39912997204 57982058496 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (39912997204 + 57982058496*m) ↔ P (3292444 + 4782969*m) := form_run hp 39912997204 31 11 3292444 3 57982058496 4782969 m r133.1 r133.2 (by norm_num) (by norm_num)
  have up1 : P (359216974835 + 521838526464*m) ↔ P (266687891 + 387420489*m) := form_run hp 359216974835 31 13 266687891 5 521838526464 387420489 m r134.1 r134.2 (by norm_num) (by norm_num)
  have t1 : P (266687891 + 387420489*m) ↔ P (3292444 + 4782969*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (1663041556 + 2415919104*m) ↔ P (14967374003 + 21743271936*m) := by
    rw [← nine 1663041556 2415919104 14967374003 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1663041556 2415919104 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1663041556 2415919104 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (1663041556 + 2415919104*m) ↔ P (3292444 + 4782969*m) := form_run hp 1663041556 28 12 3292444 2 2415919104 4782969 m r135.1 r135.2 (by norm_num) (by norm_num)
  have up2 : P (14967374003 + 21743271936*m) ↔ P (29631989 + 43046721*m) := form_run hp 14967374003 28 12 29631989 4 21743271936 43046721 m r136.1 r136.2 (by norm_num) (by norm_num)
  have t2 : P (3292444 + 4782969*m) ↔ P (29631989 + 43046721*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (67353182452 + 97844723712*m) ↔ P (606178642067 + 880602513408*m) := by
    rw [← nine 67353182452 97844723712 606178642067 880602513408 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 67353182452 97844723712 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 67353182452 97844723712 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (67353182452 + 97844723712*m) ↔ P (29631989 + 43046721*m) := form_run hp 67353182452 27 10 29631989 6 97844723712 43046721 m r137.1 r137.2 (by norm_num) (by norm_num)
  have up3 : P (606178642067 + 880602513408*m) ↔ P (800063669 + 1162261467*m) := form_run hp 606178642067 27 11 800063669 8 880602513408 1162261467 m r138.1 r138.2 (by norm_num) (by norm_num)
  have t3 : P (29631989 + 43046721*m) ↔ P (800063669 + 1162261467*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (106434658315 + 154618822656*m) ↔ P (957911924834 + 1391569403904*m) := by
    rw [← nine 106434658315 154618822656 957911924834 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 106434658315 154618822656 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 106434658315 154618822656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (106434658315 + 154618822656*m) ↔ P (800063669 + 1162261467*m) := form_run hp 106434658315 34 17 800063669 2 154618822656 1162261467 m r139.1 r139.2 (by norm_num) (by norm_num)
  have up4 : P (957911924834 + 1391569403904*m) ↔ P (7200573002 + 10460353203*m) := form_run hp 957911924834 34 17 7200573002 4 1391569403904 10460353203 m r140.1 r140.2 (by norm_num) (by norm_num)
  have t4 : P (800063669 + 1162261467*m) ↔ P (7200573002 + 10460353203*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 106434658324 154618822656 957911924915 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c1152_793

/-! ### Class n = 811 mod 1152  (B = 108850577428 + 154618822656 m), 2 helpers -/
namespace c1152_811
theorem r141 : shortcutStep^[34] 108850577428 = 818224010 ∧ oddc 34 108850577428 = 17 := by decide
theorem r142 : shortcutStep^[34] 979655196851 = 90913778 ∧ oddc 34 979655196851 = 13 := by decide
theorem r143 : shortcutStep^[25] 51661505044 = 3367177 ∧ oddc 25 51661505044 = 7 := by decide
theorem r144 : shortcutStep^[25] 464953545395 = 818224010 ∧ oddc 25 464953545395 = 10 := by decide
theorem r145 : shortcutStep^[26] 1275592690 = 90913778 ∧ oddc 26 1275592690 = 14 := by decide
theorem r146 : shortcutStep^[26] 11480334209 = 3367177 ∧ oddc 26 11480334209 = 9 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (108850577428 + 154618822656*m)) :
    P (108850577428 + 154618822656*m) ↔ P (9*(108850577428 + 154618822656*m) - 1) := by
  have hB : Bottom (108850577428 + 154618822656*m) := Or.inl ((mod_fact 108850577428 154618822656 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (108850577428 + 154618822656*m) ↔ P (818224010 + 1162261467*m) := form_run hp 108850577428 34 17 818224010 2 154618822656 1162261467 m r141.1 r141.2 (by norm_num) (by norm_num)
  have s9 : P (979655196851 + 1391569403904*m) ↔ P (90913778 + 129140163*m) := form_run hp 979655196851 34 13 90913778 4 1391569403904 129140163 m r142.1 r142.2 (by norm_num) (by norm_num)
  have q1 : P (51661505044 + 73383542784*m) ↔ P (464953545395 + 660451885056*m) := by
    rw [← nine 51661505044 73383542784 464953545395 660451885056 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 51661505044 73383542784 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 51661505044 73383542784 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (51661505044 + 73383542784*m) ↔ P (3367177 + 4782969*m) := form_run hp 51661505044 25 7 3367177 7 73383542784 4782969 m r143.1 r143.2 (by norm_num) (by norm_num)
  have up1 : P (464953545395 + 660451885056*m) ↔ P (818224010 + 1162261467*m) := form_run hp 464953545395 25 10 818224010 9 660451885056 1162261467 m r144.1 r144.2 (by norm_num) (by norm_num)
  have t1 : P (818224010 + 1162261467*m) ↔ P (3367177 + 4782969*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (1275592690 + 1811939328*m) ↔ P (11480334209 + 16307453952*m) := by
    rw [← nine 1275592690 1811939328 11480334209 16307453952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 1275592690 1811939328 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1275592690 1811939328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (1275592690 + 1811939328*m) ↔ P (90913778 + 129140163*m) := form_run hp 1275592690 26 14 90913778 3 1811939328 129140163 m r145.1 r145.2 (by norm_num) (by norm_num)
  have up2 : P (11480334209 + 16307453952*m) ↔ P (3367177 + 4782969*m) := form_run hp 11480334209 26 9 3367177 5 16307453952 4782969 m r146.1 r146.2 (by norm_num) (by norm_num)
  have t2 : P (3367177 + 4782969*m) ↔ P (90913778 + 129140163*m) := up2.symm.trans (q2.symm.trans lo2)
  rw [nine 108850577428 154618822656 979655196851 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c1152_811

/-! ### Class n = 847 mod 1152  (B = 113682415636 + 154618822656 m), 2 helpers -/
namespace c1152_847
theorem r147 : shortcutStep^[34] 113682415636 = 854544680 ∧ oddc 34 113682415636 = 17 := by decide
theorem r148 : shortcutStep^[34] 1023141740723 = 854544673 ∧ oddc 34 1023141740723 = 15 := by decide
theorem r149 : shortcutStep^[32] 85261811851 = 7690902068 ∧ oddc 32 85261811851 = 18 := by decide
theorem r150 : shortcutStep^[32] 767356306658 = 854544680 ∧ oddc 32 767356306658 = 14 := by decide
theorem r151 : shortcutStep^[34] 113682415627 = 7690902068 ∧ oddc 34 113682415627 = 19 := by decide
theorem r152 : shortcutStep^[34] 1023141740642 = 854544673 ∧ oddc 34 1023141740642 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (113682415636 + 154618822656*m)) :
    P (113682415636 + 154618822656*m) ↔ P (9*(113682415636 + 154618822656*m) - 1) := by
  have hB : Bottom (113682415636 + 154618822656*m) := Or.inl ((mod_fact 113682415636 154618822656 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (113682415636 + 154618822656*m) ↔ P (854544680 + 1162261467*m) := form_run hp 113682415636 34 17 854544680 2 154618822656 1162261467 m r147.1 r147.2 (by norm_num) (by norm_num)
  have s9 : P (1023141740723 + 1391569403904*m) ↔ P (854544673 + 1162261467*m) := form_run hp 1023141740723 34 15 854544673 4 1391569403904 1162261467 m r148.1 r148.2 (by norm_num) (by norm_num)
  have q1 : P (85261811851 + 115964116992*m) ↔ P (767356306658 + 1043677052928*m) := by
    rw [← nine 85261811851 115964116992 767356306658 1043677052928 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 85261811851 115964116992 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 85261811851 115964116992 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (85261811851 + 115964116992*m) ↔ P (7690902068 + 10460353203*m) := form_run hp 85261811851 32 18 7690902068 3 115964116992 10460353203 m r149.1 r149.2 (by norm_num) (by norm_num)
  have up1 : P (767356306658 + 1043677052928*m) ↔ P (854544680 + 1162261467*m) := form_run hp 767356306658 32 14 854544680 5 1043677052928 1162261467 m r150.1 r150.2 (by norm_num) (by norm_num)
  have t1 : P (854544680 + 1162261467*m) ↔ P (7690902068 + 10460353203*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (113682415627 + 154618822656*m) ↔ P (1023141740642 + 1391569403904*m) := by
    rw [← nine 113682415627 154618822656 1023141740642 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 113682415627 154618822656 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 113682415627 154618822656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (113682415627 + 154618822656*m) ↔ P (7690902068 + 10460353203*m) := form_run hp 113682415627 34 19 7690902068 2 154618822656 10460353203 m r151.1 r151.2 (by norm_num) (by norm_num)
  have up2 : P (1023141740642 + 1391569403904*m) ↔ P (854544673 + 1162261467*m) := form_run hp 1023141740642 34 15 854544673 4 1391569403904 1162261467 m r152.1 r152.2 (by norm_num) (by norm_num)
  have t2 : P (7690902068 + 10460353203*m) ↔ P (854544673 + 1162261467*m) := lo2.symm.trans (q2.trans up2)
  rw [nine 113682415636 154618822656 1023141740723 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c1152_847

/-! ### Class n = 955 mod 1152  (B = 128177930260 + 154618822656 m), 3 helpers -/
namespace c1152_955
theorem r153 : shortcutStep^[34] 128177930260 = 35685433 ∧ oddc 34 128177930260 = 14 := by decide
theorem r154 : shortcutStep^[34] 1153601372339 = 963506686 ∧ oddc 34 1153601372339 = 15 := by decide
theorem r155 : shortcutStep^[32] 96133447963 = 8671560191 ∧ oddc 32 96133447963 = 18 := by decide
theorem r156 : shortcutStep^[32] 865201031666 = 35685433 ∧ oddc 32 865201031666 = 11 := by decide
theorem r157 : shortcutStep^[24] 30417223771 = 8671560191 ∧ oddc 24 30417223771 = 14 := by decide
theorem r158 : shortcutStep^[24] 273755013938 = 321168896 ∧ oddc 24 273755013938 = 9 := by decide
theorem r159 : shortcutStep^[34] 128177930251 = 321168896 ∧ oddc 34 128177930251 = 16 := by decide
theorem r160 : shortcutStep^[34] 1153601372258 = 963506686 ∧ oddc 34 1153601372258 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (128177930260 + 154618822656*m)) :
    P (128177930260 + 154618822656*m) ↔ P (9*(128177930260 + 154618822656*m) - 1) := by
  have hB : Bottom (128177930260 + 154618822656*m) := Or.inl ((mod_fact 128177930260 154618822656 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (128177930260 + 154618822656*m) ↔ P (35685433 + 43046721*m) := form_run hp 128177930260 34 14 35685433 2 154618822656 43046721 m r153.1 r153.2 (by norm_num) (by norm_num)
  have s9 : P (1153601372339 + 1391569403904*m) ↔ P (963506686 + 1162261467*m) := form_run hp 1153601372339 34 15 963506686 4 1391569403904 1162261467 m r154.1 r154.2 (by norm_num) (by norm_num)
  have q1 : P (96133447963 + 115964116992*m) ↔ P (865201031666 + 1043677052928*m) := by
    rw [← nine 96133447963 115964116992 865201031666 1043677052928 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 96133447963 115964116992 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 96133447963 115964116992 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (96133447963 + 115964116992*m) ↔ P (8671560191 + 10460353203*m) := form_run hp 96133447963 32 18 8671560191 3 115964116992 10460353203 m r155.1 r155.2 (by norm_num) (by norm_num)
  have up1 : P (865201031666 + 1043677052928*m) ↔ P (35685433 + 43046721*m) := form_run hp 865201031666 32 11 35685433 5 1043677052928 43046721 m r156.1 r156.2 (by norm_num) (by norm_num)
  have t1 : P (35685433 + 43046721*m) ↔ P (8671560191 + 10460353203*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (30417223771 + 36691771392*m) ↔ P (273755013938 + 330225942528*m) := by
    rw [← nine 30417223771 36691771392 273755013938 330225942528 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 30417223771 36691771392 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 30417223771 36691771392 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (30417223771 + 36691771392*m) ↔ P (8671560191 + 10460353203*m) := form_run hp 30417223771 24 14 8671560191 7 36691771392 10460353203 m r157.1 r157.2 (by norm_num) (by norm_num)
  have up2 : P (273755013938 + 330225942528*m) ↔ P (321168896 + 387420489*m) := form_run hp 273755013938 24 9 321168896 9 330225942528 387420489 m r158.1 r158.2 (by norm_num) (by norm_num)
  have t2 : P (8671560191 + 10460353203*m) ↔ P (321168896 + 387420489*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (128177930251 + 154618822656*m) ↔ P (1153601372258 + 1391569403904*m) := by
    rw [← nine 128177930251 154618822656 1153601372258 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 128177930251 154618822656 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 128177930251 154618822656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (128177930251 + 154618822656*m) ↔ P (321168896 + 387420489*m) := form_run hp 128177930251 34 16 321168896 2 154618822656 387420489 m r159.1 r159.2 (by norm_num) (by norm_num)
  have up3 : P (1153601372258 + 1391569403904*m) ↔ P (963506686 + 1162261467*m) := form_run hp 1153601372258 34 15 963506686 4 1391569403904 1162261467 m r160.1 r160.2 (by norm_num) (by norm_num)
  have t3 : P (321168896 + 387420489*m) ↔ P (963506686 + 1162261467*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 128177930260 154618822656 1153601372339 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c1152_955

/-! ### Class n = 991 mod 1152  (B = 133009768468 + 154618822656 m), 2 helpers -/
namespace c1152_991
theorem r161 : shortcutStep^[34] 133009768468 = 37030643 ∧ oddc 34 133009768468 = 14 := by decide
theorem r162 : shortcutStep^[34] 1197087916211 = 8998446208 ∧ oddc 34 1197087916211 = 17 := by decide
theorem r163 : shortcutStep^[26] 126255366388 = 37030643 ∧ oddc 26 126255366388 = 9 := by decide
theorem r164 : shortcutStep^[26] 1136298297491 = 2999482073 ∧ oddc 26 1136298297491 = 11 := by decide
theorem r165 : shortcutStep^[34] 133009768459 = 2999482073 ∧ oddc 34 133009768459 = 18 := by decide
theorem r166 : shortcutStep^[34] 1197087916130 = 8998446208 ∧ oddc 34 1197087916130 = 17 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (133009768468 + 154618822656*m)) :
    P (133009768468 + 154618822656*m) ↔ P (9*(133009768468 + 154618822656*m) - 1) := by
  have hB : Bottom (133009768468 + 154618822656*m) := Or.inl ((mod_fact 133009768468 154618822656 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (133009768468 + 154618822656*m) ↔ P (37030643 + 43046721*m) := form_run hp 133009768468 34 14 37030643 2 154618822656 43046721 m r161.1 r161.2 (by norm_num) (by norm_num)
  have s9 : P (1197087916211 + 1391569403904*m) ↔ P (8998446208 + 10460353203*m) := form_run hp 1197087916211 34 17 8998446208 4 1391569403904 10460353203 m r162.1 r162.2 (by norm_num) (by norm_num)
  have q1 : P (126255366388 + 146767085568*m) ↔ P (1136298297491 + 1320903770112*m) := by
    rw [← nine 126255366388 146767085568 1136298297491 1320903770112 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 126255366388 146767085568 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 126255366388 146767085568 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (126255366388 + 146767085568*m) ↔ P (37030643 + 43046721*m) := form_run hp 126255366388 26 9 37030643 7 146767085568 43046721 m r163.1 r163.2 (by norm_num) (by norm_num)
  have up1 : P (1136298297491 + 1320903770112*m) ↔ P (2999482073 + 3486784401*m) := form_run hp 1136298297491 26 11 2999482073 9 1320903770112 3486784401 m r164.1 r164.2 (by norm_num) (by norm_num)
  have t1 : P (37030643 + 43046721*m) ↔ P (2999482073 + 3486784401*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (133009768459 + 154618822656*m) ↔ P (1197087916130 + 1391569403904*m) := by
    rw [← nine 133009768459 154618822656 1197087916130 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 133009768459 154618822656 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 133009768459 154618822656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (133009768459 + 154618822656*m) ↔ P (2999482073 + 3486784401*m) := form_run hp 133009768459 34 18 2999482073 2 154618822656 3486784401 m r165.1 r165.2 (by norm_num) (by norm_num)
  have up2 : P (1197087916130 + 1391569403904*m) ↔ P (8998446208 + 10460353203*m) := form_run hp 1197087916130 34 17 8998446208 4 1391569403904 10460353203 m r166.1 r166.2 (by norm_num) (by norm_num)
  have t2 : P (2999482073 + 3486784401*m) ↔ P (8998446208 + 10460353203*m) := lo2.symm.trans (q2.trans up2)
  rw [nine 133009768468 154618822656 1197087916211 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c1152_991

/-! ### Class n = 1081 mod 1152  (B = 145089363988 + 154618822656 m), 4 helpers -/
namespace c1152_1081
theorem r167 : shortcutStep^[34] 145089363988 = 363543013 ∧ oddc 34 145089363988 = 16 := by decide
theorem r168 : shortcutStep^[34] 1305804275891 = 3271887101 ∧ oddc 34 1305804275891 = 16 := by decide
theorem r169 : shortcutStep^[32] 108817023547 = 40393669 ∧ oddc 32 108817023547 = 13 := by decide
theorem r170 : shortcutStep^[32] 979353211922 = 363543013 ∧ oddc 32 979353211922 = 13 := by decide
theorem r171 : shortcutStep^[32] 108817023124 = 40393669 ∧ oddc 32 108817023124 = 13 := by decide
theorem r172 : shortcutStep^[32] 979353208115 = 29446983931 ∧ oddc 32 979353208115 = 17 := by decide
theorem r173 : shortcutStep^[12] 55150821298 = 1090629035 ∧ oddc 12 55150821298 = 4 := by decide
theorem r174 : shortcutStep^[12] 496357391681 = 29446983931 ∧ oddc 12 496357391681 = 5 := by decide
theorem r175 : shortcutStep^[29] 122419150939 = 3271887101 ∧ oddc 29 122419150939 = 15 := by decide
theorem r176 : shortcutStep^[29] 1101772358450 = 1090629035 ∧ oddc 29 1101772358450 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (145089363988 + 154618822656*m)) :
    P (145089363988 + 154618822656*m) ↔ P (9*(145089363988 + 154618822656*m) - 1) := by
  have hB : Bottom (145089363988 + 154618822656*m) := Or.inl ((mod_fact 145089363988 154618822656 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (145089363988 + 154618822656*m) ↔ P (363543013 + 387420489*m) := form_run hp 145089363988 34 16 363543013 2 154618822656 387420489 m r167.1 r167.2 (by norm_num) (by norm_num)
  have s9 : P (1305804275891 + 1391569403904*m) ↔ P (3271887101 + 3486784401*m) := form_run hp 1305804275891 34 16 3271887101 4 1391569403904 3486784401 m r168.1 r168.2 (by norm_num) (by norm_num)
  have q1 : P (108817023547 + 115964116992*m) ↔ P (979353211922 + 1043677052928*m) := by
    rw [← nine 108817023547 115964116992 979353211922 1043677052928 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 108817023547 115964116992 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 108817023547 115964116992 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (108817023547 + 115964116992*m) ↔ P (40393669 + 43046721*m) := form_run hp 108817023547 32 13 40393669 3 115964116992 43046721 m r169.1 r169.2 (by norm_num) (by norm_num)
  have up1 : P (979353211922 + 1043677052928*m) ↔ P (363543013 + 387420489*m) := form_run hp 979353211922 32 13 363543013 5 1043677052928 387420489 m r170.1 r170.2 (by norm_num) (by norm_num)
  have t1 : P (363543013 + 387420489*m) ↔ P (40393669 + 43046721*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (108817023124 + 115964116992*m) ↔ P (979353208115 + 1043677052928*m) := by
    rw [← nine 108817023124 115964116992 979353208115 1043677052928 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 108817023124 115964116992 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 108817023124 115964116992 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (108817023124 + 115964116992*m) ↔ P (40393669 + 43046721*m) := form_run hp 108817023124 32 13 40393669 3 115964116992 43046721 m r171.1 r171.2 (by norm_num) (by norm_num)
  have up2 : P (979353208115 + 1043677052928*m) ↔ P (29446983931 + 31381059609*m) := form_run hp 979353208115 32 17 29446983931 5 1043677052928 31381059609 m r172.1 r172.2 (by norm_num) (by norm_num)
  have t2 : P (40393669 + 43046721*m) ↔ P (29446983931 + 31381059609*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (55150821298 + 58773123072*m) ↔ P (496357391681 + 528958107648*m) := by
    rw [← nine 55150821298 58773123072 496357391681 528958107648 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 55150821298 58773123072 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 55150821298 58773123072 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (55150821298 + 58773123072*m) ↔ P (1090629035 + 1162261467*m) := form_run hp 55150821298 12 4 1090629035 15 58773123072 1162261467 m r173.1 r173.2 (by norm_num) (by norm_num)
  have up3 : P (496357391681 + 528958107648*m) ↔ P (29446983931 + 31381059609*m) := form_run hp 496357391681 12 5 29446983931 17 528958107648 31381059609 m r174.1 r174.2 (by norm_num) (by norm_num)
  have t3 : P (29446983931 + 31381059609*m) ↔ P (1090629035 + 1162261467*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (122419150939 + 130459631616*m) ↔ P (1101772358450 + 1174136684544*m) := by
    rw [← nine 122419150939 130459631616 1101772358450 1174136684544 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 122419150939 130459631616 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 122419150939 130459631616 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (122419150939 + 130459631616*m) ↔ P (3271887101 + 3486784401*m) := form_run hp 122419150939 29 15 3271887101 5 130459631616 3486784401 m r175.1 r175.2 (by norm_num) (by norm_num)
  have up4 : P (1101772358450 + 1174136684544*m) ↔ P (1090629035 + 1162261467*m) := form_run hp 1101772358450 29 12 1090629035 7 1174136684544 1162261467 m r176.1 r176.2 (by norm_num) (by norm_num)
  have t4 : P (1090629035 + 1162261467*m) ↔ P (3271887101 + 3486784401*m) := up4.symm.trans (q4.symm.trans lo4)
  rw [nine 145089363988 154618822656 1305804275891 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c1152_1081

/-! ### Class n = 379 mod 2304  (B = 50868518932 + 309237645312 m), 4 helpers -/
namespace c2304_379
theorem r177 : shortcutStep^[35] 50868518932 = 21243109 ∧ oddc 35 50868518932 = 15 := by decide
theorem r178 : shortcutStep^[35] 457816670387 = 573563929 ∧ oddc 35 457816670387 = 16 := by decide
theorem r179 : shortcutStep^[33] 38151389611 = 21243109 ∧ oddc 33 38151389611 = 14 := by decide
theorem r180 : shortcutStep^[33] 343362506498 = 15486226211 ∧ oddc 33 343362506498 = 18 := by decide
theorem r181 : shortcutStep^[29] 7153385554 = 15486226220 ∧ oddc 29 7153385554 = 19 := by decide
theorem r182 : shortcutStep^[29] 64380469985 = 15486226211 ∧ oddc 29 64380469985 = 17 := by decide
theorem r183 : shortcutStep^[18] 7638893659 = 15486226220 ∧ oddc 18 7638893659 = 12 := by decide
theorem r184 : shortcutStep^[18] 68750042930 = 63729326 ∧ oddc 18 68750042930 = 5 := by decide
theorem r185 : shortcutStep^[35] 50868518923 = 63729326 ∧ oddc 35 50868518923 = 16 := by decide
theorem r186 : shortcutStep^[35] 457816670306 = 573563929 ∧ oddc 35 457816670306 = 16 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (50868518932 + 309237645312*m)) :
    P (50868518932 + 309237645312*m) ↔ P (9*(50868518932 + 309237645312*m) - 1) := by
  have hB : Bottom (50868518932 + 309237645312*m) := Or.inl ((mod_fact 50868518932 309237645312 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (50868518932 + 309237645312*m) ↔ P (21243109 + 129140163*m) := form_run hp 50868518932 35 15 21243109 2 309237645312 129140163 m r177.1 r177.2 (by norm_num) (by norm_num)
  have s9 : P (457816670387 + 2783138807808*m) ↔ P (573563929 + 3486784401*m) := form_run hp 457816670387 35 16 573563929 4 2783138807808 3486784401 m r178.1 r178.2 (by norm_num) (by norm_num)
  have q1 : P (38151389611 + 231928233984*m) ↔ P (343362506498 + 2087354105856*m) := by
    rw [← nine 38151389611 231928233984 343362506498 2087354105856 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 38151389611 231928233984 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 38151389611 231928233984 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (38151389611 + 231928233984*m) ↔ P (21243109 + 129140163*m) := form_run hp 38151389611 33 14 21243109 3 231928233984 129140163 m r179.1 r179.2 (by norm_num) (by norm_num)
  have up1 : P (343362506498 + 2087354105856*m) ↔ P (15486226211 + 94143178827*m) := form_run hp 343362506498 33 18 15486226211 5 2087354105856 94143178827 m r180.1 r180.2 (by norm_num) (by norm_num)
  have t1 : P (21243109 + 129140163*m) ↔ P (15486226211 + 94143178827*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (7153385554 + 43486543872*m) ↔ P (64380469985 + 391378894848*m) := by
    rw [← nine 7153385554 43486543872 64380469985 391378894848 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 7153385554 43486543872 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 7153385554 43486543872 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (7153385554 + 43486543872*m) ↔ P (15486226220 + 94143178827*m) := form_run hp 7153385554 29 19 15486226220 4 43486543872 94143178827 m r181.1 r181.2 (by norm_num) (by norm_num)
  have up2 : P (64380469985 + 391378894848*m) ↔ P (15486226211 + 94143178827*m) := form_run hp 64380469985 29 17 15486226211 6 391378894848 94143178827 m r182.1 r182.2 (by norm_num) (by norm_num)
  have t2 : P (15486226211 + 94143178827*m) ↔ P (15486226220 + 94143178827*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (7638893659 + 46438023168*m) ↔ P (68750042930 + 417942208512*m) := by
    rw [← nine 7638893659 46438023168 68750042930 417942208512 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 7638893659 46438023168 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 7638893659 46438023168 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (7638893659 + 46438023168*m) ↔ P (15486226220 + 94143178827*m) := form_run hp 7638893659 18 12 15486226220 11 46438023168 94143178827 m r183.1 r183.2 (by norm_num) (by norm_num)
  have up3 : P (68750042930 + 417942208512*m) ↔ P (63729326 + 387420489*m) := form_run hp 68750042930 18 5 63729326 13 417942208512 387420489 m r184.1 r184.2 (by norm_num) (by norm_num)
  have t3 : P (15486226220 + 94143178827*m) ↔ P (63729326 + 387420489*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (50868518923 + 309237645312*m) ↔ P (457816670306 + 2783138807808*m) := by
    rw [← nine 50868518923 309237645312 457816670306 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 50868518923 309237645312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 50868518923 309237645312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (50868518923 + 309237645312*m) ↔ P (63729326 + 387420489*m) := form_run hp 50868518923 35 16 63729326 2 309237645312 387420489 m r185.1 r185.2 (by norm_num) (by norm_num)
  have up4 : P (457816670306 + 2783138807808*m) ↔ P (573563929 + 3486784401*m) := form_run hp 457816670306 35 16 573563929 4 2783138807808 3486784401 m r186.1 r186.2 (by norm_num) (by norm_num)
  have t4 : P (63729326 + 387420489*m) ↔ P (573563929 + 3486784401*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 50868518932 309237645312 457816670387 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c2304_379

/-! ### Class n = 415 mod 2304  (B = 55700357140 + 309237645312 m), 5 helpers -/
namespace c2304_415
theorem r187 : shortcutStep^[35] 55700357140 = 23260924 ∧ oddc 35 55700357140 = 15 := by decide
theorem r188 : shortcutStep^[35] 501303214259 = 5652404410 ∧ oddc 35 501303214259 = 18 := by decide
theorem r189 : shortcutStep^[34] 27850178674 = 23260924 ∧ oddc 34 27850178674 = 15 := by decide
theorem r190 : shortcutStep^[34] 250651608065 = 23260925 ∧ oddc 34 250651608065 = 13 := by decide
theorem r191 : shortcutStep^[32] 6962544658 = 23260925 ∧ oddc 32 6962544658 = 15 := by decide
theorem r192 : shortcutStep^[32] 62662901921 = 628044935 ∧ oddc 32 62662901921 = 16 := by decide
theorem r193 : shortcutStep^[28] 35247882331 = 628044935 ∧ oddc 28 35247882331 = 14 := by decide
theorem r194 : shortcutStep^[28] 317230940978 = 1884134807 ∧ oddc 28 317230940978 = 13 := by decide
theorem r195 : shortcutStep^[18] 25093463131 = 1884134807 ∧ oddc 18 25093463131 = 9 := by decide
theorem r196 : shortcutStep^[18] 225841168178 = 209348312 ∧ oddc 18 225841168178 = 5 := by decide
theorem r197 : shortcutStep^[35] 55700357131 = 209348312 ∧ oddc 35 55700357131 = 17 := by decide
theorem r198 : shortcutStep^[35] 501303214178 = 5652404410 ∧ oddc 35 501303214178 = 18 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (55700357140 + 309237645312*m)) :
    P (55700357140 + 309237645312*m) ↔ P (9*(55700357140 + 309237645312*m) - 1) := by
  have hB : Bottom (55700357140 + 309237645312*m) := Or.inl ((mod_fact 55700357140 309237645312 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (55700357140 + 309237645312*m) ↔ P (23260924 + 129140163*m) := form_run hp 55700357140 35 15 23260924 2 309237645312 129140163 m r187.1 r187.2 (by norm_num) (by norm_num)
  have s9 : P (501303214259 + 2783138807808*m) ↔ P (5652404410 + 31381059609*m) := form_run hp 501303214259 35 18 5652404410 4 2783138807808 31381059609 m r188.1 r188.2 (by norm_num) (by norm_num)
  have q1 : P (27850178674 + 154618822656*m) ↔ P (250651608065 + 1391569403904*m) := by
    rw [← nine 27850178674 154618822656 250651608065 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 27850178674 154618822656 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 27850178674 154618822656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (27850178674 + 154618822656*m) ↔ P (23260924 + 129140163*m) := form_run hp 27850178674 34 15 23260924 2 154618822656 129140163 m r189.1 r189.2 (by norm_num) (by norm_num)
  have up1 : P (250651608065 + 1391569403904*m) ↔ P (23260925 + 129140163*m) := form_run hp 250651608065 34 13 23260925 4 1391569403904 129140163 m r190.1 r190.2 (by norm_num) (by norm_num)
  have t1 : P (23260924 + 129140163*m) ↔ P (23260925 + 129140163*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (6962544658 + 38654705664*m) ↔ P (62662901921 + 347892350976*m) := by
    rw [← nine 6962544658 38654705664 62662901921 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 6962544658 38654705664 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 6962544658 38654705664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (6962544658 + 38654705664*m) ↔ P (23260925 + 129140163*m) := form_run hp 6962544658 32 15 23260925 2 38654705664 129140163 m r191.1 r191.2 (by norm_num) (by norm_num)
  have up2 : P (62662901921 + 347892350976*m) ↔ P (628044935 + 3486784401*m) := form_run hp 62662901921 32 16 628044935 4 347892350976 3486784401 m r192.1 r192.2 (by norm_num) (by norm_num)
  have t2 : P (23260925 + 129140163*m) ↔ P (628044935 + 3486784401*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (35247882331 + 195689447424*m) ↔ P (317230940978 + 1761205026816*m) := by
    rw [← nine 35247882331 195689447424 317230940978 1761205026816 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 35247882331 195689447424 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 35247882331 195689447424 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (35247882331 + 195689447424*m) ↔ P (628044935 + 3486784401*m) := form_run hp 35247882331 28 14 628044935 6 195689447424 3486784401 m r193.1 r193.2 (by norm_num) (by norm_num)
  have up3 : P (317230940978 + 1761205026816*m) ↔ P (1884134807 + 10460353203*m) := form_run hp 317230940978 28 13 1884134807 8 1761205026816 10460353203 m r194.1 r194.2 (by norm_num) (by norm_num)
  have t3 : P (628044935 + 3486784401*m) ↔ P (1884134807 + 10460353203*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (25093463131 + 139314069504*m) ↔ P (225841168178 + 1253826625536*m) := by
    rw [← nine 25093463131 139314069504 225841168178 1253826625536 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 25093463131 139314069504 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 25093463131 139314069504 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (25093463131 + 139314069504*m) ↔ P (1884134807 + 10460353203*m) := form_run hp 25093463131 18 9 1884134807 12 139314069504 10460353203 m r195.1 r195.2 (by norm_num) (by norm_num)
  have up4 : P (225841168178 + 1253826625536*m) ↔ P (209348312 + 1162261467*m) := form_run hp 225841168178 18 5 209348312 14 1253826625536 1162261467 m r196.1 r196.2 (by norm_num) (by norm_num)
  have t4 : P (1884134807 + 10460353203*m) ↔ P (209348312 + 1162261467*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (55700357131 + 309237645312*m) ↔ P (501303214178 + 2783138807808*m) := by
    rw [← nine 55700357131 309237645312 501303214178 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 55700357131 309237645312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 55700357131 309237645312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (55700357131 + 309237645312*m) ↔ P (209348312 + 1162261467*m) := form_run hp 55700357131 35 17 209348312 2 309237645312 1162261467 m r197.1 r197.2 (by norm_num) (by norm_num)
  have up5 : P (501303214178 + 2783138807808*m) ↔ P (5652404410 + 31381059609*m) := form_run hp 501303214178 35 18 5652404410 4 2783138807808 31381059609 m r198.1 r198.2 (by norm_num) (by norm_num)
  have t5 : P (209348312 + 1162261467*m) ↔ P (5652404410 + 31381059609*m) := lo5.symm.trans (q5.trans up5)
  rw [nine 55700357140 309237645312 501303214259 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (s9.symm))))))
end c2304_415

/-! ### Class n = 505 mod 2304  (B = 67779952660 + 309237645312 m), 4 helpers -/
namespace c2304_505
theorem r199 : shortcutStep^[35] 67779952660 = 254749153 ∧ oddc 35 67779952660 = 17 := by decide
theorem r200 : shortcutStep^[35] 610019573939 = 254749150 ∧ oddc 35 610019573939 = 15 := by decide
theorem r201 : shortcutStep^[33] 50834965051 = 28305463 ∧ oddc 33 50834965051 = 14 := by decide
theorem r202 : shortcutStep^[33] 457514685458 = 254749153 ∧ oddc 33 457514685458 = 14 := by decide
theorem r203 : shortcutStep^[33] 50834964628 = 28305463 ∧ oddc 33 50834964628 = 14 := by decide
theorem r204 : shortcutStep^[33] 457514681651 = 20634681190 ∧ oddc 33 457514681651 = 18 := by decide
theorem r205 : shortcutStep^[13] 25764259762 = 254749151 ∧ oddc 13 25764259762 = 4 := by decide
theorem r206 : shortcutStep^[13] 231878337857 = 20634681190 ∧ oddc 13 231878337857 = 6 := by decide
theorem r207 : shortcutStep^[35] 67779952651 = 254749151 ∧ oddc 35 67779952651 = 17 := by decide
theorem r208 : shortcutStep^[35] 610019573858 = 254749150 ∧ oddc 35 610019573858 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (67779952660 + 309237645312*m)) :
    P (67779952660 + 309237645312*m) ↔ P (9*(67779952660 + 309237645312*m) - 1) := by
  have hB : Bottom (67779952660 + 309237645312*m) := Or.inl ((mod_fact 67779952660 309237645312 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (67779952660 + 309237645312*m) ↔ P (254749153 + 1162261467*m) := form_run hp 67779952660 35 17 254749153 2 309237645312 1162261467 m r199.1 r199.2 (by norm_num) (by norm_num)
  have s9 : P (610019573939 + 2783138807808*m) ↔ P (254749150 + 1162261467*m) := form_run hp 610019573939 35 15 254749150 4 2783138807808 1162261467 m r200.1 r200.2 (by norm_num) (by norm_num)
  have q1 : P (50834965051 + 231928233984*m) ↔ P (457514685458 + 2087354105856*m) := by
    rw [← nine 50834965051 231928233984 457514685458 2087354105856 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 50834965051 231928233984 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 50834965051 231928233984 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (50834965051 + 231928233984*m) ↔ P (28305463 + 129140163*m) := form_run hp 50834965051 33 14 28305463 3 231928233984 129140163 m r201.1 r201.2 (by norm_num) (by norm_num)
  have up1 : P (457514685458 + 2087354105856*m) ↔ P (254749153 + 1162261467*m) := form_run hp 457514685458 33 14 254749153 5 2087354105856 1162261467 m r202.1 r202.2 (by norm_num) (by norm_num)
  have t1 : P (254749153 + 1162261467*m) ↔ P (28305463 + 129140163*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (50834964628 + 231928233984*m) ↔ P (457514681651 + 2087354105856*m) := by
    rw [← nine 50834964628 231928233984 457514681651 2087354105856 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 50834964628 231928233984 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 50834964628 231928233984 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (50834964628 + 231928233984*m) ↔ P (28305463 + 129140163*m) := form_run hp 50834964628 33 14 28305463 3 231928233984 129140163 m r203.1 r203.2 (by norm_num) (by norm_num)
  have up2 : P (457514681651 + 2087354105856*m) ↔ P (20634681190 + 94143178827*m) := form_run hp 457514681651 33 18 20634681190 5 2087354105856 94143178827 m r204.1 r204.2 (by norm_num) (by norm_num)
  have t2 : P (28305463 + 129140163*m) ↔ P (20634681190 + 94143178827*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (25764259762 + 117546246144*m) ↔ P (231878337857 + 1057916215296*m) := by
    rw [← nine 25764259762 117546246144 231878337857 1057916215296 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 25764259762 117546246144 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 25764259762 117546246144 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (25764259762 + 117546246144*m) ↔ P (254749151 + 1162261467*m) := form_run hp 25764259762 13 4 254749151 15 117546246144 1162261467 m r205.1 r205.2 (by norm_num) (by norm_num)
  have up3 : P (231878337857 + 1057916215296*m) ↔ P (20634681190 + 94143178827*m) := form_run hp 231878337857 13 6 20634681190 17 1057916215296 94143178827 m r206.1 r206.2 (by norm_num) (by norm_num)
  have t3 : P (20634681190 + 94143178827*m) ↔ P (254749151 + 1162261467*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (67779952651 + 309237645312*m) ↔ P (610019573858 + 2783138807808*m) := by
    rw [← nine 67779952651 309237645312 610019573858 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 67779952651 309237645312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 67779952651 309237645312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (67779952651 + 309237645312*m) ↔ P (254749151 + 1162261467*m) := form_run hp 67779952651 35 17 254749151 2 309237645312 1162261467 m r207.1 r207.2 (by norm_num) (by norm_num)
  have up4 : P (610019573858 + 2783138807808*m) ↔ P (254749150 + 1162261467*m) := form_run hp 610019573858 35 15 254749150 4 2783138807808 1162261467 m r208.1 r208.2 (by norm_num) (by norm_num)
  have t4 : P (254749151 + 1162261467*m) ↔ P (254749150 + 1162261467*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 67779952660 309237645312 610019573939 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c2304_505

/-! ### Class n = 559 mod 2304  (B = 75027709972 + 309237645312 m), 2 helpers -/
namespace c2304_559
theorem r209 : shortcutStep^[35] 75027709972 = 31332184 ∧ oddc 35 75027709972 = 15 := by decide
theorem r210 : shortcutStep^[35] 675249389747 = 2537906879 ∧ oddc 35 675249389747 = 17 := by decide
theorem r211 : shortcutStep^[33] 56270782603 = 7613720651 ∧ oddc 33 56270782603 = 19 := by decide
theorem r212 : shortcutStep^[33] 506437043426 = 31332184 ∧ oddc 33 506437043426 = 12 := by decide
theorem r213 : shortcutStep^[35] 75027709963 = 7613720651 ∧ oddc 35 75027709963 = 20 := by decide
theorem r214 : shortcutStep^[35] 675249389666 = 2537906879 ∧ oddc 35 675249389666 = 17 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (75027709972 + 309237645312*m)) :
    P (75027709972 + 309237645312*m) ↔ P (9*(75027709972 + 309237645312*m) - 1) := by
  have hB : Bottom (75027709972 + 309237645312*m) := Or.inl ((mod_fact 75027709972 309237645312 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (75027709972 + 309237645312*m) ↔ P (31332184 + 129140163*m) := form_run hp 75027709972 35 15 31332184 2 309237645312 129140163 m r209.1 r209.2 (by norm_num) (by norm_num)
  have s9 : P (675249389747 + 2783138807808*m) ↔ P (2537906879 + 10460353203*m) := form_run hp 675249389747 35 17 2537906879 4 2783138807808 10460353203 m r210.1 r210.2 (by norm_num) (by norm_num)
  have q1 : P (56270782603 + 231928233984*m) ↔ P (506437043426 + 2087354105856*m) := by
    rw [← nine 56270782603 231928233984 506437043426 2087354105856 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 56270782603 231928233984 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 56270782603 231928233984 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (56270782603 + 231928233984*m) ↔ P (7613720651 + 31381059609*m) := form_run hp 56270782603 33 19 7613720651 3 231928233984 31381059609 m r211.1 r211.2 (by norm_num) (by norm_num)
  have up1 : P (506437043426 + 2087354105856*m) ↔ P (31332184 + 129140163*m) := form_run hp 506437043426 33 12 31332184 5 2087354105856 129140163 m r212.1 r212.2 (by norm_num) (by norm_num)
  have t1 : P (31332184 + 129140163*m) ↔ P (7613720651 + 31381059609*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (75027709963 + 309237645312*m) ↔ P (675249389666 + 2783138807808*m) := by
    rw [← nine 75027709963 309237645312 675249389666 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 75027709963 309237645312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 75027709963 309237645312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (75027709963 + 309237645312*m) ↔ P (7613720651 + 31381059609*m) := form_run hp 75027709963 35 20 7613720651 2 309237645312 31381059609 m r213.1 r213.2 (by norm_num) (by norm_num)
  have up2 : P (675249389666 + 2783138807808*m) ↔ P (2537906879 + 10460353203*m) := form_run hp 675249389666 35 17 2537906879 4 2783138807808 10460353203 m r214.1 r214.2 (by norm_num) (by norm_num)
  have t2 : P (7613720651 + 31381059609*m) ↔ P (2537906879 + 10460353203*m) := lo2.symm.trans (q2.trans up2)
  rw [nine 75027709972 309237645312 675249389747 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c2304_559

/-! ### Class n = 649 mod 2304  (B = 87107305492 + 309237645312 m), 5 helpers -/
namespace c2304_649
theorem r215 : shortcutStep^[35] 87107305492 = 982171484 ∧ oddc 35 87107305492 = 18 := by decide
theorem r216 : shortcutStep^[35] 783965749427 = 2946514427 ∧ oddc 35 783965749427 = 17 := by decide
theorem r217 : shortcutStep^[8] 114968404 = 1347286 ∧ oddc 8 114968404 = 1 := by decide
theorem r218 : shortcutStep^[8] 1034715635 = 982171484 ∧ oddc 8 1034715635 = 5 := by decide
theorem r219 : shortcutStep^[30] 73496789236 = 1347286 ∧ oddc 30 73496789236 = 9 := by decide
theorem r220 : shortcutStep^[30] 661471103123 = 982171478 ∧ oddc 30 661471103123 = 13 := by decide
theorem r221 : shortcutStep^[22] 69764530411 = 982171478 ∧ oddc 22 69764530411 = 10 := by decide
theorem r222 : shortcutStep^[22] 627880773698 = 26518629890 ∧ oddc 22 627880773698 = 11 := by decide
theorem r223 : shortcutStep^[11] 8277725044 = 327390493 ∧ oddc 11 8277725044 = 4 := by decide
theorem r224 : shortcutStep^[11] 74499525395 = 26518629890 ∧ oddc 11 74499525395 = 6 := by decide
theorem r225 : shortcutStep^[35] 87107305483 = 327390493 ∧ oddc 35 87107305483 = 17 := by decide
theorem r226 : shortcutStep^[35] 783965749346 = 2946514427 ∧ oddc 35 783965749346 = 17 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (87107305492 + 309237645312*m)) :
    P (87107305492 + 309237645312*m) ↔ P (9*(87107305492 + 309237645312*m) - 1) := by
  have hB : Bottom (87107305492 + 309237645312*m) := Or.inl ((mod_fact 87107305492 309237645312 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (87107305492 + 309237645312*m) ↔ P (982171484 + 3486784401*m) := form_run hp 87107305492 35 18 982171484 2 309237645312 3486784401 m r215.1 r215.2 (by norm_num) (by norm_num)
  have s9 : P (783965749427 + 2783138807808*m) ↔ P (2946514427 + 10460353203*m) := form_run hp 783965749427 35 17 2946514427 4 2783138807808 10460353203 m r216.1 r216.2 (by norm_num) (by norm_num)
  have q1 : P (114968404 + 408146688*m) ↔ P (1034715635 + 3673320192*m) := by
    rw [← nine 114968404 408146688 1034715635 3673320192 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 114968404 408146688 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 114968404 408146688 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (114968404 + 408146688*m) ↔ P (1347286 + 4782969*m) := form_run hp 114968404 8 1 1347286 13 408146688 4782969 m r217.1 r217.2 (by norm_num) (by norm_num)
  have up1 : P (1034715635 + 3673320192*m) ↔ P (982171484 + 3486784401*m) := form_run hp 1034715635 8 5 982171484 15 3673320192 3486784401 m r218.1 r218.2 (by norm_num) (by norm_num)
  have t1 : P (982171484 + 3486784401*m) ↔ P (1347286 + 4782969*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (73496789236 + 260919263232*m) ↔ P (661471103123 + 2348273369088*m) := by
    rw [← nine 73496789236 260919263232 661471103123 2348273369088 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 73496789236 260919263232 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 73496789236 260919263232 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (73496789236 + 260919263232*m) ↔ P (1347286 + 4782969*m) := form_run hp 73496789236 30 9 1347286 5 260919263232 4782969 m r219.1 r219.2 (by norm_num) (by norm_num)
  have up2 : P (661471103123 + 2348273369088*m) ↔ P (982171478 + 3486784401*m) := form_run hp 661471103123 30 13 982171478 7 2348273369088 3486784401 m r220.1 r220.2 (by norm_num) (by norm_num)
  have t2 : P (1347286 + 4782969*m) ↔ P (982171478 + 3486784401*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (69764530411 + 247669456896*m) ↔ P (627880773698 + 2229025112064*m) := by
    rw [← nine 69764530411 247669456896 627880773698 2229025112064 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 69764530411 247669456896 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 69764530411 247669456896 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (69764530411 + 247669456896*m) ↔ P (982171478 + 3486784401*m) := form_run hp 69764530411 22 10 982171478 10 247669456896 3486784401 m r221.1 r221.2 (by norm_num) (by norm_num)
  have up3 : P (627880773698 + 2229025112064*m) ↔ P (26518629890 + 94143178827*m) := form_run hp 627880773698 22 11 26518629890 12 2229025112064 94143178827 m r222.1 r222.2 (by norm_num) (by norm_num)
  have t3 : P (982171478 + 3486784401*m) ↔ P (26518629890 + 94143178827*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (8277725044 + 29386561536*m) ↔ P (74499525395 + 264479053824*m) := by
    rw [← nine 8277725044 29386561536 74499525395 264479053824 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 8277725044 29386561536 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 8277725044 29386561536 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (8277725044 + 29386561536*m) ↔ P (327390493 + 1162261467*m) := form_run hp 8277725044 11 4 327390493 15 29386561536 1162261467 m r223.1 r223.2 (by norm_num) (by norm_num)
  have up4 : P (74499525395 + 264479053824*m) ↔ P (26518629890 + 94143178827*m) := form_run hp 74499525395 11 6 26518629890 17 264479053824 94143178827 m r224.1 r224.2 (by norm_num) (by norm_num)
  have t4 : P (26518629890 + 94143178827*m) ↔ P (327390493 + 1162261467*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (87107305483 + 309237645312*m) ↔ P (783965749346 + 2783138807808*m) := by
    rw [← nine 87107305483 309237645312 783965749346 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 87107305483 309237645312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 87107305483 309237645312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (87107305483 + 309237645312*m) ↔ P (327390493 + 1162261467*m) := form_run hp 87107305483 35 17 327390493 2 309237645312 1162261467 m r225.1 r225.2 (by norm_num) (by norm_num)
  have up5 : P (783965749346 + 2783138807808*m) ↔ P (2946514427 + 10460353203*m) := form_run hp 783965749346 35 17 2946514427 4 2783138807808 10460353203 m r226.1 r226.2 (by norm_num) (by norm_num)
  have t5 : P (327390493 + 1162261467*m) ↔ P (2946514427 + 10460353203*m) := lo5.symm.trans (q5.trans up5)
  rw [nine 87107305492 309237645312 783965749427 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (s9.symm))))))
end c2304_649

end CollatzConjecture.ThreeRow224Height25p2
